module Mu.Cli
  ( main
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.String.CodeUnits as SCU
import Effect (Effect)
import Mu.Api (Diagnostic, defaultCompileOptions, diagnosticsToPursJson, formatDiagnosticText, version)
import Mu.FFI.Host as Host
import Mu.Host.Default (compileFiles)

type CompileCfg =
  { files :: Array String
  , outputDir :: String
  , jsonErrors :: Boolean
  , quiet :: Boolean
  , censorCodes :: Set String
  , strictWarnings :: Boolean
  , emitCoreFnJson :: Boolean
  , skipCoreFnOpt :: Boolean
  , skipExprTypes :: Boolean
  }

data CliCommand
  = CmdVersion Boolean
  | CmdCompile CompileCfg

main :: Effect Unit
main = do
  args <- Host.argv
  case parseArgs args of
    Left err -> do
      Host.printErrLine err
      Host.printErrLine "Usage:"
      Host.printErrLine "  mu [compile] <input.purs> <output-dir>"
      Host.printErrLine "  mu compile <file1.purs> [file2.purs ...] -o <output-dir>"
      Host.printErrLine "  mu purs compile [purs-flags...] <globs...>"
      Host.exitCode 1
    Right (CmdVersion isPursCompat) ->
      if isPursCompat then
        Host.printLine "0.15.16"
      else
        Host.printLine ("mu " <> version <> " (tcorefn frontend)")
    Right (CmdCompile cfg) ->
      runCompile cfg

parseArgs :: Array String -> Either String CliCommand
parseArgs args = case Array.uncons args of
  Just { head: "purs", tail } ->
    parsePursArgs tail
  _ ->
    case args of
      [ "--version" ] -> Right (CmdVersion false)
      [ "-v" ] -> Right (CmdVersion false)
      _ ->
        let
          rest = case Array.uncons args of
            Just { head: "compile", tail } -> tail
            _ -> args
        in
          parseCompileArgs false rest [] Nothing false Set.empty false true false false

parsePursArgs :: Array String -> Either String CliCommand
parsePursArgs args = case args of
  [ "--version" ] -> Right (CmdVersion true)
  [ "-v" ] -> Right (CmdVersion true)
  _ ->
    let
      rest = case Array.uncons args of
        Just { head: "compile", tail } -> tail
        _ -> args
    in
      parseCompileArgs true rest [] Nothing false Set.empty false true false false

parseCompileArgs
  :: Boolean
  -> Array String
  -> Array String
  -> Maybe String
  -> Boolean
  -> Set String
  -> Boolean
  -> Boolean
  -> Boolean
  -> Boolean
  -> Either String CliCommand
parseCompileArgs pursCompat remaining files mOut jsonErrors censorCodes strictWarnings emitJson skipCoreFnOpt skipExprTypes = case Array.uncons remaining of
  Nothing ->
    case mOut of
      Just outDir ->
        if Array.null files then Left "mu: no input files specified"
        else Right (CmdCompile { files, outputDir: outDir, jsonErrors, quiet: pursCompat || jsonErrors, censorCodes, strictWarnings, emitCoreFnJson: emitJson, skipCoreFnOpt, skipExprTypes })
      Nothing ->
        if pursCompat then
          if Array.null files then Left "mu: no input files specified"
          else Right (CmdCompile { files, outputDir: "output", jsonErrors, quiet: true, censorCodes, strictWarnings, emitCoreFnJson: emitJson, skipCoreFnOpt, skipExprTypes })
        else
          -- Backwards-compatible positional form: `mu <input.purs> <output-dir>`
          case files of
            [ singleFile, outDir ] ->
              Right (CmdCompile { files: [ singleFile ], outputDir: outDir, jsonErrors, quiet: jsonErrors, censorCodes, strictWarnings, emitCoreFnJson: emitJson, skipCoreFnOpt, skipExprTypes })
            _ ->
              Left "mu: missing output directory (pass `-o <output-dir>` or `<input.purs> <output-dir>`)"
  Just { head: flag, tail } | flag == "-o" || flag == "--output" ->
    case Array.uncons tail of
      Nothing -> Left ("mu: missing argument after " <> flag)
      Just { head: outDir, tail: tail2 } ->
        parseCompileArgs pursCompat tail2 files (Just outDir) jsonErrors censorCodes strictWarnings emitJson skipCoreFnOpt skipExprTypes
  Just { head: flag, tail } | flag == "-g" || flag == "--codegen" ->
    case Array.uncons tail of
      Nothing -> Left ("mu: missing argument after " <> flag)
      Just { head: _, tail: tail2 } ->
        parseCompileArgs pursCompat tail2 files mOut jsonErrors censorCodes strictWarnings emitJson skipCoreFnOpt skipExprTypes
  Just { head: flag, tail } | flag == "--censor-codes" || flag == "--strict-censor-codes" ->
    case Array.uncons tail of
      Nothing -> Left ("mu: missing argument after " <> flag)
      Just { head: codesArg, tail: tail2 } ->
        let
          censorCodes' = addCsvCodes codesArg censorCodes
        in
          parseCompileArgs pursCompat tail2 files mOut jsonErrors censorCodes' strictWarnings emitJson skipCoreFnOpt skipExprTypes
  Just { head: flag, tail } | flag == "--json-errors" ->
    parseCompileArgs pursCompat tail files mOut true censorCodes strictWarnings emitJson skipCoreFnOpt skipExprTypes
  Just { head: flag, tail } | flag == "--strict" ->
    parseCompileArgs pursCompat tail files mOut jsonErrors censorCodes true emitJson skipCoreFnOpt skipExprTypes
  Just { head: flag, tail } | flag == "--no-corefn-json" ->
    parseCompileArgs pursCompat tail files mOut jsonErrors censorCodes strictWarnings false skipCoreFnOpt skipExprTypes
  Just { head: flag, tail } | flag == "--skip-corefn-opt" ->
    parseCompileArgs pursCompat tail files mOut jsonErrors censorCodes strictWarnings emitJson true skipExprTypes
  Just { head: flag, tail } | flag == "--skip-expr-types" ->
    parseCompileArgs pursCompat tail files mOut jsonErrors censorCodes strictWarnings emitJson skipCoreFnOpt true
  Just { head: flag, tail }
    | flag == "--verbose-errors"
    || flag == "--comments"
    || flag == "--source-maps"
    || flag == "--no-prefix"
    || flag == "--stash"
    || flag == "--censor-lib"
    || flag == "--censor-stats"
    || flag == "-v" ->
    parseCompileArgs pursCompat tail files mOut jsonErrors censorCodes strictWarnings emitJson skipCoreFnOpt skipExprTypes
  Just { head: arg, tail } ->
    case stripPrefix "--output=" arg of
      Just outDir -> parseCompileArgs pursCompat tail files (Just outDir) jsonErrors censorCodes strictWarnings emitJson skipCoreFnOpt skipExprTypes
      Nothing -> case stripPrefix "--codegen=" arg of
        Just _ -> parseCompileArgs pursCompat tail files mOut jsonErrors censorCodes strictWarnings emitJson skipCoreFnOpt skipExprTypes
        Nothing -> case stripPrefix "--censor-codes=" arg of
          Just codesArg -> parseCompileArgs pursCompat tail files mOut jsonErrors (addCsvCodes codesArg censorCodes) strictWarnings emitJson skipCoreFnOpt skipExprTypes
          Nothing -> case stripPrefix "--strict-censor-codes=" arg of
            Just codesArg -> parseCompileArgs pursCompat tail files mOut jsonErrors (addCsvCodes codesArg censorCodes) strictWarnings emitJson skipCoreFnOpt skipExprTypes
            Nothing -> parseCompileArgs pursCompat tail (Array.snoc files arg) mOut jsonErrors censorCodes strictWarnings emitJson skipCoreFnOpt skipExprTypes

addCsvCodes :: String -> Set String -> Set String
addCsvCodes s acc = go 0 0 acc
  where
  len = SCU.length s
  go start i cur =
    if i >= len then
      let piece = SCU.slice start len s
      in if piece == "" then cur else Set.insert piece cur
    else case SCU.charAt i s of
      Just ',' ->
        let
          piece = SCU.slice start i s
          cur' = if piece == "" then cur else Set.insert piece cur
        in
          go (i + 1) (i + 1) cur'
      _ -> go start (i + 1) cur

stripPrefix :: String -> String -> Maybe String
stripPrefix pfx s =
  let plen = SCU.length pfx
  in
    if SCU.take plen s == pfx then Just (SCU.drop plen s)
    else Nothing

runCompile :: CompileCfg -> Effect Unit
runCompile cfg = do
  Host.enableBatchMode
  let
    opts =
      (defaultCompileOptions cfg.outputDir)
        { emitCoreFnJson = cfg.emitCoreFnJson
        , skipSourceUsage = not cfg.emitCoreFnJson
        , skipCoreFnOpt = cfg.skipCoreFnOpt
        , skipExprTypes = cfg.skipExprTypes
        , quiet = cfg.quiet
        , expandGlobs = true
        }
  res <- compileFiles opts cfg.files
  case res of
    Left diags ->
      reportErrors cfg.jsonErrors [] diags
    Right r -> do
      let
        visibleWarnings =
          if Set.isEmpty cfg.censorCodes then r.warnings
          else Array.filter (\w -> not (Set.member w.code cfg.censorCodes)) r.warnings
      if cfg.strictWarnings && not (Array.null visibleWarnings) then
        reportErrors cfg.jsonErrors [] visibleWarnings
      else do
        if cfg.jsonErrors then
          Host.printLine (diagnosticsToPursJson visibleWarnings [])
        else if not cfg.quiet && not (Array.null visibleWarnings) then
          Host.printErrLine (Host.joinStrings "\n" (map formatDiagnosticText visibleWarnings))
        else
          pure unit
        Host.finishProfile
        Host.exitCode 0

reportErrors :: Boolean -> Array Diagnostic -> Array Diagnostic -> Effect Unit
reportErrors jsonErrors warnings diags = do
  if jsonErrors then
    Host.printLine (diagnosticsToPursJson warnings diags)
  else
    Host.printErrLine (Host.joinStrings "\n" (map formatDiagnosticText diags))
  Host.exitCode 1
