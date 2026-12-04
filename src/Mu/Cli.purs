module Mu.Cli
  ( main
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Maybe (Maybe(..))
import Data.String.CodeUnits as SCU
import Effect (Effect)
import Mu.Api (Diagnostic, compileFiles, defaultCompileOptions, version)
import Mu.FFI.Host as Host

data CliCommand
  = CmdVersion Boolean
  | CmdCompile { files :: Array String, outputDir :: String, jsonErrors :: Boolean, quiet :: Boolean }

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
          parseCompileArgs false rest [] Nothing false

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
      parseCompileArgs true rest [] Nothing false

parseCompileArgs :: Boolean -> Array String -> Array String -> Maybe String -> Boolean -> Either String CliCommand
parseCompileArgs pursCompat remaining files mOut jsonErrors = case Array.uncons remaining of
  Nothing ->
    case mOut of
      Just outDir ->
        if Array.null files then Left "mu: no input files specified"
        else Right (CmdCompile { files, outputDir: outDir, jsonErrors, quiet: pursCompat })
      Nothing ->
        if pursCompat then
          if Array.null files then Left "mu: no input files specified"
          else Right (CmdCompile { files, outputDir: "output", jsonErrors, quiet: true })
        else
          -- Backwards-compatible positional form: `mu <input.purs> <output-dir>`
          case files of
            [ singleFile, outDir ] ->
              Right (CmdCompile { files: [ singleFile ], outputDir: outDir, jsonErrors, quiet: false })
            _ ->
              Left "mu: missing output directory (pass `-o <output-dir>` or `<input.purs> <output-dir>`)"
  Just { head: flag, tail } | flag == "-o" || flag == "--output" ->
    case Array.uncons tail of
      Nothing -> Left ("mu: missing argument after " <> flag)
      Just { head: outDir, tail: tail2 } ->
        parseCompileArgs pursCompat tail2 files (Just outDir) jsonErrors
  Just { head: flag, tail } | flag == "-g" || flag == "--codegen" || flag == "--censor-codes" || flag == "--strict-censor-codes" ->
    case Array.uncons tail of
      Nothing -> Left ("mu: missing argument after " <> flag)
      Just { head: _, tail: tail2 } ->
        parseCompileArgs pursCompat tail2 files mOut jsonErrors
  Just { head: flag, tail } | flag == "--json-errors" ->
    parseCompileArgs pursCompat tail files mOut true
  Just { head: flag, tail }
    | flag == "--verbose-errors"
    || flag == "--comments"
    || flag == "--source-maps"
    || flag == "--no-prefix"
    || flag == "--stash"
    || flag == "-v" ->
    parseCompileArgs pursCompat tail files mOut jsonErrors
  Just { head: arg, tail } ->
    case stripPrefix "--output=" arg of
      Just outDir -> parseCompileArgs pursCompat tail files (Just outDir) jsonErrors
      Nothing -> case stripPrefix "--codegen=" arg of
        Just _ -> parseCompileArgs pursCompat tail files mOut jsonErrors
        Nothing -> parseCompileArgs pursCompat tail (Array.snoc files arg) mOut jsonErrors

stripPrefix :: String -> String -> Maybe String
stripPrefix pfx s =
  let plen = SCU.length pfx
  in
    if SCU.take plen s == pfx then Just (SCU.drop plen s)
    else Nothing

runCompile :: { files :: Array String, outputDir :: String, jsonErrors :: Boolean, quiet :: Boolean } -> Effect Unit
runCompile cfg = do
  let
    opts =
      (defaultCompileOptions cfg.outputDir)
        { emitCoreFnJson = true
        , quiet = cfg.quiet
        , expandGlobs = true
        }
  res <- compileFiles opts cfg.files
  case res of
    Left diags ->
      reportErrors cfg.jsonErrors diags
    Right _ -> do
      if cfg.jsonErrors then
        Host.printLine "{\"warnings\":[],\"errors\":[]}"
      else
        pure unit
      Host.finishProfile

reportErrors :: Boolean -> Array Diagnostic -> Effect Unit
reportErrors jsonErrors diags = do
  if jsonErrors then
    let
      items = map diagToJson diags
    in
      Host.printLine ("{\"warnings\":[],\"errors\":[" <> Host.joinStrings "," items <> "]}")
  else
    Host.printErrLine (Host.joinStrings "\n" (map (\d -> d.message) diags))
  Host.exitCode 1

diagToJson :: Diagnostic -> String
diagToJson d =
  "{\"message\":" <> quoteJson d.message
    <> ",\"errorCode\":" <> quoteJson d.code
    <> ",\"errorLink\":\"\""
    <> ",\"moduleName\":" <> optStrJson d.moduleName
    <> ",\"filename\":" <> optStrJson d.filename
    <> ",\"position\":null,\"suggestion\":null,\"allSpans\":[]}"

optStrJson :: Maybe String -> String
optStrJson m = case m of
  Nothing -> "null"
  Just s -> quoteJson s

quoteJson :: String -> String
quoteJson s = "\"" <> Host.escapeJsonString s <> "\""
