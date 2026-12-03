module Main
  ( main
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (intercalate)
import Data.Maybe (Maybe(..))
import Effect (Effect)
import Mu.Driver (CompiledModule, SourceInput, compileModules)
import Mu.FFI.Host as Host

data CliCommand
  = CmdVersion
  | CmdCompile { files :: Array String, outputDir :: String }

main :: Effect Unit
main = do
  args <- Host.argv
  case parseArgs args of
    Left err -> do
      Host.printErrLine err
      Host.printErrLine "Usage:"
      Host.printErrLine "  mu [compile] <input.purs> <output-dir>"
      Host.printErrLine "  mu compile <file1.purs> [file2.purs ...] -o <output-dir>"
      Host.exitCode 1
    Right CmdVersion ->
      Host.printLine "mu 0.0.2 (tcorefn frontend)"
    Right (CmdCompile cfg) ->
      runCompile cfg.files cfg.outputDir

parseArgs :: Array String -> Either String CliCommand
parseArgs args = case args of
  [ "--version" ] -> Right CmdVersion
  [ "-v" ] -> Right CmdVersion
  _ ->
    let
      rest = case Array.uncons args of
        Just { head: "compile", tail } -> tail
        _ -> args
    in
      parseCompileArgs rest [] Nothing

parseCompileArgs :: Array String -> Array String -> Maybe String -> Either String CliCommand
parseCompileArgs remaining files mOut = case Array.uncons remaining of
  Nothing ->
    case mOut of
      Just outDir ->
        if Array.null files then Left "mu: no input files specified"
        else Right (CmdCompile { files, outputDir: outDir })
      Nothing ->
        -- Backwards-compatible positional form: `mu <input.purs> <output-dir>`
        case files of
          [ singleFile, outDir ] ->
            Right (CmdCompile { files: [ singleFile ], outputDir: outDir })
          _ ->
            Left "mu: missing output directory (pass `-o <output-dir>` or `<input.purs> <output-dir>`)"
  Just { head: flag, tail } | flag == "-o" || flag == "--output" ->
    case Array.uncons tail of
      Nothing -> Left ("mu: missing argument after " <> flag)
      Just { head: outDir, tail: tail2 } ->
        parseCompileArgs tail2 files (Just outDir)
  Just { head: arg, tail } ->
    parseCompileArgs tail (Array.snoc files arg) mOut

runCompile :: Array String -> String -> Effect Unit
runCompile files outputDir = do
  readAll files [] \eInputs ->
    case eInputs of
      Left err -> do
        Host.printErrLine err
        Host.exitCode 1
      Right inputs ->
        case compileModules inputs of
          Left err -> do
            Host.printErrLine err
            Host.exitCode 1
          Right compiled ->
            writeAll outputDir compiled

readAll :: Array String -> Array SourceInput -> (Either String (Array SourceInput) -> Effect Unit) -> Effect Unit
readAll paths acc k = case Array.uncons paths of
  Nothing -> k (Right acc)
  Just { head: path, tail } -> do
    res <- Host.readTextFile path
    if not res.ok then
      k (Left ("mu: failed to read " <> path <> ": " <> res.error))
    else
      readAll tail (Array.snoc acc { path, source: res.value }) k

writeAll :: String -> Array CompiledModule -> Effect Unit
writeAll outputDir mods = case Array.uncons mods of
  Nothing -> pure unit
  Just { head: m, tail } -> do
    let
      modNameStr = intercalate "." m.moduleName
      modDir = outputDir <> "/" <> modNameStr
      outPath = modDir <> "/corefn.json"
    mkRes <- Host.mkdirAll modDir
    if not mkRes.ok then do
      Host.printErrLine ("mu: failed to create " <> modDir <> ": " <> mkRes.error)
      Host.exitCode 1
    else do
      wrRes <- Host.writeTextFile outPath m.json
      if not wrRes.ok then do
        Host.printErrLine ("mu: failed to write " <> outPath <> ": " <> wrRes.error)
        Host.exitCode 1
      else do
        Host.printLine ("mu: compiled " <> modNameStr <> " -> " <> outPath)
        writeAll outputDir tail
