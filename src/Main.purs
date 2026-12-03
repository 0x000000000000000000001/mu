module Main
  ( main
  ) where

import Prelude

import Data.Either (Either(..))
import Data.Foldable (intercalate)
import Effect (Effect)
import Mu.Check (checkModule)
import Mu.CoreFn.ToJson (moduleToJson)
import Mu.FFI.Host as Host
import Mu.Syntax.Lexer (tokenize)
import Mu.Syntax.Parser (parseModule)

main :: Effect Unit
main = do
  args <- Host.argv
  case args of
    [ "compile", inputPath, outputDir ] ->
      compileFile inputPath outputDir
    [ inputPath, outputDir ] ->
      compileFile inputPath outputDir
    [ "--version" ] ->
      Host.printLine "mu 0.0.1 (tcorefn frontend)"
    _ -> do
      Host.printErrLine "Usage: mu [compile] <input.purs> <output-dir>"
      Host.exitCode 1

compileFile :: String -> String -> Effect Unit
compileFile inputPath outputDir = do
  readRes <- Host.readTextFile inputPath
  if not readRes.ok then do
    Host.printErrLine ("mu: failed to read " <> inputPath <> ": " <> readRes.error)
    Host.exitCode 1
  else
    case compileSource inputPath readRes.value of
      Left err -> do
        Host.printErrLine err
        Host.exitCode 1
      Right { moduleName, json } -> do
        let
          modDir = outputDir <> "/" <> intercalate "." moduleName
          outPath = modDir <> "/corefn.json"
        mkRes <- Host.mkdirAll modDir
        if not mkRes.ok then do
          Host.printErrLine ("mu: failed to create " <> modDir <> ": " <> mkRes.error)
          Host.exitCode 1
        else do
          wrRes <- Host.writeTextFile outPath json
          if not wrRes.ok then do
            Host.printErrLine ("mu: failed to write " <> outPath <> ": " <> wrRes.error)
            Host.exitCode 1
          else
            Host.printLine ("mu: compiled " <> intercalate "." moduleName <> " -> " <> outPath)

compileSource :: String -> String -> Either String { moduleName :: Array String, json :: String }
compileSource path src = do
  tokens <- tokenize path src
  surf <- parseModule tokens
  coreMod <- checkModule path surf
  Right
    { moduleName: coreMod.moduleName
    , json: moduleToJson coreMod
    }
