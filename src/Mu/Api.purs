module Mu.Api
  ( CompileOptions
  , defaultCompileOptions
  , CompileResult
  , DiagnosticSeverity(..)
  , Diagnostic
  , mkErrorDiagnostic
  , compileFiles
  , compileFilesStreaming
  , compileSourcesInMemory
  , version
  , module ReExport
  ) where

import Prelude

import Data.Either (Either(..))
import Data.Map (Map)
import Data.Maybe (Maybe(..))
import Effect (Effect)
import Mu.CoreFn.ToJson (moduleToJson) as ReExport
import Mu.CoreFn.Types (ModuleName, SourceSpan)
import Mu.Driver (CompiledModuleMem, SourceInput) as ReExport
import Mu.Driver (CompiledModuleMem, SourceInput, compileIncrementalWith, compileModulesMem)
import Mu.FFI.Host as Host
import Mu.Module.Interface (ModuleInterface)

version :: String
version = "0.0.2"

data DiagnosticSeverity
  = SevError
  | SevWarning

derive instance Eq DiagnosticSeverity

type Diagnostic =
  { severity :: DiagnosticSeverity
  , code :: String
  , message :: String
  , moduleName :: Maybe String
  , filename :: Maybe String
  , span :: Maybe SourceSpan
  }

mkErrorDiagnostic :: String -> String -> Diagnostic
mkErrorDiagnostic code message =
  { severity: SevError
  , code
  , message
  , moduleName: Nothing
  , filename: Nothing
  , span: Nothing
  }

type CompileOptions =
  { outputDir :: String
  , cacheDir :: Maybe String
  , emitCoreFnJson :: Boolean
  , quiet :: Boolean
  , expandGlobs :: Boolean
  }

defaultCompileOptions :: String -> CompileOptions
defaultCompileOptions outputDir =
  { outputDir
  , cacheDir: Nothing
  , emitCoreFnJson: false
  , quiet: true
  , expandGlobs: false
  }

type CompileResult =
  { compiled :: Array CompiledModuleMem
  , cachedKeys :: Array String
  , orderedKeys :: Array String
  , interfaces :: Map ModuleName ModuleInterface
  , warnings :: Array Diagnostic
  }

-- | Incremental + DAG-parallel compilation from file paths (or globs when `expandGlobs` is true).
-- | When `emitCoreFnJson` is `false`, skips `corefn.json` serialization and disk I/O completely,
-- | delivering full TAST `CoreFn.Module` values directly in memory.
compileFiles :: CompileOptions -> Array String -> Effect (Either (Array Diagnostic) CompileResult)
compileFiles opts inputs =
  compileFilesStreaming opts inputs (\_ -> pure unit)

-- | Same as `compileFiles`, invoking `onLevel` as soon as each independent DAG level finishes
-- | typechecking (enables direct `mu -> pbo -> gopurs` pipelining).
compileFilesStreaming
  :: CompileOptions
  -> Array String
  -> (Array CompiledModuleMem -> Effect Unit)
  -> Effect (Either (Array Diagnostic) CompileResult)
compileFilesStreaming opts inputs onLevel = do
  paths <-
    if opts.expandGlobs then Host.expandGlobs inputs
    else pure inputs
  let
    cacheDir = case opts.cacheDir of
      Just d -> d
      Nothing -> opts.outputDir <> "/.mu-cache"
    incOpts =
      { outputDir: opts.outputDir
      , cacheDir
      , emitCoreFnJson: opts.emitCoreFnJson
      , quiet: opts.quiet
      }
  res <- compileIncrementalWith incOpts onLevel paths
  pure case res of
    Left err -> Left [ mkErrorDiagnostic "MuError" err ]
    Right r ->
      Right
        { compiled: r.compiled
        , cachedKeys: r.cachedKeys
        , orderedKeys: r.orderedKeys
        , interfaces: r.interfaces
        , warnings: []
        }

-- | Pure in-memory multi-module compilation from `(path, source)` pairs (zero disk I/O, zero JSON).
compileSourcesInMemory :: Array SourceInput -> Either (Array Diagnostic) (Array CompiledModuleMem)
compileSourcesInMemory inputs =
  case compileModulesMem false inputs of
    Left err -> Left [ mkErrorDiagnostic "MuError" err ]
    Right mods -> Right mods
