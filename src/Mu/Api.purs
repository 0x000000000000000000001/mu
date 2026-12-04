module Mu.Api
  ( CompileOptions
  , defaultCompileOptions
  , CompileResult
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
import Mu.CoreFn.Types (ModuleName)
import Mu.Diagnostic (Diagnostic, DiagnosticSeverity(..), diagnosticsToPursJson, formatDiagnosticText, mkError) as ReExport
import Mu.Diagnostic (Diagnostic, mkError)
import Mu.Driver (CompiledModuleMem, ModuleManifestEntry, SourceInput) as ReExport
import Mu.Driver (CompiledModuleMem, ModuleManifestEntry, SourceInput, compileIncrementalWith, compileModulesMem)
import Mu.FFI.Host as Host
import Mu.Module.Interface (ModuleInterface)

version :: String
version = "0.0.2"

mkErrorDiagnostic :: String -> String -> Diagnostic
mkErrorDiagnostic = mkError

type CompileOptions =
  { outputDir :: String
  , cacheDir :: Maybe String
  , emitCoreFnJson :: Boolean
  , quiet :: Boolean
  , expandGlobs :: Boolean
  , forceAll :: Boolean
  }

defaultCompileOptions :: String -> CompileOptions
defaultCompileOptions outputDir =
  { outputDir
  , cacheDir: Nothing
  , emitCoreFnJson: false
  , quiet: true
  , expandGlobs: false
  , forceAll: false
  }

type CompileResult =
  { compiled :: Array CompiledModuleMem
  , cachedKeys :: Array String
  , orderedKeys :: Array String
  , moduleEntries :: Array ModuleManifestEntry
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
      , forceAll: opts.forceAll
      }
  res <- compileIncrementalWith incOpts onLevel paths
  pure case res of
    Left diags -> Left diags
    Right r ->
      Right
        { compiled: r.compiled
        , cachedKeys: r.cachedKeys
        , orderedKeys: r.orderedKeys
        , moduleEntries: r.moduleEntries
        , interfaces: r.interfaces
        , warnings: r.warnings
        }

-- | Pure in-memory multi-module compilation from `(path, source)` pairs (zero disk I/O, zero JSON).
compileSourcesInMemory :: Array SourceInput -> Either (Array Diagnostic) (Array CompiledModuleMem)
compileSourcesInMemory inputs =
  compileModulesMem false inputs
