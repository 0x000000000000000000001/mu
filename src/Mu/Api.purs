module Mu.Api
  ( CompileOptions
  , defaultCompileOptions
  , CompileResult
  , mkErrorDiagnostic
  , compileFilesWithHost
  , compileFilesStreamingWithHost
  , openCacheSessionWithHost
  , parseMaterializeSourceWithHost
  , prepareMaterializeFromSessionWithHost
  , compilePreparedSourceWithHost
  , materializeFromSessionWithHost
  , compileModulesFromCacheWithHost
  , compileSourceFromCacheWithHost
  , compileSourcesInMemory
  , compileSourcesInMemoryWith
  , version
  , module ReExport
  ) where

import Prelude

import Data.Either (Either(..))
import Data.Map (Map)
import Data.Maybe (Maybe(..))
import Effect (Effect)
import Mu.CoreFn.ToJson (moduleToJson, moduleToJsonWith) as ReExport
import Mu.CoreFn.Types (ModuleName)
import Mu.Diagnostic (Diagnostic, DiagnosticSeverity(..), diagnosticsToPursJson, formatDiagnosticText, mkError) as ReExport
import Mu.Diagnostic (Diagnostic, mkError)
import Mu.Driver (CacheSession, CompiledModuleMem, ModuleManifestEntry, PreparedMaterializeEnv, PreparedSource, PruneFilter, SourceInput, WarmMuCache, emptyWarmMuCache) as ReExport
import Mu.Driver (CacheSession, CompiledModuleMem, ModuleManifestEntry, PreparedMaterializeEnv, PreparedSource, PruneFilter, SourceInput, WarmMuCache, compileIncrementalWith, compileModulesMem, compileModulesMemWith)
import Mu.Driver as Driver
import Mu.Host (CodePointSource, DagPlan, MuHost, MuMinimalHost, MuPerfOps, PtrMemo(..), ReadFileItem, ReadResult, StatItem, StrInterner(..), WriteFileItem, WriteOutputItem, WriteResult, internStr, mkMuHost, ptrMemoApply, purePerfOps, purePtrMemo, pureStrInterner, runDagPure) as ReExport
import Mu.Host (MuHost, MuPerfOps)
import Mu.Module.Interface (ModuleInterface)

version :: String
version = "0.0.2"

mkErrorDiagnostic :: String -> String -> Diagnostic
mkErrorDiagnostic = mkError

type CompileOptions =
  { outputDir :: String
  , cacheDir :: Maybe String
  , emitCoreFnJson :: Boolean
  , skipSourceUsage :: Boolean
  , skipCoreFnOpt :: Boolean
  , skipExprTypes :: Boolean
  , quiet :: Boolean
  , expandGlobs :: Boolean
  , forceAll :: Boolean
  , skipCacheWrite :: Boolean
  , onModuleCompiled :: Maybe (CompiledModuleMem -> String)
  , pruneFilter :: Maybe PruneFilter
  , warmCache :: Maybe WarmMuCache
  }

defaultCompileOptions :: String -> CompileOptions
defaultCompileOptions outputDir =
  { outputDir
  , cacheDir: Nothing
  , emitCoreFnJson: false
  , skipSourceUsage: false
  , skipCoreFnOpt: false
  , skipExprTypes: false
  , quiet: true
  , expandGlobs: false
  , forceAll: false
  , skipCacheWrite: false
  , onModuleCompiled: Nothing
  , pruneFilter: Nothing
  , warmCache: Nothing
  }

type CompileResult =
  { compiled :: Array CompiledModuleMem
  , cachedKeys :: Array String
  , orderedKeys :: Array String
  , moduleEntries :: Array ModuleManifestEntry
  , interfaces :: Map ModuleName ModuleInterface
  , warnings :: Array Diagnostic
  , warmCache :: Maybe WarmMuCache
  }

-- | Incremental + DAG-parallel compilation from file paths (or globs when `expandGlobs` is true)
-- | using an injected `MuHost` capability record (zero FFI required inside `mu`).
-- | When `emitCoreFnJson` is `false`, skips `corefn.json` serialization and disk I/O completely,
-- | delivering full TAST `CoreFn.Module` values directly in memory.
compileFilesWithHost :: MuHost -> CompileOptions -> Array String -> Effect (Either (Array Diagnostic) CompileResult)
compileFilesWithHost host opts inputs =
  compileFilesStreamingWithHost host opts inputs (\_ -> pure unit)

-- | Same as `compileFilesWithHost`, invoking `onLevel` as soon as each independent DAG level finishes
-- | typechecking (enables direct `mu -> pbo -> <backend>` pipelining).
compileFilesStreamingWithHost
  :: MuHost
  -> CompileOptions
  -> Array String
  -> (Array CompiledModuleMem -> Effect Unit)
  -> Effect (Either (Array Diagnostic) CompileResult)
compileFilesStreamingWithHost host opts inputs onLevel = do
  paths <-
    if opts.expandGlobs then host.expandGlobs inputs
    else pure inputs
  let
    cacheDir = case opts.cacheDir of
      Just d -> d
      Nothing -> opts.outputDir <> "/.mu-cache"
    incOpts =
      { outputDir: opts.outputDir
      , cacheDir
      , emitCoreFnJson: opts.emitCoreFnJson
      , skipSourceUsage: opts.skipSourceUsage
      , skipCoreFnOpt: opts.skipCoreFnOpt
      , skipExprTypes: opts.skipExprTypes
      , quiet: opts.quiet
      , forceAll: opts.forceAll
      , skipCacheWrite: opts.skipCacheWrite
      , onModuleCompiled: opts.onModuleCompiled
      , pruneFilter: opts.pruneFilter
      , warmCache: opts.warmCache
      }
  res <- compileIncrementalWith host incOpts onLevel paths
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
        , warmCache: r.warmCache
        }

-- | 100% pure PureScript in-memory multi-module compilation from `(path, source)` pairs
-- | (zero disk I/O, zero JSON, zero `mu`-owned FFI).
compileSourcesInMemory :: Array SourceInput -> Either (Array Diagnostic) (Array CompiledModuleMem)
compileSourcesInMemory inputs =
  compileModulesMem false inputs

-- | In-memory multi-module compilation with custom `MuPerfOps` overrides (e.g. native `PtrMemo`).
compileSourcesInMemoryWith :: MuPerfOps -> Array SourceInput -> Either (Array Diagnostic) (Array CompiledModuleMem)
compileSourcesInMemoryWith perf inputs =
  compileModulesMemWith perf false inputs

-- | Open a reusable cache session for repeated on-demand materialization within one build.
openCacheSessionWithHost :: MuHost -> CompileOptions -> Effect (Either String CacheSession)
openCacheSessionWithHost host opts =
  let
    cacheDir = case opts.cacheDir of
      Just d -> d
      Nothing -> opts.outputDir <> "/.mu-cache"
    checkOpts =
      { skipSourceUsage: opts.skipSourceUsage
      , skipCoreFnOpt: opts.skipCoreFnOpt
      , skipExprTypes: opts.skipExprTypes
      }
  in
    Driver.openCacheSessionWithCheckOpts host checkOpts cacheDir

-- | Parse a single module source text outside any session lock for parallel materialization.
parseMaterializeSourceWithHost
  :: MuHost -> String -> String -> Either (Array Diagnostic) PreparedSource
parseMaterializeSourceWithHost = Driver.parseMaterializeSource

-- | Prepare the cached interface and global environment for parsed targets against a cache session.
prepareMaterializeFromSessionWithHost
  :: MuHost
  -> CacheSession
  -> Array PreparedSource
  -> Effect (Either (Array Diagnostic) { session :: CacheSession, env :: PreparedMaterializeEnv })
prepareMaterializeFromSessionWithHost = Driver.prepareMaterializeFromSession

-- | Pure lock-free typecheck and CoreFn lowering of a prepared source against a prepared environment.
compilePreparedSourceWithHost
  :: MuHost
  -> PreparedMaterializeEnv
  -> PreparedSource
  -> Either (Array Diagnostic) CompiledModuleMem
compilePreparedSourceWithHost = Driver.compilePreparedSource

-- | Materialize a subset of modules using an open cache session (with optional source overrides).
materializeFromSessionWithHost
  :: MuHost
  -> CacheSession
  -> Array String
  -> Map String String
  -> Effect (Either (Array Diagnostic) { session :: CacheSession, modules :: Array CompiledModuleMem })
materializeFromSessionWithHost = Driver.materializeFromSession

-- | Lazily re-materialize a subset of clean cached modules directly from `.purs` + `externs.pack`.
compileModulesFromCacheWithHost :: MuHost -> CompileOptions -> Array String -> Effect (Either (Array Diagnostic) (Array CompiledModuleMem))
compileModulesFromCacheWithHost host opts targetKeys =
  let
    cacheDir = case opts.cacheDir of
      Just d -> d
      Nothing -> opts.outputDir <> "/.mu-cache"
    checkOpts =
      { skipSourceUsage: opts.skipSourceUsage
      , skipCoreFnOpt: opts.skipCoreFnOpt
      , skipExprTypes: opts.skipExprTypes
      }
  in
    Driver.compileModulesFromCacheWithCheckOpts host checkOpts cacheDir targetKeys

-- | Re-materialize a single module from an alternate source text against cached deps in `externs.pack`.
compileSourceFromCacheWithHost :: MuHost -> CompileOptions -> String -> String -> Effect (Either (Array Diagnostic) CompiledModuleMem)
compileSourceFromCacheWithHost host opts modKey sourceText =
  let
    cacheDir = case opts.cacheDir of
      Just d -> d
      Nothing -> opts.outputDir <> "/.mu-cache"
    checkOpts =
      { skipSourceUsage: opts.skipSourceUsage
      , skipCoreFnOpt: opts.skipCoreFnOpt
      , skipExprTypes: opts.skipExprTypes
      }
  in
    Driver.compileSourceFromCacheWithCheckOpts host checkOpts cacheDir modKey sourceText
