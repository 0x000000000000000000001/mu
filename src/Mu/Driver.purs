module Mu.Driver
  ( SourceInput
  , CompiledModule
  , CompiledModuleMem
  , ModuleManifestEntry
  , PruneFilter
  , IncrementalOptions
  , IncrementalResult
  , WarmMuCache
  , emptyWarmMuCache
  , compileModules
  , compileModulesMem
  , compileModulesMemWith
  , compileIncremental
  , compileIncrementalWith
  , CacheSession
  , PreparedSource
  , PreparedMaterializeEnv
  , openCacheSession
  , openCacheSessionWithOpts
  , openCacheSessionWithCheckOpts
  , parseMaterializeSource
  , prepareMaterializeFromSession
  , compilePreparedSource
  , materializeFromSession
  , compileModulesFromCache
  , compileModulesFromCacheWithOpts
  , compileModulesFromCacheWithCheckOpts
  , compileSourceFromCache
  , compileSourceFromCacheWithOpts
  , compileSourceFromCacheWithCheckOpts
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl, intercalate)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.String.CodeUnits as SCU
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Mu.Check (CheckOptions, GlobalEnv, ParMapFn(..), checkModuleWithCheckOpts, checkModuleWithPar, defaultCheckOptions, emptyGlobalEnv, extendGlobalEnv)
import Mu.Check.SCC (SCC(..), computeSCCs)
import Mu.CoreFn.ToJson (moduleToJson, moduleToJsonWith)
import Mu.CoreFn.Types (ModuleName)
import Mu.CoreFn.Types as CoreFn
import Mu.Diagnostic (Diagnostic, diagnosticFromErrorString, formatDiagnosticText)
import Mu.Host (MuHost, ReadFileItem, StatItem, WriteFileItem, WriteOutputItem)
import Mu.Module.Externs (CachedInsts, ManifestEntry, decodeInterfaceWith, decodeLocalInstsWith, decodeManifestWith, encodeInterfaceWith, encodeLocalInstsWith, encodeManifestEntryWith, encodeManifestWith, formatVersion)
import Mu.Module.Interface (ClassInfo, InstanceInfo, ModuleInterface, NewtypeInfo)
import Mu.Pure (ChunkBuf, MuPerfOps, emptyBuf, finishBuf, purePerfOps, pushBuf)
import Mu.Pure as Pure
import Mu.Syntax.Ast (SurfaceModule)
import Mu.Syntax.Lexer (extractLeadingComments, tokenizeWith)
import Mu.Syntax.Parser (parseModule)

type SourceInput =
  { path :: String
  , source :: String
  }

type CompiledModule =
  { moduleName :: ModuleName
  , json :: String
  }

type CompiledModuleMem =
  { modKey :: String
  , moduleName :: ModuleName
  , modulePath :: String
  , coreModule :: CoreFn.Module
  , interface :: ModuleInterface
  , ifaceHash :: String
  , transInstHash :: String
  , json :: Maybe String
  , warnings :: Array Diagnostic
  }

type ModuleManifestEntry =
  { name :: String
  , path :: String
  , digest :: String
  , deps :: Array String
  }

type PruneFilter =
  { scopeKey :: String
  , select :: Array { name :: String, path :: String, depsCsv :: String } -> Effect (Set String)
  }

type WarmMuCache =
  { ifaces :: Map String { hash :: String, iface :: ModuleInterface }
  , insts :: Map String { hash :: String, insts :: CachedInsts }
  , globalKeyHashes :: Map String String
  , globalEnv :: GlobalEnv
  , manifestPath :: String
  , manifestRaw :: String
  , manifestEntries :: Array ManifestEntry
  }

emptyWarmMuCache :: WarmMuCache
emptyWarmMuCache =
  { ifaces: Map.empty
  , insts: Map.empty
  , globalKeyHashes: Map.empty
  , globalEnv: emptyGlobalEnv
  , manifestPath: ""
  , manifestRaw: ""
  , manifestEntries: []
  }

type IncrementalOptions =
  { outputDir :: String
  , cacheDir :: String
  , emitCoreFnJson :: Boolean
  , skipSourceUsage :: Boolean
  , skipCoreFnOpt :: Boolean
  , skipExprTypes :: Boolean
  , quiet :: Boolean
  , forceAll :: Boolean
  , skipCacheWrite :: Boolean
  , onModuleCompiled :: Maybe (CompiledModuleMem -> String)
  , pruneFilter :: Maybe PruneFilter
  , warmCache :: Maybe WarmMuCache
  }

type IncrementalResult =
  { compiled :: Array CompiledModuleMem
  , cachedKeys :: Array String
  , orderedKeys :: Array String
  , moduleEntries :: Array ModuleManifestEntry
  , interfaces :: Map ModuleName ModuleInterface
  , warnings :: Array Diagnostic
  , warmCache :: Maybe WarmMuCache
  }

type ParsedInput =
  { path :: String
  , key :: String
  , surf :: SurfaceModule
  , deps :: Set String
  , depList :: Array String
  , depsCsv :: String
  }

type LevelCompiled =
  { modKey :: String
  , moduleName :: ModuleName
  , modulePath :: String
  , coreModule :: CoreFn.Module
  , json :: Maybe String
  , interface :: ModuleInterface
  , localClasses :: Array ClassInfo
  , localInstances :: Array InstanceInfo
  , localNewtypes :: Array NewtypeInfo
  , warnings :: Array Diagnostic
  , ifaceStr :: String
  , ifaceHash :: String
  , hasInsts :: Boolean
  , instsStr :: String
  , transInstHash :: String
  , coreDeps :: Array String
  , depHashes :: Array (Tuple String String)
  }

type ModuleNode =
  { modKey :: String
  , path :: String
  , mtimeNs :: String
  , size :: Int
  , sourceHash :: String
  , deps :: Set String
  , depList :: Array String
  , depsCsv :: String
  , cached :: Maybe ManifestEntry
  , parsed :: Maybe ParsedInput
  , rawSource :: Maybe String
  }

type ModHashes =
  { ifaceHash :: String
  , transInstHash :: String
  }

type IncState =
  { curHashes :: Map String ModHashes
  , loadedIfaces :: Map String ModuleInterface
  , loadedIfaceKeys :: Set String
  , pendingCleanInsts :: ChunkBuf String
  , globalEnv :: GlobalEnv
  , globalLoaded :: Boolean
  , warm :: Maybe WarmMuCache
  , recompiled :: ChunkBuf WriteOutputItem
  , compiledMem :: ChunkBuf CompiledModuleMem
  , cachedKeys :: ChunkBuf String
  , warnings :: ChunkBuf Diagnostic
  , cacheWrites :: ChunkBuf WriteFileItem
  , newManifest :: ChunkBuf ManifestEntry
  , manifestDirty :: Boolean
  }

-- | Pure in-memory multi-module compiler (no disk cache, zero FFI, emits corefn JSON strings).
compileModules :: Array SourceInput -> Either String (Array CompiledModule)
compileModules inputs =
  case compileModulesMem true inputs of
    Left diags -> Left (Pure.joinStrings "\n" (map formatDiagnosticText diags))
    Right mods ->
      Right
        (map
          (\m ->
            { moduleName: m.moduleName
            , json: case m.json of
                Just j -> j
                Nothing -> moduleToJson m.coreModule
            }
          )
          mods
        )

-- | 100% pure PureScript in-memory multi-module compiler returning full TAST `CoreFn.Module` values (zero FFI).
compileModulesMem :: Boolean -> Array SourceInput -> Either (Array Diagnostic) (Array CompiledModuleMem)
compileModulesMem = compileModulesMemWith purePerfOps

-- | In-memory multi-module compiler parameterized by `MuPerfOps` (zero disk I/O).
compileModulesMemWith :: MuPerfOps -> Boolean -> Array SourceInput -> Either (Array Diagnostic) (Array CompiledModuleMem)
compileModulesMemWith perf emitJson inputs = do
  parsed <- collectEither (map (parseOneWith perf) inputs)
  let
    byKey :: Map String ParsedInput
    byKey = foldl (\m p -> Map.insert p.key p m) Map.empty parsed
    depNodes = map (\p -> { name: p.key, deps: p.deps }) parsed
    sccs = computeSCCs depNodes
  orderedKeys <- wrapStrErr (flattenAcyclic sccs)
  let
    depMap = foldl (\m p -> Map.insert p.key p.deps m) Map.empty parsed
    levels = groupIntoLevels orderedKeys depMap
  finalSt <- foldl
    (\acc levelKeys -> case acc of
      Left err -> Left err
      Right st -> do
        levelInputs <- wrapStrErr (lookupParsedLevel byKey levelKeys)
        levelRes <- collectLevelErrors (map (compileOnePureWith perf emitJson st.ifaces st.globalEnv) levelInputs)
        let
          merged =
            foldl
              (\s r ->
                let
                  mem =
                    { modKey: r.modKey
                    , moduleName: r.moduleName
                    , modulePath: r.modulePath
                    , coreModule: r.coreModule
                    , interface: r.interface
                    , ifaceHash: r.ifaceHash
                    , transInstHash: r.transInstHash
                    , json: r.json
                    , warnings: r.warnings
                    }
                in
                  { out: pushBuf s.out mem
                  , ifaces: Map.insert r.modKey r.interface s.ifaces
                  , globalEnv: extendGlobalEnv r.localClasses r.localInstances r.localNewtypes s.globalEnv
                  }
              )
              st
              levelRes
        Right merged
    )
    (Right { out: emptyBuf, ifaces: Map.empty, globalEnv: emptyGlobalEnv })
    levels
  Right (finishBuf finalSt.out)

-- | Full incremental + DAG-parallel compiler backed by `<outputDir>/.mu-cache/` (writes `corefn.json`).
compileIncremental :: MuHost -> String -> Boolean -> Array String -> Effect (Either String Unit)
compileIncremental host outputDir quiet paths = do
  res <-
    compileIncrementalWith
      host
      { outputDir
      , cacheDir: outputDir <> "/.mu-cache"
      , emitCoreFnJson: true
      , skipSourceUsage: false
      , skipCoreFnOpt: false
      , skipExprTypes: false
      , quiet
      , forceAll: false
      , skipCacheWrite: false
      , onModuleCompiled: Nothing
      , pruneFilter: Nothing
      , warmCache: Nothing
      }
      (\_ -> pure unit)
      paths
  pure case res of
    Left diags -> Left (host.perf.joinStrings "\n" (map formatDiagnosticText diags))
    Right _ -> Right unit

encodeModuleJsonWith :: MuHost -> CoreFn.Module -> String
encodeModuleJsonWith host mod = case host.encodeModuleJson of
  Just f -> f mod
  Nothing -> moduleToJsonWith host.perf mod

-- | Configurable incremental + DAG-parallel compiler supporting pure in-memory TAST delivery
-- | (`emitCoreFnJson: false`) and per-level streaming callbacks (`onLevel`).
compileIncrementalWith
  :: MuHost
  -> IncrementalOptions
  -> (Array CompiledModuleMem -> Effect Unit)
  -> Array String
  -> Effect (Either (Array Diagnostic) IncrementalResult)
compileIncrementalWith host opts onLevel rawPaths = do
  let
    perf = host.perf
    paths = dedupStrings rawPaths
    outputDir = opts.outputDir
    cacheDir = opts.cacheDir
    manifestPath = cacheDir <> "/manifest.txt"
    scopePath = cacheDir <> "/prune-scope.txt"
    sourcesScopePath = cacheDir <> "/sources-scope.txt"
    packPath = cacheDir <> "/externs.pack"
    ifaceKey k = k <> ".iface"
    instsKey k = k <> ".insts"
    corefnPath k = outputDir <> "/" <> k <> "/corefn.json"
    isPrimMod k = k == "Prim" || (SCU.length k >= 5 && SCU.take 5 k == "Prim.")
    inputPathSet = Set.fromFoldable paths
    inputPathsHash =
      host.sha256Hex (perf.joinStrings "\n" (Array.fromFoldable inputPathSet))

  -- 1. Load previous manifest + pack index if present (missing/corrupt or forceAll/skipCacheWrite => clean Cold build)
  mRes <-
    if opts.forceAll || opts.skipCacheWrite then pure { ok: false, value: "", error: "" }
    else host.readTextFile manifestPath
  let
    warmHitManifest = case opts.warmCache of
      Just w | mRes.ok && w.manifestPath == manifestPath && w.manifestRaw == mRes.value -> true
      _ -> false
    manifestEntries0 :: Array ManifestEntry
    manifestEntries0 =
      if not mRes.ok then []
      else case opts.warmCache of
        Just w | w.manifestPath == manifestPath && w.manifestRaw == mRes.value ->
          w.manifestEntries
        _ -> case decodeManifestWith perf mRes.value of
          Left _ -> []
          Right entries -> entries
  packFormatOk <-
    if warmHitManifest || Array.null manifestEntries0 then pure true
    else case Array.head manifestEntries0 of
      Nothing -> pure true
      Just firstEntry -> do
        probe <- host.readPackEntries packPath [ ifaceKey firstEntry.modKey ]
        let prefix = formatVersion <> "\n"
        pure case Array.head probe of
          Just it | it.ok -> SCU.take (SCU.length prefix) it.value == prefix
          _ -> false
  let
    manifestEntries :: Array ManifestEntry
    manifestEntries = if packFormatOk then manifestEntries0 else []
    warm0 :: Maybe WarmMuCache
    warm0 = case opts.warmCache of
      Nothing -> Nothing
      Just w ->
        if mRes.ok && (w.manifestPath /= manifestPath || w.manifestRaw /= mRes.value) then
          Just (w { manifestPath = manifestPath, manifestRaw = mRes.value, manifestEntries = manifestEntries })
        else Just w
    manifestByPath :: Map String ManifestEntry
    manifestByPath =
      foldl (\m e -> Map.insert e.sourcePath e m) Map.empty manifestEntries
    isColdManifest = Map.size manifestByPath == 0

  packKeysArr <-
    if isColdManifest then pure []
    else host.packExistingKeys packPath
  scopeRes <-
    if isColdManifest then pure { ok: false, value: "", error: "" }
    else host.readTextFile scopePath
  sourcesScopeRes <-
    if isColdManifest then pure { ok: false, value: "", error: "" }
    else host.readTextFile sourcesScopePath
  let
    existingPackKeys :: Set String
    existingPackKeys = Set.fromFoldable packKeysArr
    desiredScopeKey = case opts.pruneFilter of
      Just pf -> pf.scopeKey
      Nothing -> ""
    manifestPaths = map (\e -> e.sourcePath) manifestEntries
    allManifestPresent = Array.all (\p -> Set.member p inputPathSet) manifestPaths
    sourcesScopeMatches =
      sourcesScopeRes.ok && sourcesScopeRes.value == inputPathsHash
    inputPathsMatchManifest =
      Array.length paths == Map.size manifestByPath && allManifestPresent
    samePruneScope =
      case opts.pruneFilter of
        Just pf ->
          not isColdManifest
            && pf.scopeKey /= ""
            && scopeRes.ok
            && scopeRes.value == pf.scopeKey
            && allManifestPresent
            && (sourcesScopeMatches || inputPathsMatchManifest)
        Nothing -> false
    writeScopeIfNeeded :: Boolean -> Boolean -> Effect Unit
    writeScopeIfNeeded pruneApplied preserveSourcesScope =
      if opts.skipCacheWrite then
        pure unit
      else
        let
          effectiveScopeKey = if pruneApplied then desiredScopeKey else ""
          prevScope = if scopeRes.ok then scopeRes.value else ""
          prevSources = if sourcesScopeRes.ok then sourcesScopeRes.value else ""
          w1 =
            if effectiveScopeKey == prevScope then []
            else [ { path: scopePath, content: effectiveScopeKey } ]
          w2 =
            if (preserveSourcesScope && sourcesScopeRes.ok) || inputPathsHash == prevSources then []
            else [ { path: sourcesScopePath, content: inputPathsHash } ]
          writes = w1 <> w2
        in
          if Array.null writes then
            pure unit
          else do
            _ <- host.writeFilesPar writes
            pure unit

    runWithNodes
      :: { applyPrune :: Boolean, alreadyPruned :: Boolean, preserveSourcesScope :: Boolean }
      -> Array ModuleNode
      -> Array ModuleNode
      -> Effect (Either (Array Diagnostic) IncrementalResult)
    runWithNodes cfg cleanNodesArr readNodes = do
      let allNodes0 = cleanNodesArr <> readNodes
      Tuple allNodes pruneApplied <-
        if not cfg.applyPrune then pure (Tuple allNodes0 cfg.alreadyPruned)
        else case opts.pruneFilter of
          Nothing -> pure (Tuple allNodes0 false)
          Just pf -> do
            keepSet <- pf.select (map (\n -> { name: n.modKey, path: n.path, depsCsv: n.depsCsv }) allNodes0)
            if Set.isEmpty keepSet then pure (Tuple allNodes0 false)
            else pure (Tuple (Array.filter (\n -> Set.member n.modKey keepSet) allNodes0) true)
      let dagPlan = perf.buildDagPlan (map (\n -> n.modKey) allNodes) (map (\n -> n.depsCsv) allNodes)
      case Array.head dagPlan.order of
        Just (-1) ->
          case flattenAcyclic (computeSCCs (map (\n -> { name: n.modKey, deps: n.deps }) allNodes)) of
            Left err -> pure (Left [ diagnosticFromErrorString Nothing Nothing err ])
            Right _ -> pure (Left [ diagnosticFromErrorString Nothing Nothing "mu: cyclic module dependency detected" ])
        _ -> do
          let orderedNodes = Array.mapMaybe (\i -> Array.index allNodes i) dagPlan.order
          if isColdManifest && Array.length orderedNodes > 8 then do
            resCold <- runColdDag host opts onLevel outputDir manifestPath packPath orderedNodes dagPlan.depOffsets dagPlan.depFlat
            case resCold of
              Left err -> pure (Left err)
              Right r -> do
                writeScopeIfNeeded pruneApplied cfg.preserveSourcesScope
                pure (Right r)
          else do
            let
              byKey :: Map String ModuleNode
              byKey = foldl (\m n -> Map.insert n.modKey n m) Map.empty allNodes
              orderedKeys = map (\n -> n.modKey) orderedNodes
              idxByKey :: Map String Int
              idxByKey =
                (foldl
                  (\acc k -> { m: Map.insert k acc.i acc.m, i: acc.i + 1 })
                  { m: Map.empty, i: 0 }
                  orderedKeys
                ).m
              dagCtx = { depOffsets: dagPlan.depOffsets, depFlat: dagPlan.depFlat, idxByKey }
              levels = groupIntoLevelsFast orderedKeys dagPlan.depOffsets dagPlan.depFlat
              initSt :: IncState
              initSt =
                { curHashes: Map.empty
                , loadedIfaces: Map.empty
                , loadedIfaceKeys: Set.empty
                , pendingCleanInsts: emptyBuf
                , globalEnv: emptyGlobalEnv
                , globalLoaded: false
                , warm: warm0
                , recompiled: emptyBuf
                , compiledMem: emptyBuf
                , cachedKeys: emptyBuf
                , warnings: emptyBuf
                , cacheWrites: emptyBuf
                , newManifest: emptyBuf
                , manifestDirty: not (Array.null readNodes) || Array.length allNodes /= Map.size manifestByPath
                }
            eFinal <- runLevels host opts onLevel packPath ifaceKey instsKey dagCtx byKey levels 0 initSt
            case eFinal of
              Left err -> pure (Left err)
              Right finalSt -> do
                let
                  recompiledArr = finishBuf finalSt.recompiled
                  cacheWritesArr = finishBuf finalSt.cacheWrites
                  finalManifest = finishBuf finalSt.newManifest
                wrOut <-
                  if not opts.emitCoreFnJson || Array.null recompiledArr then pure { ok: true, error: "" }
                  else host.writeOutputsPar outputDir opts.quiet recompiledArr
                if not wrOut.ok then
                  pure (Left [ diagnosticFromErrorString Nothing Nothing wrOut.error ])
                else do
                  wrPack <-
                    if opts.skipCacheWrite || (Array.null cacheWritesArr && not isColdManifest) then
                      pure { ok: true, error: "" }
                    else
                      host.writePackEntries packPath isColdManifest cacheWritesArr
                  if not wrPack.ok then
                    pure (Left [ diagnosticFromErrorString Nothing Nothing wrPack.error ])
                  else do
                    let
                      mbEncodedManifest =
                        if not opts.skipCacheWrite && (finalSt.manifestDirty || not (Array.null cacheWritesArr)) then
                          Just (encodeManifestWith perf finalManifest)
                        else
                          Nothing
                    wrManifest <- case mbEncodedManifest of
                      Just encoded ->
                        host.writeFilesPar
                          [ { path: manifestPath
                            , content: encoded
                            }
                          ]
                      Nothing ->
                        pure { ok: true, error: "" }
                    if not wrManifest.ok then
                      pure (Left [ diagnosticFromErrorString Nothing Nothing wrManifest.error ])
                    else do
                      writeScopeIfNeeded pruneApplied cfg.preserveSourcesScope
                      let
                        finalWarm = case finalSt.warm, mbEncodedManifest of
                          Just w, Just encoded ->
                            Just (w { manifestPath = manifestPath, manifestRaw = encoded, manifestEntries = finalManifest })
                          w, _ -> w
                      pure
                        (Right
                          { compiled: finishBuf finalSt.compiledMem
                          , cachedKeys: finishBuf finalSt.cachedKeys
                          , orderedKeys
                          , moduleEntries: map (manifestEntryToSummary host) finalManifest
                          , interfaces:
                              foldl
                                (\m iface -> Map.insert iface.moduleName iface m)
                                Map.empty
                                (Map.values finalSt.loadedIfaces)
                          , warnings: finishBuf finalSt.warnings
                          , warmCache: finalWarm
                          }
                        )

    runFullScan :: Effect (Either (Array Diagnostic) IncrementalResult)
    runFullScan =
      if isColdManifest && opts.skipCacheWrite then do
        -- Cold no-cache build: skip statFilesPar (saves 300-2700 stat syscalls) AND skip the
        -- synchronous full-parse barrier. Each module's lightweight header builds the DAG graph,
        -- and full lex+parse runs pipelined inside `runColdDag` workers so `SurfaceModule` ASTs
        -- are dropped immediately after typechecking (cutting peak RSS & wall tail latency).
        nodeRes <- case opts.pruneFilter of
          Just pf | pf.scopeKey /= "" && Array.length paths > 16 ->
            readColdPrunedNodes host perf pf paths
          _ -> do
            readItems <-
              if Array.null paths then pure []
              else host.readTextFilesPar paths
            case collectReadErrors readItems of
              Left err -> pure (Left [ diagnosticFromErrorString Nothing Nothing err ])
              Right readContents -> case opts.pruneFilter of
                Nothing -> pure (buildColdNodes host perf readContents)
                Just pf -> pruneReadContentsNodes host perf pf readContents
        case nodeRes of
          Left err -> pure (Left err)
          Right readNodes ->
            let
              needPrune = case opts.pruneFilter of
                Nothing -> true
                Just _ -> false
            in
              runWithNodes { applyPrune: needPrune, alreadyPruned: false, preserveSourcesScope: false } [] readNodes
      else do
      -- 2. Stat all source files in parallel
      srcStats <- host.statFilesPar paths
      case findMissingStat srcStats of
        Just missingPath ->
          pure (Left [ diagnosticFromErrorString Nothing (Just missingPath) ("mu: failed to read " <> missingPath <> ": file not found") ])
        Nothing -> do
          -- 3. Verify corefn.json exists only when JSON emission is enabled (pack keys already checked in memory)
          let
            candEntries =
              Array.mapMaybe (\st -> Map.lookup st.path manifestByPath) srcStats
            corefnCheckPaths =
              if opts.emitCoreFnJson then map (\e -> corefnPath e.modKey) candEntries
              else []
          corefnStats <-
            if Array.null corefnCheckPaths then pure []
            else host.statFilesPar corefnCheckPaths
          let
            existingCorefns :: Set String
            existingCorefns =
              foldl (\s st -> if st.exists then Set.insert st.path s else s) Set.empty corefnStats

            entryFilesOk :: ManifestEntry -> Boolean
            entryFilesOk e =
              (not opts.emitCoreFnJson || Set.member (corefnPath e.modKey) existingCorefns)
                && Set.member (ifaceKey e.modKey) existingPackKeys
                && (not e.hasInsts || Set.member (instsKey e.modKey) existingPackKeys)

            partitioned =
              foldl
                (\acc st ->
                  case Map.lookup st.path manifestByPath of
                    Just e | entryFilesOk e && st.mtimeNs == e.mtimeNs && st.size == e.size ->
                      let
                        node =
                          { modKey: e.modKey
                          , path: st.path
                          , mtimeNs: st.mtimeNs
                          , size: st.size
                          , sourceHash: e.sourceHash
                          , deps: Set.fromFoldable e.deps
                          , depList: e.deps
                          , depsCsv: perf.joinStrings "," e.deps
                          , cached: Just e
                          , parsed: Nothing
                          , rawSource: Nothing
                          }
                      in
                        acc { cleanNodes = pushBuf acc.cleanNodes node }
                    _ ->
                      acc { toReadStats = pushBuf acc.toReadStats st }
                )
                { cleanNodes: emptyBuf, toReadStats: emptyBuf }
                srcStats
            toReadStatsArr = finishBuf partitioned.toReadStats
            fastExitScopeOk = case opts.pruneFilter of
              Nothing -> not scopeRes.ok || scopeRes.value == ""
              Just pf ->
                pf.scopeKey /= ""
                  && scopeRes.ok
                  && scopeRes.value == pf.scopeKey
                  && (sourcesScopeMatches || inputPathsMatchManifest)

          -- Fast no-op exit: every source file matches manifest mtime+size, all outputs & cache entries exist, and no files were removed.
          if Array.null toReadStatsArr
            && partitioned.cleanNodes.len == Map.size manifestByPath
            && fastExitScopeOk then do
            writeScopeIfNeeded (desiredScopeKey /= "") false
            let
              cleanNodes = finishBuf partitioned.cleanNodes
              cleanKeys = map (\n -> n.modKey) cleanNodes
              entries = Array.mapMaybe (\n -> map (manifestEntryToSummary host) n.cached) cleanNodes
            pure
              (Right
                { compiled: []
                , cachedKeys: cleanKeys
                , orderedKeys: cleanKeys
                , moduleEntries: entries
                , interfaces: Map.empty
                , warnings: []
                , warmCache: warm0
                }
              )
          else do
            -- 4. Parallel read + hash + parse only for files that changed or are new
            readItems <-
              if Array.null toReadStatsArr then pure []
              else host.readTextFilesPar (map (\st -> st.path) toReadStatsArr)

            case collectReadErrors readItems of
              Left err -> pure (Left [ diagnosticFromErrorString Nothing Nothing err ])
              Right readContents -> do
                let
                  cleanNodesArr0 = finishBuf partitioned.cleanNodes
                  statByPath =
                    foldl (\m st -> Map.insert st.path st m) Map.empty toReadStatsArr
                pruneInfo <- case opts.pruneFilter of
                  Nothing ->
                    pure { keptClean: cleanNodesArr0, keptRead: readContents, didPrune: true, pruneApplied: false }
                  Just pf -> do
                    let
                      scanEntry it =
                        case scanModuleHeader perf it.value of
                          Just hdr -> Right { name: hdr.key, path: it.path, depsCsv: hdr.depsCsv }
                          Nothing -> case parseOneWith perf { path: it.path, source: it.value } of
                            Left err -> Left err
                            Right p -> Right { name: p.key, path: it.path, depsCsv: p.depsCsv }
                      scannedRes = host.parMap scanEntry readContents
                    case collectEither scannedRes of
                      Left _ ->
                        pure { keptClean: cleanNodesArr0, keptRead: readContents, didPrune: false, pruneApplied: false }
                      Right headerItems -> do
                        let
                          cleanItems = map (\n -> { name: n.modKey, path: n.path, depsCsv: n.depsCsv }) cleanNodesArr0
                        keepSet <- pf.select (cleanItems <> headerItems)
                        if Set.isEmpty keepSet then
                          pure { keptClean: cleanNodesArr0, keptRead: readContents, didPrune: true, pruneApplied: false }
                        else
                          let
                            keptPaths =
                              foldl
                                (\s h -> if Set.member h.name keepSet then Set.insert h.path s else s)
                                Set.empty
                                headerItems
                            keptClean = Array.filter (\n -> Set.member n.modKey keepSet) cleanNodesArr0
                            keptRead = Array.filter (\it -> Set.member it.path keptPaths) readContents
                          in
                            pure { keptClean, keptRead, didPrune: true, pruneApplied: true }

                let
                  hashed =
                    host.parMap
                      (\it ->
                        let
                          sh = if opts.skipCacheWrite then "" else host.sha256Hex it.value
                          st = case Map.lookup it.path statByPath of
                            Just x -> x
                            Nothing -> { path: it.path, exists: true, mtimeNs: "", size: 0 }
                        in
                          case Map.lookup it.path manifestByPath of
                            Just e | entryFilesOk e && sh == e.sourceHash ->
                              Right
                                { modKey: e.modKey
                                , path: it.path
                                , mtimeNs: st.mtimeNs
                                , size: st.size
                                , sourceHash: sh
                                , deps: Set.fromFoldable e.deps
                                , depList: e.deps
                                , depsCsv: perf.joinStrings "," e.deps
                                , cached: Just (e { mtimeNs = st.mtimeNs, size = st.size })
                                , parsed: Nothing
                                , rawSource: Nothing
                                }
                            _ ->
                              case parseOneWith perf { path: it.path, source: it.value } of
                                Left err -> Left err
                                Right p ->
                                  Right
                                    { modKey: p.key
                                    , path: it.path
                                    , mtimeNs: st.mtimeNs
                                    , size: st.size
                                    , sourceHash: sh
                                    , deps: p.deps
                                    , depList: p.depList
                                    , depsCsv: p.depsCsv
                                    , cached: Nothing
                                    , parsed: Just p
                                    , rawSource: Nothing
                                    }
                      )
                      pruneInfo.keptRead

                case collectEither hashed of
                  Left err -> pure (Left err)
                  Right readNodes ->
                    runWithNodes
                      { applyPrune: not pruneInfo.didPrune
                      , alreadyPruned: pruneInfo.pruneApplied
                      , preserveSourcesScope: false
                      }
                      pruneInfo.keptClean
                      readNodes

  -- Fast scoped path when `--main` prune scope and source set match the previous manifest:
  -- only stat the previously reachable modules (~1,292 instead of 2,710). If all
  -- are clean, return immediately; if any changed without adding imports outside
  -- the manifest, recompile strictly within the scoped graph.
  if samePruneScope then do
    if not allManifestPresent then runFullScan
    else do
      scopedStats <- host.statFilesPar manifestPaths
      case findMissingStat scopedStats of
        Just _ -> runFullScan
        Nothing -> do
          let
            corefnCheckPaths =
              if opts.emitCoreFnJson then map (\e -> corefnPath e.modKey) manifestEntries
              else []
          corefnStats <-
            if Array.null corefnCheckPaths then pure []
            else host.statFilesPar corefnCheckPaths
          let
            existingCorefns =
              foldl (\s st -> if st.exists then Set.insert st.path s else s) Set.empty corefnStats
            entryFilesOk e =
              (not opts.emitCoreFnJson || Set.member (corefnPath e.modKey) existingCorefns)
                && Set.member (ifaceKey e.modKey) existingPackKeys
                && (not e.hasInsts || Set.member (instsKey e.modKey) existingPackKeys)
            partitioned =
              foldl
                (\acc st ->
                  case Map.lookup st.path manifestByPath of
                    Just e | entryFilesOk e && st.mtimeNs == e.mtimeNs && st.size == e.size ->
                      let
                        node =
                          { modKey: e.modKey
                          , path: st.path
                          , mtimeNs: st.mtimeNs
                          , size: st.size
                          , sourceHash: e.sourceHash
                          , deps: Set.fromFoldable e.deps
                          , depList: e.deps
                          , depsCsv: perf.joinStrings "," e.deps
                          , cached: Just e
                          , parsed: Nothing
                          , rawSource: Nothing
                          }
                      in
                        acc { cleanNodes = pushBuf acc.cleanNodes node }
                    _ ->
                      acc { toReadStats = pushBuf acc.toReadStats st }
                )
                { cleanNodes: emptyBuf, toReadStats: emptyBuf }
                scopedStats
            toReadStatsArr = finishBuf partitioned.toReadStats
          if Array.null toReadStatsArr then do
            let
              cleanNodes = finishBuf partitioned.cleanNodes
              cleanKeys = map (\n -> n.modKey) cleanNodes
              entries = Array.mapMaybe (\n -> map (manifestEntryToSummary host) n.cached) cleanNodes
            pure
              (Right
                { compiled: []
                , cachedKeys: cleanKeys
                , orderedKeys: cleanKeys
                , moduleEntries: entries
                , interfaces: Map.empty
                , warnings: []
                , warmCache: warm0
                }
              )
          else do
            readItems <- host.readTextFilesPar (map (\st -> st.path) toReadStatsArr)
            case collectReadErrors readItems of
              Left err -> pure (Left [ diagnosticFromErrorString Nothing Nothing err ])
              Right readContents -> do
                let
                  statByPath =
                    foldl (\m st -> Map.insert st.path st m) Map.empty toReadStatsArr
                  hashed =
                    host.parMap
                      (\it ->
                        let
                          sh = if opts.skipCacheWrite then "" else host.sha256Hex it.value
                          st = case Map.lookup it.path statByPath of
                            Just x -> x
                            Nothing -> { path: it.path, exists: true, mtimeNs: "", size: 0 }
                        in
                          case Map.lookup it.path manifestByPath of
                            Just e | entryFilesOk e && sh == e.sourceHash ->
                              Right
                                { modKey: e.modKey
                                , path: it.path
                                , mtimeNs: st.mtimeNs
                                , size: st.size
                                , sourceHash: sh
                                , deps: Set.fromFoldable e.deps
                                , depList: e.deps
                                , depsCsv: perf.joinStrings "," e.deps
                                , cached: Just (e { mtimeNs = st.mtimeNs, size = st.size })
                                , parsed: Nothing
                                , rawSource: Nothing
                                }
                            _ ->
                              case parseOneWith perf { path: it.path, source: it.value } of
                                Left err -> Left err
                                Right p ->
                                  Right
                                    { modKey: p.key
                                    , path: it.path
                                    , mtimeNs: st.mtimeNs
                                    , size: st.size
                                    , sourceHash: sh
                                    , deps: p.deps
                                    , depList: p.depList
                                    , depsCsv: p.depsCsv
                                    , cached: Nothing
                                    , parsed: Just p
                                    , rawSource: Nothing
                                    }
                      )
                      readContents
                case collectEither hashed of
                  Left err -> pure (Left err)
                  Right readNodes -> do
                    let
                      manifestModSet =
                        foldl (\s e -> Set.insert e.modKey s) Set.empty manifestEntries
                      -- Stay in the fast scoped graph only if every changed module kept its
                      -- name and all of its imports remain within the known scoped modules.
                      staysInScope =
                        Array.all
                          (\n ->
                            Set.member n.modKey manifestModSet
                              && Array.all (\d -> isPrimMod d || Set.member d manifestModSet) n.depList
                          )
                          readNodes
                    if staysInScope then
                      runWithNodes { applyPrune: false, alreadyPruned: true, preserveSourcesScope: true } (finishBuf partitioned.cleanNodes) readNodes
                    else
                      runFullScan
  else
    runFullScan

type DagEnv =
  { curHashes :: Map String ModHashes
  , ifaces :: Map String ModuleInterface
  , globalEnv :: GlobalEnv
  }

type DagCompiled =
  { modKey :: String
  , moduleName :: ModuleName
  , modulePath :: String
  , mCoreModule :: Maybe CoreFn.Module
  , mJson :: Maybe String
  , interface :: ModuleInterface
  , localClasses :: Array ClassInfo
  , localInstances :: Array InstanceInfo
  , localNewtypes :: Array NewtypeInfo
  , warnings :: Array Diagnostic
  , ifaceStr :: String
  , ifaceHash :: String
  , hasInsts :: Boolean
  , instsStr :: String
  , transInstHash :: String
  , manifestEntryStr :: String
  , summaryEntry :: ModuleManifestEntry
  }

runColdDag
  :: MuHost
  -> IncrementalOptions
  -> (Array CompiledModuleMem -> Effect Unit)
  -> String
  -> String
  -> String
  -> Array ModuleNode
  -> Array Int
  -> Array Int
  -> Effect (Either (Array Diagnostic) IncrementalResult)
runColdDag host opts onLevel outputDir manifestPath packPath orderedNodes depOffsets depFlat = do
  outTok <-
    if opts.emitCoreFnJson then host.startAsyncOutputWriter outputDir
    else pure 0
  let
    perf = host.perf
    sizes = map (\n -> n.size) orderedNodes
    initEnv :: DagEnv
    initEnv = { curHashes: Map.empty, ifaces: Map.empty, globalEnv: emptyGlobalEnv }

    worker :: DagEnv -> Int -> Either (Array Diagnostic) DagCompiled
    worker snap idx =
      case Array.index orderedNodes idx of
        Nothing -> Left [ diagnosticFromErrorString Nothing Nothing "internal error: invalid DAG node index" ]
        Just node ->
          case
            (case node.parsed of
              Just p -> Right p
              Nothing -> case node.rawSource of
                Just src -> parseOneWith perf { path: node.path, source: src }
                Nothing -> Left [ diagnosticFromErrorString (Just node.modKey) (Just node.path) ("internal error: missing parsed AST for " <> node.modKey) ]
            ) of
            Left err -> Left err
            Right parsed -> do
              let checkOpts = { skipSourceUsage: opts.skipSourceUsage, skipCoreFnOpt: opts.skipCoreFnOpt, skipExprTypes: opts.skipExprTypes }
              res <- checkModuleWithPar (ParMapFn host.parMap) checkOpts perf snap.ifaces snap.globalEnv node.path parsed.surf
              let
                Tuple writeErr mDeferredJson =
                  if opts.emitCoreFnJson then
                    let j = encodeModuleJsonWith host res.coreModule
                    in
                      if outTok > 0 then
                        Tuple (host.enqueueOutputFile outTok parsed.key j) Nothing
                      else
                        Tuple "" (Just j)
                  else
                    Tuple "" Nothing
              if writeErr /= "" then
                Left [ diagnosticFromErrorString (Just parsed.key) (Just node.path) writeErr ]
              else
                let
                  hasInsts = not (Array.null res.localClasses) || not (Array.null res.localInstances) || not (Array.null res.localNewtypes)
                  cacheInfo =
                    if opts.skipCacheWrite then
                      { ifaceStr: ""
                      , ifaceHash: ""
                      , instsStr: ""
                      , transInstHash: ""
                      , manifestEntryStr: ""
                      , summaryEntry:
                          { name: parsed.key
                          , path: node.path
                          , digest: ""
                          , deps: node.depList
                          }
                      }
                    else
                      let
                        ifaceStr = encodeInterfaceWith perf res.interface
                        ifaceHash = host.sha256Hex ifaceStr
                        instsStr = if hasInsts then encodeLocalInstsWith perf res.localClasses res.localInstances res.localNewtypes else ""
                        cDeps = coreModuleDeps perf node.deps parsed.key res.coreModule
                        localDeps = Array.filter (\d -> Map.member d snap.curHashes) cDeps
                        depHashes = computeDepHashes localDeps snap.curHashes
                        transInstHash = computeTransInstHash host instsStr localDeps snap.curHashes
                        entry =
                          { modKey: parsed.key
                          , sourcePath: node.path
                          , mtimeNs: node.mtimeNs
                          , size: node.size
                          , sourceHash: node.sourceHash
                          , ifaceHash
                          , transInstHash
                          , hasInsts
                          , deps: cDeps
                          , depHashes
                          }
                      in
                        { ifaceStr
                        , ifaceHash
                        , instsStr
                        , transInstHash
                        , manifestEntryStr: encodeManifestEntryWith perf entry
                        , summaryEntry: manifestEntryToSummary host entry
                        }
                  Tuple streamErr mCore = case opts.onModuleCompiled of
                    Just emitFn ->
                      let
                        cm =
                          { modKey: parsed.key
                          , moduleName: res.coreModule.moduleName
                          , modulePath: node.path
                          , coreModule: res.coreModule
                          , interface: res.interface
                          , ifaceHash: cacheInfo.ifaceHash
                          , transInstHash: cacheInfo.transInstHash
                          , json: Nothing
                          , warnings: res.warnings
                          }
                      in
                        Tuple (emitFn cm) Nothing
                    Nothing ->
                      Tuple "" (if opts.emitCoreFnJson then Nothing else Just res.coreModule)
                in
                  if streamErr /= "" then
                    Left [ diagnosticFromErrorString (Just parsed.key) (Just node.path) streamErr ]
                  else
                    Right
                      { modKey: parsed.key
                      , moduleName: res.coreModule.moduleName
                      , modulePath: node.path
                      , mCoreModule: mCore
                      , mJson: mDeferredJson
                      , interface: res.interface
                      , localClasses: res.localClasses
                      , localInstances: res.localInstances
                      , localNewtypes: res.localNewtypes
                      , warnings: res.warnings
                      , ifaceStr: cacheInfo.ifaceStr
                      , ifaceHash: cacheInfo.ifaceHash
                      , hasInsts
                      , instsStr: cacheInfo.instsStr
                      , transInstHash: cacheInfo.transInstHash
                      , manifestEntryStr: cacheInfo.manifestEntryStr
                      , summaryEntry: cacheInfo.summaryEntry
                      }

    commit :: Either (Array Diagnostic) DagCompiled -> DagEnv -> DagEnv
    commit eRes env = case eRes of
      Left _ -> env
      Right r ->
        { curHashes:
            if opts.skipCacheWrite then env.curHashes
            else Map.insert r.modKey { ifaceHash: r.ifaceHash, transInstHash: r.transInstHash } env.curHashes
        , ifaces: Map.insert r.modKey r.interface env.ifaces
        , globalEnv:
            if r.hasInsts then extendGlobalEnv r.localClasses r.localInstances r.localNewtypes env.globalEnv
            else env.globalEnv
        }

    isErr :: Either (Array Diagnostic) DagCompiled -> Boolean
    isErr = case _ of
      Left _ -> true
      Right _ -> false

    rawResults = host.runDag outTok depOffsets depFlat sizes initEnv worker commit isErr

  flushRes <-
    if opts.emitCoreFnJson && outTok > 0 then host.flushAsyncOutputWriter rawResults
    else pure { ok: true, error: "" }

  case collectLevelErrors rawResults of
    Left err -> pure (Left err)
    Right compiledArr ->
      if not flushRes.ok then
        pure (Left [ diagnosticFromErrorString Nothing Nothing flushRes.error ])
      else do
        wrDeferred <-
          if opts.emitCoreFnJson && outTok == 0 then
            let
              deferredItems =
                Array.mapMaybe
                  (\r -> map (\j -> { modName: r.modKey, json: j }) r.mJson)
                  compiledArr
            in
              host.writeOutputsPar outputDir opts.quiet deferredItems
          else
            pure { ok: true, error: "" }
        if not wrDeferred.ok then
          pure (Left [ diagnosticFromErrorString Nothing Nothing wrDeferred.error ])
        else do
          let
            orderedKeys = map (\r -> r.modKey) compiledArr
            ifaceStrs = map (\r -> r.ifaceStr) compiledArr
            instsStrs = map (\r -> r.instsStr) compiledArr
            manifestEntryStrs = map (\r -> r.manifestEntryStr) compiledArr
          wrCache <-
            if opts.skipCacheWrite then pure { ok: true, error: "" }
            else host.writeColdCache packPath manifestPath orderedKeys ifaceStrs instsStrs manifestEntryStrs
          if not wrCache.ok then
            pure (Left [ diagnosticFromErrorString Nothing Nothing wrCache.error ])
          else do
            if opts.emitCoreFnJson && outTok > 0 then
              host.printCompiledSummary outputDir opts.quiet orderedKeys
            else
              pure unit
            let
              compiledMemArr =
                if opts.emitCoreFnJson then []
                else
                  Array.mapMaybe
                    (\r -> map (\cm ->
                      { modKey: r.modKey
                      , moduleName: r.moduleName
                      , modulePath: r.modulePath
                      , coreModule: cm
                      , interface: r.interface
                      , ifaceHash: r.ifaceHash
                      , transInstHash: r.transInstHash
                      , json: Nothing
                      , warnings: r.warnings
                      }) r.mCoreModule)
                    compiledArr
              ifacesMap =
                if opts.emitCoreFnJson then Map.empty
                else foldl (\m r -> Map.insert r.moduleName r.interface m) Map.empty compiledArr
              allWarnings = Array.concatMap (\r -> r.warnings) compiledArr
              summaries = map (\r -> r.summaryEntry) compiledArr
              coldWarm = case opts.warmCache of
                Nothing -> Nothing
                Just w0 ->
                  Just
                    (foldl
                      (\w r ->
                        let
                          ifaces' = Map.insert r.modKey { hash: r.ifaceHash, iface: r.interface } w.ifaces
                          instHash = r.ifaceHash <> ":" <> r.transInstHash
                          insts' =
                            if r.hasInsts then
                              Map.insert r.modKey
                                { hash: instHash
                                , insts: { localClasses: r.localClasses, localInstances: r.localInstances, localNewtypes: r.localNewtypes }
                                }
                                w.insts
                            else w.insts
                          globalKeyHashes' =
                            if r.hasInsts then Map.insert r.modKey instHash w.globalKeyHashes
                            else w.globalKeyHashes
                          globalEnv' =
                            if r.hasInsts then extendGlobalEnv r.localClasses r.localInstances r.localNewtypes w.globalEnv
                            else w.globalEnv
                        in
                          w { ifaces = ifaces', insts = insts', globalKeyHashes = globalKeyHashes', globalEnv = globalEnv' }
                      )
                      (w0 { globalKeyHashes = Map.empty, globalEnv = emptyGlobalEnv })
                      compiledArr
                    )
            if not (Array.null compiledMemArr) then onLevel compiledMemArr else pure unit
            pure
              (Right
                { compiled: compiledMemArr
                , cachedKeys: []
                , orderedKeys
                , moduleEntries: summaries
                , interfaces: ifacesMap
                , warnings: allWarnings
                , warmCache: coldWarm
                }
              )

type IncDagCtx =
  { depOffsets :: Array Int
  , depFlat :: Array Int
  , idxByKey :: Map String Int
  }

stdlibPreSeedKeys :: Array String
stdlibPreSeedKeys =
  [ "Data.Generic.Rep", "Data.Ordering", "Data.Eq", "Data.Ord", "Data.HeytingAlgebra", "Data.Functor", "Data.Semigroup", "Data.Monoid", "Control.Apply", "Control.Applicative", "Data.Foldable", "Data.Traversable", "Data.Tuple", "Data.Either" ]

runLevels
  :: MuHost
  -> IncrementalOptions
  -> (Array CompiledModuleMem -> Effect Unit)
  -> String
  -> (String -> String)
  -> (String -> String)
  -> IncDagCtx
  -> Map String ModuleNode
  -> Array (Array String)
  -> Int
  -> IncState
  -> Effect (Either (Array Diagnostic) IncState)
runLevels host opts onLevel packPath ifaceKey instsKey dagCtx byKey levels idx st =
  let perf = host.perf
  in
  case Array.index levels idx of
    Nothing -> pure (Right st)
    Just levelKeys -> do
      let
        classify acc key =
          case Map.lookup key byKey of
            Nothing -> acc
            Just node ->
              case node.parsed of
                Nothing ->
                  case node.cached of
                    Just e | depsHashesMatchFast node.depList byKey e.depHashes st.curHashes ->
                      acc { clean = pushBuf acc.clean { key, node, entry: e } }
                    _ ->
                      acc { dirty = pushBuf acc.dirty { key, node, localDeps: Array.filter (\d -> Map.member d byKey) node.depList } }
                Just _ ->
                  acc { dirty = pushBuf acc.dirty { key, node, localDeps: Array.filter (\d -> Map.member d byKey) node.depList } }

        part = foldl classify { clean: emptyBuf, dirty: emptyBuf } levelKeys
        cleanArr = finishBuf part.clean
        dirtyArr = finishBuf part.dirty

      if Array.null dirtyArr then do
        -- Fast path: entire DAG level is clean! Zero I/O, zero decoding, zero typechecking.
        let
          st1 =
            foldl
              (\s c ->
                { curHashes: Map.insert c.key { ifaceHash: c.entry.ifaceHash, transInstHash: c.entry.transInstHash } s.curHashes
                , loadedIfaces: s.loadedIfaces
                , loadedIfaceKeys: s.loadedIfaceKeys
                , pendingCleanInsts:
                    if c.entry.hasInsts then pushBuf s.pendingCleanInsts c.key
                    else s.pendingCleanInsts
                , globalEnv: s.globalEnv
                , globalLoaded: s.globalLoaded
                , warm: s.warm
                , recompiled: s.recompiled
                , compiledMem: s.compiledMem
                , cachedKeys: pushBuf s.cachedKeys c.key
                , warnings: s.warnings
                , cacheWrites: s.cacheWrites
                , newManifest: pushBuf s.newManifest c.entry
                , manifestDirty: s.manifestDirty
                }
              )
              st
              cleanArr
        runLevels host opts onLevel packPath ifaceKey instsKey dagCtx byKey levels (idx + 1) st1
      else do
        -- 1. Flush only pending clean .insts that are transitive ancestors of dirty modules (or stdlib pre-seeds)
        let
          pendingAll = finishBuf st.pendingCleanInsts
          partitionedPending =
            if Array.null pendingAll then { toFlush: [], stillPending: emptyBuf }
            else
              let
                seedIdxs =
                  Array.mapMaybe (\d -> Map.lookup d.key dagCtx.idxByKey) dirtyArr
                    <> Array.mapMaybe (\k -> Map.lookup k dagCtx.idxByKey) stdlibPreSeedKeys
                ancMask = perf.computeAncestors dagCtx.depOffsets dagCtx.depFlat seedIdxs
                partP =
                  foldl
                    (\acc k ->
                      let
                        needed = case Map.lookup k dagCtx.idxByKey of
                          Just ki -> Array.index ancMask ki == Just true
                          Nothing -> true
                      in
                        if needed then acc { fl = pushBuf acc.fl k }
                        else acc { sp = pushBuf acc.sp k }
                    )
                    { fl: emptyBuf, sp: emptyBuf }
                    pendingAll
              in
                { toFlush: finishBuf partP.fl, stillPending: partP.sp }
        eGlobal <- flushPendingInsts host packPath instsKey st.curHashes st.globalLoaded st.warm partitionedPending.toFlush st.globalEnv
        case eGlobal of
          Left err -> pure (Left [ diagnosticFromErrorString Nothing Nothing err ])
          Right { globalEnv: globalEnv1, warm: warm1, loaded: globalLoaded1 } -> do
            -- 2. Parse any cascading-dirty modules whose source didn't change (dep interface changed)
            let
              needParseDirty =
                Array.filter
                  (\d -> case d.node.parsed of
                    Nothing -> true
                    Just _ -> false
                  )
                  dirtyArr
            eExtraParsed <-
              if Array.null needParseDirty then pure (Right Map.empty)
              else do
                rItems <- host.readTextFilesPar (map (\d -> d.node.path) needParseDirty)
                case collectReadErrors rItems of
                  Left err -> pure (Left [ diagnosticFromErrorString Nothing Nothing err ])
                  Right contents ->
                    let
                      parsedArr = host.parMap (\it -> parseOneWith perf { path: it.path, source: it.value }) contents
                    in
                      case collectEither parsedArr of
                        Left err -> pure (Left err)
                        Right ps -> pure (Right (foldl (\m p -> Map.insert p.key p m) Map.empty ps))
            case eExtraParsed of
              Left err -> pure (Left err)
              Right extraParsedMap -> do
                -- 3. Lazy-load .iface for all direct imports of dirty modules (+ stdlib pre-seeds + 1-hop op targets)
                let
                  neededIfaceKeys0 =
                    foldl
                      (\s d ->
                        foldl
                          (\s' dep ->
                            if Map.member dep byKey && not (Set.member dep st.loadedIfaceKeys) then
                              Set.insert dep s'
                            else
                              s'
                          )
                          s
                          d.localDeps
                      )
                      Set.empty
                      dirtyArr
                  neededIfaceKeys =
                    foldl
                      (\s pk ->
                        if Map.member pk st.curHashes && not (Set.member pk st.loadedIfaceKeys) then
                          Set.insert pk s
                        else
                          s
                      )
                      neededIfaceKeys0
                      stdlibPreSeedKeys
                eIfaces1 <- loadInterfaces host packPath ifaceKey st.curHashes warm1 st.loadedIfaces st.loadedIfaceKeys (Array.fromFoldable neededIfaceKeys)
                case eIfaces1 of
                  Left err -> pure (Left [ diagnosticFromErrorString Nothing Nothing err ])
                  Right { ifaces: loadedIfaces1, keys: loadedIfaceKeys1, warm: warm2 } -> do
                    -- 4. Build dirty compile jobs and run them in parallel across all cores
                    let
                      buildJob d =
                        case d.node.parsed of
                          Just p -> Right { node: d.node, parsed: p, localDeps: d.localDeps }
                          Nothing -> case d.node.rawSource of
                            Just src ->
                              map (\p -> { node: d.node, parsed: p, localDeps: d.localDeps })
                                (parseOneWith perf { path: d.node.path, source: src })
                            Nothing -> case Map.lookup d.key extraParsedMap of
                              Just p -> Right { node: d.node, parsed: p, localDeps: d.localDeps }
                              Nothing -> Left [ diagnosticFromErrorString (Just d.key) (Just d.node.path) ("internal error: missing parsed AST for " <> d.key) ]
                    case collectEither (map buildJob dirtyArr) of
                      Left err -> pure (Left err)
                      Right jobs -> do
                        let
                          checkOpts = { skipSourceUsage: opts.skipSourceUsage, skipCoreFnOpt: opts.skipCoreFnOpt, skipExprTypes: opts.skipExprTypes }
                          compiledRes =
                            host.parMap (compileOneInc host opts.emitCoreFnJson checkOpts loadedIfaces1 globalEnv1 st.curHashes) jobs
                        case collectLevelErrors compiledRes of
                          Left err -> pure (Left err)
                          Right compiledArr -> do
                            let
                              compiledByKey =
                                foldl (\m r -> Map.insert r.modKey r m) Map.empty compiledArr
                              cleanByKey =
                                foldl (\m c -> Map.insert c.key c m) Map.empty cleanArr

                              -- Merge in deterministic levelKeys order
                              stBase =
                                st
                                  { loadedIfaces = loadedIfaces1
                                  , loadedIfaceKeys = loadedIfaceKeys1
                                  , pendingCleanInsts = partitionedPending.stillPending
                                  , globalEnv = globalEnv1
                                  , globalLoaded = globalLoaded1
                                  , warm = warm2
                                  , manifestDirty = true
                                  }

                              merged =
                                foldl
                                  (\acc key ->
                                    let s = acc.st
                                    in
                                    case Map.lookup key compiledByKey of
                                      Just r ->
                                        let
                                          node = case Map.lookup key byKey of
                                            Just n -> n
                                            Nothing ->
                                              { modKey: key, path: "", mtimeNs: "", size: 0, sourceHash: "", deps: Set.empty, depList: [], depsCsv: "", cached: Nothing, parsed: Nothing, rawSource: Nothing }
                                          entry =
                                            { modKey: r.modKey
                                            , sourcePath: node.path
                                            , mtimeNs: node.mtimeNs
                                            , size: node.size
                                            , sourceHash: node.sourceHash
                                            , ifaceHash: r.ifaceHash
                                            , transInstHash: r.transInstHash
                                            , hasInsts: r.hasInsts
                                            , deps: r.coreDeps
                                            , depHashes: r.depHashes
                                            }
                                          cw1 = pushBuf s.cacheWrites { path: ifaceKey r.modKey, content: r.ifaceStr }
                                          cw2 =
                                            if r.hasInsts then
                                              pushBuf cw1 { path: instsKey r.modKey, content: r.instsStr }
                                            else
                                              cw1
                                          mem =
                                            { modKey: r.modKey
                                            , moduleName: r.moduleName
                                            , modulePath: r.modulePath
                                            , coreModule: r.coreModule
                                            , interface: r.interface
                                            , ifaceHash: r.ifaceHash
                                            , transInstHash: r.transInstHash
                                            , json: r.json
                                            , warnings: r.warnings
                                            }
                                          recomp1 = case r.json of
                                            Just j -> pushBuf s.recompiled { modName: r.modKey, json: j }
                                            Nothing -> s.recompiled
                                          -- Retain in-memory CFModule when library mode is requested (not emitCoreFnJson)
                                          -- so JSON-only CLI runs do not retain 2,711 ASTs in RAM simultaneously.
                                          memBuf1 =
                                            if opts.emitCoreFnJson then s.compiledMem
                                            else pushBuf s.compiledMem mem
                                          warns1 = foldl pushBuf s.warnings r.warnings
                                        in
                                          { st:
                                              { curHashes: Map.insert r.modKey { ifaceHash: r.ifaceHash, transInstHash: r.transInstHash } s.curHashes
                                              , loadedIfaces: Map.insert r.modKey r.interface s.loadedIfaces
                                              , loadedIfaceKeys: Set.insert r.modKey s.loadedIfaceKeys
                                              , pendingCleanInsts: s.pendingCleanInsts
                                              , globalEnv: extendGlobalEnv r.localClasses r.localInstances r.localNewtypes s.globalEnv
                                              , globalLoaded: s.globalLoaded || r.hasInsts
                                              , warm: case s.warm of
                                                  Nothing -> Nothing
                                                  Just w ->
                                                    let
                                                      ifaces' = Map.insert r.modKey { hash: r.ifaceHash, iface: r.interface } w.ifaces
                                                      insts' =
                                                        if r.hasInsts then
                                                          Map.insert r.modKey
                                                            { hash: r.ifaceHash <> ":" <> r.transInstHash
                                                            , insts: { localClasses: r.localClasses, localInstances: r.localInstances, localNewtypes: r.localNewtypes }
                                                            }
                                                            w.insts
                                                        else w.insts
                                                    in
                                                      Just (w { ifaces = ifaces', insts = insts' })
                                              , recompiled: recomp1
                                              , compiledMem: memBuf1
                                              , cachedKeys: s.cachedKeys
                                              , warnings: warns1
                                              , cacheWrites: cw2
                                              , newManifest: pushBuf s.newManifest entry
                                              , manifestDirty: true
                                              }
                                          , levelMems: pushBuf acc.levelMems mem
                                          }
                                      Nothing ->
                                        case Map.lookup key cleanByKey of
                                          Just c ->
                                            { st:
                                                { curHashes: Map.insert c.key { ifaceHash: c.entry.ifaceHash, transInstHash: c.entry.transInstHash } s.curHashes
                                                , loadedIfaces: s.loadedIfaces
                                                , loadedIfaceKeys: s.loadedIfaceKeys
                                                , pendingCleanInsts:
                                                    if c.entry.hasInsts then pushBuf s.pendingCleanInsts c.key
                                                    else s.pendingCleanInsts
                                                , globalEnv: s.globalEnv
                                                , globalLoaded: s.globalLoaded
                                                , warm: s.warm
                                                , recompiled: s.recompiled
                                                , compiledMem: s.compiledMem
                                                , cachedKeys: pushBuf s.cachedKeys c.key
                                                , warnings: s.warnings
                                                , cacheWrites: s.cacheWrites
                                                , newManifest: pushBuf s.newManifest c.entry
                                                , manifestDirty: s.manifestDirty
                                                }
                                            , levelMems: acc.levelMems
                                            }
                                          Nothing -> acc
                                  )
                                  { st: stBase, levelMems: emptyBuf }
                                  levelKeys
                              levelMemsArr = finishBuf merged.levelMems
                            if Array.null levelMemsArr then pure unit
                            else onLevel levelMemsArr
                            runLevels host opts onLevel packPath ifaceKey instsKey dagCtx byKey levels (idx + 1) merged.st

flushPendingInsts
  :: MuHost
  -> String
  -> (String -> String)
  -> Map String ModHashes
  -> Boolean
  -> Maybe WarmMuCache
  -> Array String
  -> GlobalEnv
  -> Effect (Either String { globalEnv :: GlobalEnv, warm :: Maybe WarmMuCache, loaded :: Boolean })
flushPendingInsts host packPath instsKey curHashes globalLoaded warm0 pending globalEnv =
  if Array.null pending then
    pure (Right { globalEnv, warm: warm0, loaded: globalLoaded })
  else
    let
      instHashOf k = case Map.lookup k curHashes of
        Just h -> h.ifaceHash <> ":" <> h.transInstHash
        Nothing -> ""
      exactGlobalHit = case warm0 of
        Just w | not globalLoaded && Map.size w.globalKeyHashes == Array.length pending && Map.size w.globalKeyHashes > 0 ->
          if Array.all (\k -> Map.lookup k w.globalKeyHashes == Just (instHashOf k)) pending then
            Just w.globalEnv
          else Nothing
        _ -> Nothing
    in
      case exactGlobalHit of
        Just ge ->
          pure (Right { globalEnv: ge, warm: warm0, loaded: true })
        Nothing -> do
          let
            part = case warm0 of
              Nothing -> { hits: [], misses: pending }
              Just w ->
                let
                  splitRes =
                    foldl
                      (\acc k -> case Map.lookup k w.insts of
                        Just entry | entry.hash == instHashOf k ->
                          acc { hits = pushBuf acc.hits entry.insts }
                        _ ->
                          acc { misses = pushBuf acc.misses k }
                      )
                      { hits: emptyBuf, misses: emptyBuf }
                      pending
                in
                  { hits: finishBuf splitRes.hits, misses: finishBuf splitRes.misses }
          eDecoded <-
            if Array.null part.misses then pure (Right [])
            else do
              items <- host.readPackEntries packPath (map instsKey part.misses)
              case collectReadErrors items of
                Left err -> pure (Left err)
                Right contents ->
                  pure (collectEither (host.parMap (\it -> decodeLocalInstsWith host.perf it.value) contents))
          case eDecoded of
            Left err -> pure (Left err)
            Right decodedArr ->
              let
                allInsts =
                  if Array.null part.hits then decodedArr
                  else if Array.null decodedArr then part.hits
                  else part.hits <> decodedArr
                ge1 =
                  extendGlobalEnv
                    (Array.concatMap (\ci -> ci.localClasses) allInsts)
                    (Array.concatMap (\ci -> ci.localInstances) allInsts)
                    (Array.concatMap (\ci -> ci.localNewtypes) allInsts)
                    globalEnv
                warm1 = case warm0 of
                  Nothing -> Nothing
                  Just w ->
                    let
                      insts' =
                        foldl
                          (\m (Tuple k ci) -> Map.insert k { hash: instHashOf k, insts: ci } m)
                          w.insts
                          (Array.zip part.misses decodedArr)
                      w' = w { insts = insts' }
                    in
                      if not globalLoaded then
                        let
                          gHashes = foldl (\m k -> Map.insert k (instHashOf k) m) Map.empty pending
                        in
                          Just (w' { globalKeyHashes = gHashes, globalEnv = ge1 })
                      else Just w'
              in
                pure (Right { globalEnv: ge1, warm: warm1, loaded: true })

loadInterfaces
  :: MuHost
  -> String
  -> (String -> String)
  -> Map String ModHashes
  -> Maybe WarmMuCache
  -> Map String ModuleInterface
  -> Set String
  -> Array String
  -> Effect (Either String { ifaces :: Map String ModuleInterface, keys :: Set String, warm :: Maybe WarmMuCache })
loadInterfaces host packPath ifaceKey curHashes warm0 ifaces0 keys0 keysToLoad =
  if Array.null keysToLoad then pure (Right { ifaces: ifaces0, keys: keys0, warm: warm0 })
  else do
    let
      perf = host.perf
      ifaceHashOf k = case Map.lookup k curHashes of
        Just h -> h.ifaceHash
        Nothing -> ""
      part = case warm0 of
        Nothing -> { hits: [], misses: keysToLoad }
        Just w ->
          let
            splitRes =
              foldl
                (\acc k -> case Map.lookup k w.ifaces of
                  Just entry | entry.hash == ifaceHashOf k ->
                    acc { hits = pushBuf acc.hits entry.iface }
                  _ ->
                    acc { misses = pushBuf acc.misses k }
                )
                { hits: emptyBuf, misses: emptyBuf }
                keysToLoad
          in
            { hits: finishBuf splitRes.hits, misses: finishBuf splitRes.misses }
    eDecoded <-
      if Array.null part.misses then pure (Right [])
      else do
        items <- host.readPackEntries packPath (map ifaceKey part.misses)
        case collectReadErrors items of
          Left err -> pure (Left err)
          Right contents ->
            pure (collectEither (host.parMap (\it -> decodeInterfaceWith perf it.value) contents))
    case eDecoded of
      Left err -> pure (Left err)
      Right decodedArr -> do
        let
          ifaceArr =
            if Array.null part.hits then decodedArr
            else if Array.null decodedArr then part.hits
            else part.hits <> decodedArr
          warm1 = case warm0 of
            Nothing -> Nothing
            Just w ->
              Just
                (w
                  { ifaces =
                      foldl
                        (\m iface ->
                          let k = perf.joinStrings "." iface.moduleName
                          in Map.insert k { hash: ifaceHashOf k, iface } m
                        )
                        w.ifaces
                        decodedArr
                  }
                )
          st1 =
            foldl
              (\acc iface ->
                let k = perf.joinStrings "." iface.moduleName
                in
                  { ifaces: Map.insert k iface acc.ifaces
                  , keys: Set.insert k acc.keys
                  }
              )
              { ifaces: ifaces0, keys: keys0 }
              ifaceArr
          -- 1-hop operator targets (for `applyImport` constructor lookup on re-exported operators)
          opTargetKeys =
            foldl
              (\s iface ->
                foldl
                  (\s' o ->
                    let tk = perf.joinStrings "." o.targetMod
                    in
                      if Map.member tk curHashes && not (Set.member tk st1.keys) then Set.insert tk s'
                      else s'
                  )
                  s
                  (Array.fromFoldable (Map.values iface.operators))
              )
              Set.empty
              ifaceArr
        if Set.isEmpty opTargetKeys then
          pure (Right { ifaces: st1.ifaces, keys: st1.keys, warm: warm1 })
        else
          loadInterfaces host packPath ifaceKey curHashes warm1 st1.ifaces st1.keys (Array.fromFoldable opTargetKeys)

compileOnePureWith :: MuPerfOps -> Boolean -> Map String ModuleInterface -> GlobalEnv -> ParsedInput -> Either (Array Diagnostic) LevelCompiled
compileOnePureWith perf emitJson = compileOnePureWithCheckOpts perf emitJson defaultCheckOptions

compileOnePureWithCheckOpts :: MuPerfOps -> Boolean -> CheckOptions -> Map String ModuleInterface -> GlobalEnv -> ParsedInput -> Either (Array Diagnostic) LevelCompiled
compileOnePureWithCheckOpts perf emitJson checkOpts ifaces globalEnv p = do
  res <- checkModuleWithCheckOpts checkOpts perf ifaces globalEnv p.path p.surf
  let json = if emitJson then Just (moduleToJsonWith perf res.coreModule) else Nothing
  Right
    { modKey: p.key
    , moduleName: res.coreModule.moduleName
    , modulePath: p.path
    , coreModule: res.coreModule
    , json
    , interface: res.interface
    , localClasses: res.localClasses
    , localInstances: res.localInstances
    , localNewtypes: res.localNewtypes
    , warnings: res.warnings
    , ifaceStr: ""
    , ifaceHash: ""
    , hasInsts: false
    , instsStr: ""
    , transInstHash: ""
    , coreDeps: []
    , depHashes: []
    }

compileOneInc
  :: MuHost
  -> Boolean
  -> CheckOptions
  -> Map String ModuleInterface
  -> GlobalEnv
  -> Map String ModHashes
  -> { node :: ModuleNode, parsed :: ParsedInput, localDeps :: Array String }
  -> Either (Array Diagnostic) LevelCompiled
compileOneInc host emitJson checkOpts ifaces globalEnv curHashes job = do
  let perf = host.perf
  res <- checkModuleWithCheckOpts checkOpts perf ifaces globalEnv job.node.path job.parsed.surf
  let
    json = if emitJson then Just (encodeModuleJsonWith host res.coreModule) else Nothing
    ifaceStr = encodeInterfaceWith perf res.interface
    ifaceHash = host.sha256Hex ifaceStr
    hasInsts = not (Array.null res.localClasses) || not (Array.null res.localInstances) || not (Array.null res.localNewtypes)
    instsStr = if hasInsts then encodeLocalInstsWith perf res.localClasses res.localInstances res.localNewtypes else ""
    cDeps = coreModuleDeps perf job.node.deps job.parsed.key res.coreModule
    localDeps = Array.filter (\d -> Map.member d curHashes) cDeps
    depHashes = computeDepHashes localDeps curHashes
    transInstHash = computeTransInstHash host instsStr localDeps curHashes
  Right
    { modKey: job.parsed.key
    , moduleName: res.coreModule.moduleName
    , modulePath: job.node.path
    , coreModule: res.coreModule
    , json
    , interface: res.interface
    , localClasses: res.localClasses
    , localInstances: res.localInstances
    , localNewtypes: res.localNewtypes
    , warnings: res.warnings
    , ifaceStr
    , ifaceHash
    , hasInsts
    , instsStr
    , transInstHash
    , coreDeps: cDeps
    , depHashes
    }

coreModuleDeps :: MuPerfOps -> Set String -> String -> CoreFn.Module -> Array String
coreModuleDeps perf surfDeps selfKey cm =
  Array.fromFoldable
    (foldl
      (\s (Tuple _ mn) ->
        let k = perf.joinStrings "." mn
        in if k == selfKey || k == "Prim" then s else Set.insert k s
      )
      surfDeps
      cm.imports
    )

computeDepHashes :: Array String -> Map String ModHashes -> Array (Tuple String String)
computeDepHashes localDeps curHashes =
  map
    (\d ->
      case Map.lookup d curHashes of
        Nothing -> Tuple d ""
        Just h -> Tuple d (h.ifaceHash <> ":" <> h.transInstHash)
    )
    localDeps

computeTransInstHash :: MuHost -> String -> Array String -> Map String ModHashes -> String
computeTransInstHash host instsStr localDeps curHashes =
  let
    depInstHashes =
      map
        (\d -> case Map.lookup d curHashes of
          Nothing -> ""
          Just h -> h.transInstHash
        )
        localDeps
  in
    host.sha256Hex (instsStr <> "\n" <> host.perf.joinStrings "|" depInstHashes)

depsHashesMatchFast :: Array String -> Map String ModuleNode -> Array (Tuple String String) -> Map String ModHashes -> Boolean
depsHashesMatchFast depList byKey saved curHashes =
  let
    localCount = foldl (\c d -> if Map.member d byKey then c + 1 else c) 0 depList
  in
    if localCount /= Array.length saved then false
    else
      Array.all
        (\(Tuple d expected) ->
          case Map.lookup d curHashes of
            Nothing -> false
            Just h -> (h.ifaceHash <> ":" <> h.transInstHash) == expected
        )
        saved

findMissingStat :: Array StatItem -> Maybe String
findMissingStat stats =
  case Array.find (\s -> not s.exists) stats of
    Nothing -> Nothing
    Just s -> Just s.path

manifestEntryToSummary :: MuHost -> ManifestEntry -> ModuleManifestEntry
manifestEntryToSummary host e =
  let
    depStr = host.perf.joinStrings "," (map (\(Tuple d h) -> d <> "=" <> h) e.depHashes)
    digest = host.sha256Hex (e.sourceHash <> "|" <> e.ifaceHash <> "|" <> e.transInstHash <> "|" <> depStr)
  in
    { name: e.modKey
    , path: e.sourcePath
    , digest
    , deps: e.deps
    }

-- | Reusable in-memory cache handle for lazy on-demand materialization across multiple
-- | calls within a single build (avoids re-reading `manifest.txt`, rebuilding `dagPlan`,
-- | or re-decoding ancestor `.insts`/`.iface` entries).
newtype CacheSession = CacheSession
  { packPath :: String
  , checkOpts :: CheckOptions
  , byKey :: Map String ManifestEntry
  , orderedEntries :: Array ManifestEntry
  , idxByKey :: Map String Int
  , depOffsets :: Array Int
  , depFlat :: Array Int
  , curHashes :: Map String ModHashes
  , decodedInsts :: Map String CachedInsts
  , loadedInstKeys :: Set String
  , globalEnv :: GlobalEnv
  , loadedIfaces :: Map String ModuleInterface
  , loadedIfaceKeys :: Set String
  }

newtype PreparedSource = PreparedSource ParsedInput

newtype PreparedMaterializeEnv = PreparedMaterializeEnv
  { ifaces :: Map String ModuleInterface
  , globalEnv :: GlobalEnv
  , curHashes :: Map String ModHashes
  , checkOpts :: CheckOptions
  }

openCacheSession :: MuHost -> String -> Effect (Either String CacheSession)
openCacheSession host = openCacheSessionWithCheckOpts host defaultCheckOptions

openCacheSessionWithOpts :: MuHost -> Boolean -> String -> Effect (Either String CacheSession)
openCacheSessionWithOpts host skipSourceUsage =
  openCacheSessionWithCheckOpts host (defaultCheckOptions { skipSourceUsage = skipSourceUsage })

openCacheSessionWithCheckOpts :: MuHost -> CheckOptions -> String -> Effect (Either String CacheSession)
openCacheSessionWithCheckOpts host checkOpts cacheDir = do
  let
    perf = host.perf
    manifestPath = cacheDir <> "/manifest.txt"
    packPath = cacheDir <> "/externs.pack"
  manRes <- host.readTextFile manifestPath
  if not manRes.ok then
    pure (Left ("mu: missing cache manifest: " <> manifestPath))
  else case decodeManifestWith perf manRes.value of
    Left err -> pure (Left ("mu: invalid cache manifest: " <> err))
    Right entries ->
      let
        byKey = foldl (\m e -> Map.insert e.modKey e m) Map.empty entries
        dagPlan = perf.buildDagPlan (map (\e -> e.modKey) entries) (map (\e -> perf.joinStrings "," e.deps) entries)
        orderedEntries = Array.mapMaybe (\i -> Array.index entries i) dagPlan.order
        orderedKeys = map (\e -> e.modKey) orderedEntries
        idxByKey =
          (foldl
            (\acc k -> { m: Map.insert k acc.i acc.m, i: acc.i + 1 })
            { m: Map.empty, i: 0 }
            orderedKeys
          ).m
        curHashes =
          foldl
            (\m e -> Map.insert e.modKey { ifaceHash: e.ifaceHash, transInstHash: e.transInstHash } m)
            Map.empty
            orderedEntries
      in
        pure
          (Right
            (CacheSession
              { packPath
              , checkOpts
              , byKey
              , orderedEntries
              , idxByKey
              , depOffsets: dagPlan.depOffsets
              , depFlat: dagPlan.depFlat
              , curHashes
              , decodedInsts: Map.empty
              , loadedInstKeys: Set.empty
              , globalEnv: emptyGlobalEnv
              , loadedIfaces: Map.empty
              , loadedIfaceKeys: Set.empty
              }
            )
          )

loadAndCacheInsts
  :: MuHost
  -> String
  -> (String -> String)
  -> Map String CachedInsts
  -> Array String
  -> Effect (Either String (Map String CachedInsts))
loadAndCacheInsts host packPath instsKey existing keys =
  let
    missing = Array.filter (\k -> not (Map.member k existing)) keys
  in
    if Array.null missing then pure (Right existing)
    else do
      items <- host.readPackEntries packPath (map instsKey missing)
      case collectReadErrors items of
        Left err -> pure (Left err)
        Right contents ->
          let
            decoded = host.parMap (\it -> decodeLocalInstsWith host.perf it.value) contents
          in
            case collectEither decoded of
              Left err -> pure (Left err)
              Right instsArr ->
                pure
                  (Right
                    (foldl
                      (\m (Tuple k ci) -> Map.insert k ci m)
                      existing
                      (Array.zipWith Tuple missing instsArr)
                    )
                  )

extendFromDecoded :: Map String CachedInsts -> Array String -> GlobalEnv -> GlobalEnv
extendFromDecoded decoded keys env0 =
  let
    instsArr = Array.mapMaybe (\k -> Map.lookup k decoded) keys
  in
    if Array.null instsArr then env0
    else
      extendGlobalEnv
        (Array.concatMap (\ci -> ci.localClasses) instsArr)
        (Array.concatMap (\ci -> ci.localInstances) instsArr)
        (Array.concatMap (\ci -> ci.localNewtypes) instsArr)
        env0

parseMaterializeSource :: MuHost -> String -> String -> Either (Array Diagnostic) PreparedSource
parseMaterializeSource host path source =
  map PreparedSource (parseOneWith host.perf { path, source })

prepareMaterializeFromSession
  :: MuHost
  -> CacheSession
  -> Array PreparedSource
  -> Effect (Either (Array Diagnostic) { session :: CacheSession, env :: PreparedMaterializeEnv })
prepareMaterializeFromSession host origSess@(CacheSession sess) preparedArr =
  if Array.null preparedArr then
    pure
      (Right
        { session: origSess
        , env: PreparedMaterializeEnv
            { ifaces: sess.loadedIfaces
            , globalEnv: sess.globalEnv
            , curHashes: sess.curHashes
            , checkOpts: sess.checkOpts
            }
        }
      )
  else do
    let
      perf = host.perf
      ifaceKey k = k <> ".iface"
      instsKey k = k <> ".insts"
      parsedList = map (\(PreparedSource p) -> p) preparedArr
      targetKeys = map (\p -> p.key) parsedList
      targetSet = Set.fromFoldable targetKeys
      orderedTargets = Array.filter (\e -> Set.member e.modKey targetSet) sess.orderedEntries
    if Array.length orderedTargets /= Array.length (Array.fromFoldable targetSet) then
      pure (Left [ diagnosticFromErrorString Nothing Nothing "mu: requested cached module not found in manifest" ])
    else do
      let
        extraParsedDeps = Array.concatMap (\p -> p.depList) parsedList
        seedIdxs =
          Array.mapMaybe (\e -> Map.lookup e.modKey sess.idxByKey) orderedTargets
            <> Array.mapMaybe (\d -> Map.lookup d sess.idxByKey) extraParsedDeps
            <> Array.mapMaybe (\k -> Map.lookup k sess.idxByKey) stdlibPreSeedKeys
        ancMask = perf.computeAncestors sess.depOffsets sess.depFlat seedIdxs
        allAncInstKeys =
          Array.mapMaybe
            (\e ->
              if not e.hasInsts || Set.member e.modKey targetSet then Nothing
              else case Map.lookup e.modKey sess.idxByKey of
                Just ki | Array.index ancMask ki == Just true -> Just e.modKey
                _ -> Nothing
            )
            sess.orderedEntries
        neededIfaceSet0 =
          foldl
            (\s e ->
              foldl
                (\s' d ->
                  if Map.member d sess.byKey && not (Set.member d targetSet) && not (Set.member d sess.loadedIfaceKeys) then Set.insert d s'
                  else s'
                )
                s
                e.deps
            )
            Set.empty
            orderedTargets
        neededIfaceSet1 =
          foldl
            (\s d ->
              if Map.member d sess.byKey && not (Set.member d targetSet) && not (Set.member d sess.loadedIfaceKeys) then Set.insert d s
              else s
            )
            neededIfaceSet0
            extraParsedDeps
        neededIfaceSet =
          foldl
            (\s pk ->
              if Map.member pk sess.byKey && not (Set.member pk targetSet) && not (Set.member pk sess.loadedIfaceKeys) then Set.insert pk s
              else s
            )
            neededIfaceSet1
            stdlibPreSeedKeys
      eDecoded <- loadAndCacheInsts host sess.packPath instsKey sess.decodedInsts allAncInstKeys
      case eDecoded of
        Left err -> pure (Left [ diagnosticFromErrorString Nothing Nothing err ])
        Right decodedInsts1 -> do
          eIfaces <- loadInterfaces host sess.packPath ifaceKey sess.curHashes Nothing sess.loadedIfaces sess.loadedIfaceKeys (Array.fromFoldable neededIfaceSet)
          case eIfaces of
            Left err -> pure (Left [ diagnosticFromErrorString Nothing Nothing err ])
            Right { ifaces: loadedIfaces0, keys: loadedIfaceKeys0 } ->
              let
                canReuseGlobal = not (Array.any (\k -> Set.member k sess.loadedInstKeys) targetKeys)
                newAncInstKeys = Array.filter (\k -> not (Set.member k sess.loadedInstKeys)) allAncInstKeys
                globalEnv0 =
                  if canReuseGlobal then extendFromDecoded decodedInsts1 newAncInstKeys sess.globalEnv
                  else extendFromDecoded decodedInsts1 allAncInstKeys emptyGlobalEnv
                nextSess =
                  CacheSession
                    (if canReuseGlobal then
                      sess
                        { decodedInsts = decodedInsts1
                        , loadedInstKeys = foldl (\s k -> Set.insert k s) sess.loadedInstKeys newAncInstKeys
                        , globalEnv = globalEnv0
                        , loadedIfaces = loadedIfaces0
                        , loadedIfaceKeys = loadedIfaceKeys0
                        }
                    else
                      sess
                        { decodedInsts = decodedInsts1
                        , loadedIfaces = loadedIfaces0
                        , loadedIfaceKeys = loadedIfaceKeys0
                        }
                    )
              in
                pure
                  (Right
                    { session: nextSess
                    , env: PreparedMaterializeEnv
                        { ifaces: loadedIfaces0
                        , globalEnv: globalEnv0
                        , curHashes: sess.curHashes
                        , checkOpts: sess.checkOpts
                        }
                    }
                  )

compilePreparedSource
  :: MuHost
  -> PreparedMaterializeEnv
  -> PreparedSource
  -> Either (Array Diagnostic) CompiledModuleMem
compilePreparedSource host (PreparedMaterializeEnv env) (PreparedSource parsed) =
  map
    (\r ->
      let
        hashes = case Map.lookup r.modKey env.curHashes of
          Just h -> h
          Nothing -> { ifaceHash: "", transInstHash: "" }
      in
        { modKey: r.modKey
        , moduleName: r.moduleName
        , modulePath: r.modulePath
        , coreModule: r.coreModule
        , interface: r.interface
        , ifaceHash: hashes.ifaceHash
        , transInstHash: hashes.transInstHash
        , json: Nothing
        , warnings: r.warnings
        }
    )
    (compileOnePureWithCheckOpts host.perf false env.checkOpts env.ifaces env.globalEnv parsed)

materializeFromSession
  :: MuHost
  -> CacheSession
  -> Array String
  -> Map String String
  -> Effect (Either (Array Diagnostic) { session :: CacheSession, modules :: Array CompiledModuleMem })
materializeFromSession host origSess@(CacheSession sess) targetKeys sourceOverrides =
  if Array.null targetKeys then pure (Right { session: origSess, modules: [] })
  else do
    let
      perf = host.perf
      targetSet = Set.fromFoldable targetKeys
      orderedTargets = Array.filter (\e -> Set.member e.modKey targetSet) sess.orderedEntries
    if Array.length orderedTargets /= Array.length (Array.fromFoldable targetSet) then
      pure (Left [ diagnosticFromErrorString Nothing Nothing "mu: requested cached module not found in manifest" ])
    else do
      let
        needDisk = Array.filter (\e -> not (Map.member e.modKey sourceOverrides)) orderedTargets
      rItems <-
        if Array.null needDisk then pure []
        else host.readTextFilesPar (map (\e -> e.sourcePath) needDisk)
      case collectReadErrors rItems of
        Left err -> pure (Left [ diagnosticFromErrorString Nothing Nothing err ])
        Right diskContents -> do
          let
            diskByPath = foldl (\m it -> Map.insert it.path it.value m) Map.empty diskContents
            inputs =
              map
                (\e ->
                  let
                    src = case Map.lookup e.modKey sourceOverrides of
                      Just s -> s
                      Nothing -> case Map.lookup e.sourcePath diskByPath of
                        Just s -> s
                        Nothing -> ""
                  in
                    { path: e.sourcePath, source: src }
                )
                orderedTargets
            parsedArr = host.parMap (parseOneWith perf) inputs
          case collectEither parsedArr of
            Left err -> pure (Left err)
            Right parsedList -> do
              ePrep <- prepareMaterializeFromSession host origSess (map PreparedSource parsedList)
              case ePrep of
                Left err -> pure (Left err)
                Right { session: nextSess, env: PreparedMaterializeEnv env } ->
                  let
                    parsedByKey = foldl (\m p -> Map.insert p.key p m) Map.empty parsedList
                    targetDepMap = foldl (\m e -> Map.insert e.modKey (Set.fromFoldable e.deps) m) Map.empty orderedTargets
                    targetLevels = groupIntoLevels (map (\e -> e.modKey) orderedTargets) targetDepMap
                    runTargetLevels lvlIdx ifaces gEnv outBuf =
                      case Array.index targetLevels lvlIdx of
                        Nothing -> Right { session: nextSess, modules: finishBuf outBuf }
                        Just ks ->
                          let
                            jobs = Array.mapMaybe (\k -> Map.lookup k parsedByKey) ks
                            compiledRes = host.parMap (compileOnePureWithCheckOpts perf false env.checkOpts ifaces gEnv) jobs
                          in
                            case collectLevelErrors compiledRes of
                              Left err -> Left err
                              Right compiledArr ->
                                let
                                  nextIfaces = foldl (\m r -> Map.insert r.modKey r.interface m) ifaces compiledArr
                                  nextGEnv =
                                    extendGlobalEnv
                                      (Array.concatMap (\r -> r.localClasses) compiledArr)
                                      (Array.concatMap (\r -> r.localInstances) compiledArr)
                                      (Array.concatMap (\r -> r.localNewtypes) compiledArr)
                                      gEnv
                                  nextOut =
                                    foldl
                                      (\buf r ->
                                        let
                                          hashes = case Map.lookup r.modKey env.curHashes of
                                            Just h -> h
                                            Nothing -> { ifaceHash: "", transInstHash: "" }
                                        in
                                          pushBuf buf
                                            { modKey: r.modKey
                                            , moduleName: r.moduleName
                                            , modulePath: r.modulePath
                                            , coreModule: r.coreModule
                                            , interface: r.interface
                                            , ifaceHash: hashes.ifaceHash
                                            , transInstHash: hashes.transInstHash
                                            , json: Nothing
                                            , warnings: r.warnings
                                            }
                                      )
                                      outBuf
                                      compiledArr
                                in
                                  runTargetLevels (lvlIdx + 1) nextIfaces nextGEnv nextOut
                  in
                    pure (runTargetLevels 0 env.ifaces env.globalEnv emptyBuf)

-- | Materialize a requested subset of cached modules directly from their `.purs`
-- | sources + `.mu-cache/externs.pack` without storing or decoding a separate AST pack.
compileModulesFromCache
  :: MuHost
  -> String
  -> Array String
  -> Effect (Either (Array Diagnostic) (Array CompiledModuleMem))
compileModulesFromCache host = compileModulesFromCacheWithOpts host false

compileModulesFromCacheWithOpts
  :: MuHost
  -> Boolean
  -> String
  -> Array String
  -> Effect (Either (Array Diagnostic) (Array CompiledModuleMem))
compileModulesFromCacheWithOpts host skipSourceUsage =
  compileModulesFromCacheWithCheckOpts host (defaultCheckOptions { skipSourceUsage = skipSourceUsage })

compileModulesFromCacheWithCheckOpts
  :: MuHost
  -> CheckOptions
  -> String
  -> Array String
  -> Effect (Either (Array Diagnostic) (Array CompiledModuleMem))
compileModulesFromCacheWithCheckOpts host checkOpts cacheDir targetKeys = do
  eSess <- openCacheSessionWithCheckOpts host checkOpts cacheDir
  case eSess of
    Left err -> pure (Left [ diagnosticFromErrorString Nothing Nothing err ])
    Right sess -> do
      res <- materializeFromSession host sess targetKeys Map.empty
      pure (map (\r -> r.modules) res)

-- | Typecheck an alternate source text (e.g. pre-edit `.purs` for deferred proof verification)
-- | of a single module against its unchanged dependencies in `.mu-cache/externs.pack`.
compileSourceFromCache
  :: MuHost
  -> String
  -> String
  -> String
  -> Effect (Either (Array Diagnostic) CompiledModuleMem)
compileSourceFromCache host = compileSourceFromCacheWithOpts host false

compileSourceFromCacheWithOpts
  :: MuHost
  -> Boolean
  -> String
  -> String
  -> String
  -> Effect (Either (Array Diagnostic) CompiledModuleMem)
compileSourceFromCacheWithOpts host skipSourceUsage =
  compileSourceFromCacheWithCheckOpts host (defaultCheckOptions { skipSourceUsage = skipSourceUsage })

compileSourceFromCacheWithCheckOpts
  :: MuHost
  -> CheckOptions
  -> String
  -> String
  -> String
  -> Effect (Either (Array Diagnostic) CompiledModuleMem)
compileSourceFromCacheWithCheckOpts host checkOpts cacheDir modKey sourceText = do
  eSess <- openCacheSessionWithCheckOpts host checkOpts cacheDir
  case eSess of
    Left err -> pure (Left [ diagnosticFromErrorString Nothing Nothing err ])
    Right sess -> do
      res <- materializeFromSession host sess [ modKey ] (Map.insert modKey sourceText Map.empty)
      pure case res of
        Left err -> Left err
        Right r -> case Array.head r.modules of
          Just m -> Right m
          Nothing -> Left [ diagnosticFromErrorString (Just modKey) Nothing ("mu: failed to materialize module " <> modKey) ]

dedupStrings :: Array String -> Array String
dedupStrings xs =
  finishBuf
    (foldl
      (\acc s ->
        if Set.member s acc.seen then acc
        else { seen: Set.insert s acc.seen, out: pushBuf acc.out s }
      )
      { seen: Set.empty, out: emptyBuf }
      xs
    ).out

collectReadErrors :: Array ReadFileItem -> Either String (Array ReadFileItem)
collectReadErrors items =
  case Array.find (\it -> not it.ok) items of
    Just bad -> Left ("mu: failed to read " <> bad.path <> ": " <> bad.error)
    Nothing -> Right items

wrapStrErr :: forall a. Either String a -> Either (Array Diagnostic) a
wrapStrErr = case _ of
  Left err -> Left [ diagnosticFromErrorString Nothing Nothing err ]
  Right x -> Right x

type ScannedHeader = { name :: String, path :: String, depsCsv :: String }

isPrimModuleKey :: String -> Boolean
isPrimModuleKey m = m == "Prim" || SCU.take 5 m == "Prim."

splitOnChar :: Char -> String -> Array String
splitOnChar sep s =
  let
    n = SCU.length s
    go start i acc
      | i >= n = finishBuf (pushBuf acc (SCU.slice start n s))
      | otherwise = case SCU.charAt i s of
          Just c | c == sep -> go (i + 1) (i + 1) (pushBuf acc (SCU.slice start i s))
          _ -> go start (i + 1) acc
  in
    if n == 0 then [] else go 0 0 emptyBuf

-- | Extract the standard PureScript module key from a path (e.g. `.../src/Data/Array/ST.purs` -> `Just "Data.Array.ST"`).
pathToModuleCandidate :: String -> Maybe String
pathToModuleCandidate p =
  let
    len = SCU.length p
  in
    if len <= 5 || SCU.drop (len - 5) p /= ".purs" then
      Nothing
    else
      let
        stem = SCU.take (len - 5) p
        segs = splitOnChar '/' stem
        n = Array.length segs
        isModSeg s = case SCU.charAt 0 s of
          Just c -> c >= 'A' && c <= 'Z'
          Nothing -> false
        findStart i =
          if i < 0 then 0
          else case Array.index segs i of
            Just s | isModSeg s -> findStart (i - 1)
            _ -> i + 1
        startIdx = findStart (n - 1)
      in
        if startIdx >= n then Nothing
        else Just (Pure.joinStrings "." (Array.slice startIdx n segs))

buildPathSuffixIndex :: Array String -> Map String (Array String)
buildPathSuffixIndex =
  foldl
    (\m p -> case pathToModuleCandidate p of
      Nothing -> m
      Just mk -> case Map.lookup mk m of
        Nothing -> Map.insert mk [ p ] m
        Just existing -> Map.insert mk (Array.snoc existing p) m
    )
    Map.empty

type ScannedNodeInfo =
  { hdr :: ScannedHeader
  , node :: ModuleNode
  }

scanToColdNode :: MuPerfOps -> ReadFileItem -> Either (Array Diagnostic) ScannedNodeInfo
scanToColdNode perf it =
  case scanModuleHeader perf it.value of
    Just hdr ->
      let
        depList =
          if hdr.depsCsv == "" then []
          else Array.filter (_ /= "") (splitOnChar ',' hdr.depsCsv)
        node =
          { modKey: hdr.key
          , path: it.path
          , mtimeNs: ""
          , size: SCU.length it.value
          , sourceHash: ""
          , deps: Set.fromFoldable depList
          , depList
          , depsCsv: hdr.depsCsv
          , cached: Nothing
          , parsed: Nothing
          , rawSource: Just it.value
          }
      in
        Right { hdr: { name: hdr.key, path: it.path, depsCsv: hdr.depsCsv }, node }
    Nothing ->
      case parseOneWith perf { path: it.path, source: it.value } of
        Left err -> Left err
        Right p ->
          let
            node =
              { modKey: p.key
              , path: it.path
              , mtimeNs: ""
              , size: SCU.length it.value
              , sourceHash: ""
              , deps: p.deps
              , depList: p.depList
              , depsCsv: p.depsCsv
              , cached: Nothing
              , parsed: Just p
              , rawSource: Nothing
              }
          in
            Right { hdr: { name: p.key, path: it.path, depsCsv: p.depsCsv }, node }

buildColdNodes :: MuHost -> MuPerfOps -> Array ReadFileItem -> Either (Array Diagnostic) (Array ModuleNode)
buildColdNodes host perf readContents =
  let
    scanned =
      if Array.length readContents >= 16 then host.parMap (scanToColdNode perf) readContents
      else map (scanToColdNode perf) readContents
  in
    map (map (\r -> r.node)) (collectEither scanned)

pruneReadContentsNodes
  :: MuHost
  -> MuPerfOps
  -> PruneFilter
  -> Array ReadFileItem
  -> Effect (Either (Array Diagnostic) (Array ModuleNode))
pruneReadContentsNodes host perf pf readContents = do
  let
    scanned =
      if Array.length readContents >= 16 then host.parMap (scanToColdNode perf) readContents
      else map (scanToColdNode perf) readContents
  case collectEither scanned of
    Left err -> pure (Left err)
    Right infos -> do
      keepSet <- pf.select (map (\i -> i.hdr) infos)
      if Set.isEmpty keepSet then pure (Right (map (\i -> i.node) infos))
      else
        pure (Right (Array.mapMaybe (\i -> if Set.member i.hdr.name keepSet then Just i.node else Nothing) infos))

-- | Wave-by-wave selective file reader for cold `--main`-pruned builds.
-- | Reads only files reachable from `pf.scopeKey` using the path-suffix index, verifying
-- | every file's actual `module` header. Any missing/non-standard file cleanly falls back
-- | to reading only the remaining unread files (never reading any file twice).
-- | Produces lightweight `ModuleNode`s carrying `rawSource` so lex+parse pipelines inside `runColdDag`.
readColdPrunedNodes
  :: MuHost
  -> MuPerfOps
  -> PruneFilter
  -> Array String
  -> Effect (Either (Array Diagnostic) (Array ModuleNode))
readColdPrunedNodes host perf pf paths =
  let
    suffixIdx = buildPathSuffixIndex paths

    fallback infosByPath = do
      let unread = Array.filter (\p -> not (Map.member p infosByPath)) paths
      extraItems <-
        if Array.null unread then pure []
        else host.readTextFilesPar unread
      case collectReadErrors extraItems of
        Left err -> pure (Left [ diagnosticFromErrorString Nothing Nothing err ])
        Right extraOk -> do
          let
            extraScanned =
              if Array.length extraOk >= 16 then host.parMap (scanToColdNode perf) extraOk
              else map (scanToColdNode perf) extraOk
          case collectEither extraScanned of
            Left err -> pure (Left err)
            Right extraInfos -> do
              let allInfos = Array.fromFoldable (Map.values infosByPath) <> extraInfos
              keepSet <- pf.select (map (\i -> i.hdr) allInfos)
              if Set.isEmpty keepSet then pure (Right (map (\i -> i.node) allInfos))
              else
                pure (Right (Array.mapMaybe (\i -> if Set.member i.hdr.name keepSet then Just i.node else Nothing) allInfos))

    collectCandidates infosByPath wantedMods =
      foldl
        (\acc m ->
          case acc of
            Nothing -> Nothing
            Just st -> case Map.lookup m suffixIdx of
              Nothing -> Nothing
              Just cands ->
                Just
                  (foldl
                    (\a p ->
                      if Map.member p infosByPath || Set.member p a.seen then a
                      else { paths: pushBuf a.paths p, seen: Set.insert p a.seen }
                    )
                    st
                    cands
                  )
        )
        (Just { paths: emptyBuf, seen: Set.empty })
        wantedMods

    expand infosByPath infosByMod wantedSet =
      let
        missing =
          Array.filter
            (\m -> not (isPrimModuleKey m) && not (Map.member m infosByMod))
            (Array.fromFoldable wantedSet)
      in
        if Array.null missing then do
          let infoArr = Array.fromFoldable (Map.values infosByPath)
          keepSet <- pf.select (map (\i -> i.hdr) infoArr)
          if Set.isEmpty keepSet then
            fallback infosByPath
          else
            let
              foreignMissing =
                Array.filter
                  (\m -> not (isPrimModuleKey m) && not (Map.member m infosByMod))
                  (Array.fromFoldable keepSet)
            in
              if Array.null foreignMissing then
                pure (Right (Array.mapMaybe (\i -> if Set.member i.hdr.name keepSet then Just i.node else Nothing) infoArr))
              else
                expand infosByPath infosByMod (Set.fromFoldable foreignMissing)
        else
          case collectCandidates infosByPath missing of
            Nothing -> fallback infosByPath
            Just candRes ->
              let wavePaths = finishBuf candRes.paths
              in
                if Array.null wavePaths then
                  fallback infosByPath
                else do
                  waveItems <- host.readTextFilesPar wavePaths
                  case collectReadErrors waveItems of
                    Left err -> pure (Left [ diagnosticFromErrorString Nothing Nothing err ])
                    Right waveOk ->
                      let
                        scannedRes =
                          if Array.length waveOk >= 16 then host.parMap (scanToColdNode perf) waveOk
                          else map (scanToColdNode perf) waveOk
                      in
                        case collectEither scannedRes of
                          Left _ -> fallback infosByPath
                          Right waveInfos ->
                            let
                              infosByPath' =
                                foldl (\m i -> Map.insert i.hdr.path i m) infosByPath waveInfos
                              infosByMod' =
                                foldl (\m i -> Map.insert i.hdr.name i m) infosByMod waveInfos
                              allResolved =
                                Array.all (\m -> Map.member m infosByMod') missing
                            in
                              if not allResolved then
                                fallback infosByPath'
                              else
                                let
                                  nextWanted =
                                    foldl
                                      (\s i ->
                                        if i.hdr.depsCsv == "" then s
                                        else
                                          foldl
                                            (\s1 d ->
                                              if d == "" || isPrimModuleKey d || Map.member d infosByMod' || Set.member d s1 then s1
                                              else Set.insert d s1
                                            )
                                            s
                                            (splitOnChar ',' i.hdr.depsCsv)
                                      )
                                      Set.empty
                                      waveInfos
                                in
                                  expand infosByPath' infosByMod' nextWanted
  in
    expand Map.empty Map.empty (Set.singleton pf.scopeKey)

-- | Lightweight header-only PureScript module & import scanner used before
-- | `--main` reachability pruning so unreachable modules skip full lex/parse/hash.
-- | Returns `Nothing` on any unusual syntax to trigger full-parser fallback.
scanModuleHeader :: MuPerfOps -> String -> Maybe { key :: String, depsCsv :: String }
scanModuleHeader perf src =
  let
    fullLen = SCU.length src
  in
    if fullLen <= 1024 then
      scanModuleHeaderChars perf (SCU.toCharArray src) false
    else
      case scanModuleHeaderChars perf (SCU.toCharArray (SCU.take 1024 src)) true of
        Just ok -> Just ok
        Nothing ->
          if fullLen <= 8192 then
            scanModuleHeaderChars perf (SCU.toCharArray src) false
          else
            case scanModuleHeaderChars perf (SCU.toCharArray (SCU.take 8192 src)) true of
              Just ok -> Just ok
              Nothing -> scanModuleHeaderChars perf (SCU.toCharArray src) false

kwModule :: Array Char
kwModule = [ 'm', 'o', 'd', 'u', 'l', 'e' ]

kwWhere :: Array Char
kwWhere = [ 'w', 'h', 'e', 'r', 'e' ]

kwImport :: Array Char
kwImport = [ 'i', 'm', 'p', 'o', 'r', 't' ]

kwHiding :: Array Char
kwHiding = [ 'h', 'i', 'd', 'i', 'n', 'g' ]

kwAs :: Array Char
kwAs = [ 'a', 's' ]

scanModuleHeaderChars :: MuPerfOps -> Array Char -> Boolean -> Maybe { key :: String, depsCsv :: String }
scanModuleHeaderChars perf cs truncated =
  let
    len = Array.length cs
    ch i = Array.index cs i
    isSpace c = c == ' ' || c == '\t' || c == '\r' || c == '\n'
    isUpper c = c >= 'A' && c <= 'Z'
    isLower c = c >= 'a' && c <= 'z'
    isDigit c = c >= '0' && c <= '9'
    isIdentChar c = isUpper c || isLower c || isDigit c || c == '_' || c == '\''

    skipLine i =
      if i >= len then len
      else case ch i of
        Just '\n' -> i + 1
        _ -> skipLine (i + 1)

    skipBlock i depth =
      if i >= len then -1
      else case ch i of
        Just '{' -> case ch (i + 1) of
          Just '-' -> skipBlock (i + 2) (depth + 1)
          _ -> skipBlock (i + 1) depth
        Just '-' -> case ch (i + 1) of
          Just '}' ->
            if depth <= 1 then i + 2
            else skipBlock (i + 2) (depth - 1)
          _ -> skipBlock (i + 1) depth
        _ -> skipBlock (i + 1) depth

    skipWS i =
      if i < 0 || i >= len then i
      else case ch i of
        Just c | isSpace c -> skipWS (i + 1)
        Just '-' -> case ch (i + 1) of
          Just '-' ->
            skipWS (skipLine (i + 2))
          _ -> i
        Just '{' -> case ch (i + 1) of
          Just '-' ->
            let j = skipBlock (i + 2) 1
            in if j < 0 then -1 else skipWS j
          _ -> i
        _ -> i

    skipParens i depth =
      if i < 0 || i >= len then -1
      else case ch i of
        Just '(' -> skipParens (i + 1) (depth + 1)
        Just ')' ->
          if depth <= 1 then i + 1
          else skipParens (i + 1) (depth - 1)
        Just '-' -> case ch (i + 1) of
          Just '-' -> skipParens (skipLine (i + 2)) depth
          _ -> skipParens (i + 1) depth
        Just '{' -> case ch (i + 1) of
          Just '-' ->
            let j = skipBlock (i + 2) 1
            in if j < 0 then -1 else skipParens j depth
          _ -> skipParens (i + 1) depth
        _ -> skipParens (i + 1) depth

    readWordEnd i =
      if i >= len then i
      else case ch i of
        Just c | isIdentChar c -> readWordEnd (i + 1)
        _ -> i

    matchKw i kw =
      let
        klen = Array.length kw
        end = i + klen
        check k =
          if k >= klen then
            case ch end of
              Just c | isIdentChar c -> -1
              _ -> end
          else if Array.index cs (i + k) == Array.index kw k then
            check (k + 1)
          else
            -1
      in
        if end <= len then check 0 else -1

    readModName i =
      case ch i of
        Just c | isUpper c ->
          let
            goSeg j =
              let segEnd = readWordEnd (j + 1)
              in case ch segEnd of
                Just '.' -> case ch (segEnd + 1) of
                  Just c2 | isUpper c2 -> goSeg (segEnd + 1)
                  _ -> segEnd
                _ -> segEnd
            end = goSeg i
          in
            Just { name: SCU.fromCharArray (Array.slice i end cs), next: end }
        _ -> Nothing

    skipImportTail i =
      let j = skipWS i
      in
        if j < 0 then -1
        else if j >= len then (if truncated then -1 else j)
        else
          let afterHiding = matchKw j kwHiding
          in
            if afterHiding >= 0 then skipImportTail afterHiding
            else case ch j of
              Just '(' ->
                let afterP = skipParens (j + 1) 1
                in if afterP < 0 then -1 else skipImportTail afterP
              _ ->
                let afterAs = matchKw j kwAs
                in
                  if afterAs >= 0 then
                    let k = skipWS afterAs
                    in case readModName k of
                      Just mn -> skipImportTail mn.next
                      Nothing -> -1
                  else j

    readImports i deps =
      let j = skipWS i
      in
        if j < 0 then Nothing
        else if j >= len then (if truncated then Nothing else Just deps)
        else
          let afterImp = matchKw j kwImport
          in
            if afterImp < 0 then
              if truncated && j + 16 >= len then Nothing else Just deps
            else
              let k = skipWS afterImp
              in case readModName k of
                Nothing -> Nothing
                Just dep ->
                  let
                    deps' = if Set.member dep.name deps then deps else Set.insert dep.name deps
                    nextPos = skipImportTail dep.next
                  in
                    if nextPos < 0 then Nothing
                    else readImports nextPos deps'

    p0 = skipWS 0
  in
    if p0 < 0 then Nothing
    else
      let afterMod = matchKw p0 kwModule
      in
        if afterMod < 0 then Nothing
        else
          let p1 = skipWS afterMod
          in case readModName p1 of
            Nothing -> Nothing
            Just modInfo ->
              let
                p2 = skipWS modInfo.next
                p3 =
                  if p2 < 0 then -1
                  else case ch p2 of
                    Just '(' ->
                      let ap = skipParens (p2 + 1) 1
                      in if ap < 0 then -1 else skipWS ap
                    _ -> p2
              in
                if p3 < 0 then Nothing
                else
                  let afterWhere = matchKw p3 kwWhere
                  in
                    if afterWhere < 0 then Nothing
                    else case readImports afterWhere Set.empty of
                      Nothing -> Nothing
                      Just deps ->
                        let depList = Array.fromFoldable deps
                        in Just { key: modInfo.name, depsCsv: perf.joinStrings "," depList }

parseOneWith :: MuPerfOps -> SourceInput -> Either (Array Diagnostic) ParsedInput
parseOneWith perf inp =
  case parseOneRawWith perf inp of
    Left err -> Left [ diagnosticFromErrorString Nothing (Just inp.path) err ]
    Right ok -> Right ok

parseOneRawWith :: MuPerfOps -> SourceInput -> Either String ParsedInput
parseOneRawWith perf inp = do
  tokens <- tokenizeWith perf inp.path inp.source
  surf0 <- parseModule tokens
  let
    surf = surf0 { comments = extractLeadingComments inp.source }
    deps = Set.fromFoldable (map (\imp -> perf.joinStrings "." imp.moduleName) surf.imports)
    depList = Array.fromFoldable deps
    depsCsv = perf.joinStrings "," depList
  Right { path: inp.path, key: perf.joinStrings "." surf.name, surf, deps, depList, depsCsv }

groupIntoLevelsFast :: Array String -> Array Int -> Array Int -> Array (Array String)
groupIntoLevelsFast orderedKeys depOffsets depFlat =
  let
    n = Array.length orderedKeys
    go i levelOf buckets maxLvl =
      if i >= n then
        if maxLvl < 0 then []
        else collect 0 maxLvl buckets emptyBuf
      else
        let
          start = case Array.index depOffsets i of
            Just s -> s
            Nothing -> 0
          end = case Array.index depOffsets (i + 1) of
            Just e -> e
            Nothing -> start
          lvl = maxDepLvl start end levelOf 0
          key = case Array.index orderedKeys i of
            Just k -> k
            Nothing -> ""
          b = case Map.lookup lvl buckets of
            Nothing -> pushBuf emptyBuf key
            Just ab -> pushBuf ab key
          mx = if lvl > maxLvl then lvl else maxLvl
        in
          go (i + 1) (Map.insert i lvl levelOf) (Map.insert lvl b buckets) mx

    maxDepLvl k end levelOf mx =
      if k >= end then mx
      else
        let
          d = case Array.index depFlat k of
            Just x -> x
            Nothing -> -1
          dl = case Map.lookup d levelOf of
            Just l -> l + 1
            Nothing -> 0
        in
          maxDepLvl (k + 1) end levelOf (if dl > mx then dl else mx)

    collect l maxLvl buckets out =
      if l > maxLvl then finishBuf out
      else case Map.lookup l buckets of
        Nothing -> collect (l + 1) maxLvl buckets out
        Just ab -> collect (l + 1) maxLvl buckets (pushBuf out (finishBuf ab))
  in
    go 0 Map.empty Map.empty (-1)

-- | Partition topologically ordered keys into independent DAG levels.
groupIntoLevels :: Array String -> Map String (Set String) -> Array (Array String)
groupIntoLevels orderedKeys depMap =
  let
    assigned =
      foldl
        (\acc key ->
          let
            lvl = case Map.lookup key depMap of
              Nothing -> 0
              Just deps ->
                foldl
                  (\mx dep ->
                    case Map.lookup dep acc.levelOf of
                      Nothing -> mx
                      Just dl -> if dl + 1 > mx then dl + 1 else mx
                  )
                  0
                  (Array.fromFoldable deps)
            bucket = case Map.lookup lvl acc.buckets of
              Nothing -> pushBuf emptyBuf key
              Just ks -> pushBuf ks key
            maxLvl = if lvl > acc.maxLvl then lvl else acc.maxLvl
          in
            { levelOf: Map.insert key lvl acc.levelOf
            , buckets: Map.insert lvl bucket acc.buckets
            , maxLvl
            }
        )
        { levelOf: Map.empty, buckets: Map.empty, maxLvl: -1 }
        orderedKeys

    collectLevels i out =
      if i > assigned.maxLvl then finishBuf out
      else case Map.lookup i assigned.buckets of
        Nothing -> collectLevels (i + 1) out
        Just ks -> collectLevels (i + 1) (pushBuf out (finishBuf ks))
  in
    if assigned.maxLvl < 0 then []
    else collectLevels 0 emptyBuf

lookupParsedLevel :: Map String ParsedInput -> Array String -> Either String (Array ParsedInput)
lookupParsedLevel byKey keys =
  case foldl
    (\acc key -> case acc of
      Left err -> Left err
      Right xs -> case Map.lookup key byKey of
        Nothing -> Left ("internal error: missing parsed module " <> key)
        Just p -> Right (pushBuf xs p)
    )
    (Right emptyBuf)
    keys of
    Left err -> Left err
    Right buf -> Right (finishBuf buf)

flattenAcyclic :: Array SCC -> Either String (Array String)
flattenAcyclic sccs =
  case foldl
    (\acc scc -> case acc of
      Left err -> Left err
      Right xs -> case scc of
        Acyclic k -> Right (pushBuf xs k)
        Cyclic ks -> Left ("cyclic module import detected: " <> intercalate " -> " ks)
    )
    (Right emptyBuf)
    sccs of
    Left err -> Left err
    Right buf -> Right (finishBuf buf)

collectEither :: forall e a. Array (Either e a) -> Either e (Array a)
collectEither xs =
  case Array.find isLeft xs of
    Just (Left err) -> Left err
    _ ->
      Right
        (Array.mapMaybe
          (\item -> case item of
            Right y -> Just y
            Left _ -> Nothing
          )
          xs
        )
  where
  isLeft = case _ of
    Left _ -> true
    Right _ -> false

collectLevelErrors :: forall a. Array (Either (Array Diagnostic) a) -> Either (Array Diagnostic) (Array a)
collectLevelErrors xs =
  if Array.any isLeft xs then
    Left
      (foldl
        (\acc item -> case item of
          Left errs -> if Array.length acc < 15 then acc <> errs else acc
          Right _ -> acc
        )
        []
        xs
      )
  else
    Right
      (Array.mapMaybe
        (\item -> case item of
          Right y -> Just y
          Left _ -> Nothing
        )
        xs
      )
  where
  isLeft = case _ of
    Left _ -> true
    Right _ -> false
