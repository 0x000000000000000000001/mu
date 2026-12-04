module Mu.Driver
  ( SourceInput
  , CompiledModule
  , CompiledModuleMem
  , ModuleManifestEntry
  , IncrementalOptions
  , IncrementalResult
  , compileModules
  , compileModulesMem
  , compileIncremental
  , compileIncrementalWith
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
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Mu.Check (GlobalEnv, checkModule, emptyGlobalEnv, extendGlobalEnv)
import Mu.Check.SCC (SCC(..), computeSCCs)
import Mu.CoreFn.ToJson (moduleToJson)
import Mu.CoreFn.Types (ModuleName)
import Mu.CoreFn.Types as CoreFn
import Mu.Diagnostic (Diagnostic, diagnosticFromErrorString, formatDiagnosticText)
import Mu.FFI.Host as Host
import Mu.Module.Externs (ManifestEntry, decodeInterface, decodeLocalInsts, decodeManifest, encodeInterface, encodeLocalInsts, encodeManifest)
import Mu.Module.Interface (ClassInfo, InstanceInfo, ModuleInterface, NewtypeInfo)
import Mu.Syntax.Ast (SurfaceModule)
import Mu.Syntax.Lexer (tokenize)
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
  }

type IncrementalOptions =
  { outputDir :: String
  , cacheDir :: String
  , emitCoreFnJson :: Boolean
  , quiet :: Boolean
  , forceAll :: Boolean
  }

type IncrementalResult =
  { compiled :: Array CompiledModuleMem
  , cachedKeys :: Array String
  , orderedKeys :: Array String
  , moduleEntries :: Array ModuleManifestEntry
  , interfaces :: Map ModuleName ModuleInterface
  , warnings :: Array Diagnostic
  }

type ParsedInput =
  { path :: String
  , key :: String
  , surf :: SurfaceModule
  , deps :: Set String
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
  , depHashes :: Array (Tuple String String)
  }

type ModuleNode =
  { modKey :: String
  , path :: String
  , mtimeNs :: String
  , size :: Int
  , sourceHash :: String
  , deps :: Set String
  , cached :: Maybe ManifestEntry
  , parsed :: Maybe ParsedInput
  }

type ModHashes =
  { ifaceHash :: String
  , transInstHash :: String
  }

data ChunkList a
  = CLNil
  | CLCons (Array a) (ChunkList a)

type ChunkBuf a =
  { chunks :: ChunkList a
  , cur :: Array a
  , len :: Int
  }

emptyBuf :: forall a. ChunkBuf a
emptyBuf = { chunks: CLNil, cur: [], len: 0 }

pushBuf :: forall a. ChunkBuf a -> a -> ChunkBuf a
pushBuf b x =
  if Array.length b.cur >= 64 then
    { chunks: CLCons b.cur b.chunks, cur: [ x ], len: b.len + 1 }
  else
    { chunks: b.chunks, cur: Array.snoc b.cur x, len: b.len + 1 }

finishBuf :: forall a. ChunkBuf a -> Array a
finishBuf b =
  if b.len == 0 then []
  else Array.concat (revChunks (CLCons b.cur b.chunks) [])
  where
  revChunks cs out = case cs of
    CLNil -> out
    CLCons c rest -> revChunks rest (Array.cons c out)

type IncState =
  { curHashes :: Map String ModHashes
  , loadedIfaces :: Map ModuleName ModuleInterface
  , loadedIfaceKeys :: Set String
  , pendingCleanInsts :: ChunkBuf String
  , globalEnv :: GlobalEnv
  , recompiled :: ChunkBuf Host.WriteOutputItem
  , compiledMem :: ChunkBuf CompiledModuleMem
  , cachedKeys :: ChunkBuf String
  , warnings :: ChunkBuf Diagnostic
  , cacheWrites :: ChunkBuf Host.WriteFileItem
  , newManifest :: ChunkBuf ManifestEntry
  , manifestDirty :: Boolean
  }

-- | Pure in-memory multi-module compiler (no disk cache, emits corefn JSON strings).
compileModules :: Array SourceInput -> Either String (Array CompiledModule)
compileModules inputs =
  case compileModulesMem true inputs of
    Left diags -> Left (Host.joinStrings "\n" (map formatDiagnosticText diags))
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

-- | Pure in-memory multi-module compiler returning full TAST `CoreFn.Module` values.
compileModulesMem :: Boolean -> Array SourceInput -> Either (Array Diagnostic) (Array CompiledModuleMem)
compileModulesMem emitJson inputs = do
  parsed <- collectEither (Host.parMap parseOne inputs)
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
        levelRes <- collectLevelErrors (Host.parMap (compileOnePure emitJson st.ifaces st.globalEnv) levelInputs)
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
                  , ifaces: Map.insert r.moduleName r.interface s.ifaces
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
compileIncremental :: String -> Boolean -> Array String -> Effect (Either String Unit)
compileIncremental outputDir quiet paths = do
  res <-
    compileIncrementalWith
      { outputDir
      , cacheDir: outputDir <> "/.mu-cache"
      , emitCoreFnJson: true
      , quiet
      , forceAll: false
      }
      (\_ -> pure unit)
      paths
  pure case res of
    Left diags -> Left (Host.joinStrings "\n" (map formatDiagnosticText diags))
    Right _ -> Right unit

-- | Configurable incremental + DAG-parallel compiler supporting pure in-memory TAST delivery
-- | (`emitCoreFnJson: false`) and per-level streaming callbacks (`onLevel`).
compileIncrementalWith
  :: IncrementalOptions
  -> (Array CompiledModuleMem -> Effect Unit)
  -> Array String
  -> Effect (Either (Array Diagnostic) IncrementalResult)
compileIncrementalWith opts onLevel paths = do
  let
    outputDir = opts.outputDir
    cacheDir = opts.cacheDir
    manifestPath = cacheDir <> "/manifest.txt"
    packPath = cacheDir <> "/externs.pack"
    ifaceKey k = k <> ".iface"
    instsKey k = k <> ".insts"
    corefnPath k = outputDir <> "/" <> k <> "/corefn.json"

  -- 1. Load previous manifest + pack index if present (missing/corrupt or forceAll => clean Cold build)
  mRes <-
    if opts.forceAll then pure { ok: false, value: "", error: "" }
    else Host.readTextFile manifestPath
  let
    manifestByPath :: Map String ManifestEntry
    manifestByPath =
      if not mRes.ok then Map.empty
      else case decodeManifest mRes.value of
        Left _ -> Map.empty
        Right entries -> foldl (\m e -> Map.insert e.sourcePath e m) Map.empty entries
    isColdManifest = Map.size manifestByPath == 0

  packKeysArr <-
    if isColdManifest then pure []
    else Host.packExistingKeys packPath
  let
    existingPackKeys :: Set String
    existingPackKeys = Set.fromFoldable packKeysArr

  -- 2. Stat all source files in parallel
  srcStats <- Host.statFilesPar paths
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
        else Host.statFilesPar corefnCheckPaths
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
                      , cached: Just e
                      , parsed: Nothing
                      }
                  in
                    acc { cleanNodes = pushBuf acc.cleanNodes node }
                _ ->
                  acc { toReadStats = pushBuf acc.toReadStats st }
            )
            { cleanNodes: emptyBuf, toReadStats: emptyBuf }
            srcStats
        toReadStatsArr = finishBuf partitioned.toReadStats

      -- Fast no-op exit: every source file matches manifest mtime+size, all outputs & cache entries exist, and no files were removed.
      if Array.null toReadStatsArr && partitioned.cleanNodes.len == Map.size manifestByPath then do
        let
          cleanNodes = finishBuf partitioned.cleanNodes
          cleanKeys = map (\n -> n.modKey) cleanNodes
          entries = Array.mapMaybe (\n -> map manifestEntryToSummary n.cached) cleanNodes
        pure
          (Right
            { compiled: []
            , cachedKeys: cleanKeys
            , orderedKeys: cleanKeys
            , moduleEntries: entries
            , interfaces: Map.empty
            , warnings: []
            }
          )
      else do
        -- 4. Parallel read + hash + parse only for files that changed or are new
        readItems <-
          if Array.null toReadStatsArr then pure []
          else Host.readTextFilesPar (map (\st -> st.path) toReadStatsArr)

        case collectReadErrors readItems of
          Left err -> pure (Left [ diagnosticFromErrorString Nothing Nothing err ])
          Right readContents -> do
            let
              statByPath =
                foldl (\m st -> Map.insert st.path st m) Map.empty toReadStatsArr

              hashed =
                Host.parMap
                  (\it ->
                    let
                      sh = Host.sha256Hex it.value
                      st = case Map.lookup it.path statByPath of
                        Just x -> x
                        Nothing -> { path: it.path, exists: true, mtimeNs: "", size: 0 }
                    in
                      case Map.lookup it.path manifestByPath of
                        Just e | entryFilesOk e && sh == e.sourceHash ->
                          -- Source bytes unchanged (e.g. file touched): reuse cache, refresh mtime
                          Right
                            { modKey: e.modKey
                            , path: it.path
                            , mtimeNs: st.mtimeNs
                            , size: st.size
                            , sourceHash: sh
                            , deps: Set.fromFoldable e.deps
                            , cached: Just (e { mtimeNs = st.mtimeNs, size = st.size })
                            , parsed: Nothing
                            }
                        _ ->
                          case parseOne { path: it.path, source: it.value } of
                            Left err -> Left err
                            Right p ->
                              Right
                                { modKey: p.key
                                , path: it.path
                                , mtimeNs: st.mtimeNs
                                , size: st.size
                                , sourceHash: sh
                                , deps: p.deps
                                , cached: Nothing
                                , parsed: Just p
                                }
                  )
                  readContents

            case collectEither hashed of
              Left err -> pure (Left err)
              Right readNodes -> do
                let
                  cleanNodesArr = finishBuf partitioned.cleanNodes
                  allNodes = cleanNodesArr <> readNodes
                  byKey :: Map String ModuleNode
                  byKey = foldl (\m n -> Map.insert n.modKey n m) Map.empty allNodes
                  depMap :: Map String (Set String)
                  depMap = foldl (\m n -> Map.insert n.modKey n.deps m) Map.empty allNodes
                  depNodes = map (\n -> { name: n.modKey, deps: n.deps }) allNodes
                  sccs = computeSCCs depNodes
                case flattenAcyclic sccs of
                  Left err -> pure (Left [ diagnosticFromErrorString Nothing Nothing err ])
                  Right orderedKeys -> do
                    let
                      levels = groupIntoLevels orderedKeys depMap
                      initSt :: IncState
                      initSt =
                        { curHashes: Map.empty
                        , loadedIfaces: Map.empty
                        , loadedIfaceKeys: Set.empty
                        , pendingCleanInsts: emptyBuf
                        , globalEnv: emptyGlobalEnv
                        , recompiled: emptyBuf
                        , compiledMem: emptyBuf
                        , cachedKeys: emptyBuf
                        , warnings: emptyBuf
                        , cacheWrites: emptyBuf
                        , newManifest: emptyBuf
                        , manifestDirty: not (Array.null readNodes) || Array.length allNodes /= Map.size manifestByPath
                        }
                    eFinal <- runLevels opts onLevel packPath ifaceKey instsKey byKey levels 0 initSt
                    case eFinal of
                      Left err -> pure (Left err)
                      Right finalSt -> do
                        let
                          recompiledArr = finishBuf finalSt.recompiled
                          cacheWritesArr = finishBuf finalSt.cacheWrites
                          finalManifest = finishBuf finalSt.newManifest
                        wrOut <-
                          if not opts.emitCoreFnJson || Array.null recompiledArr then pure { ok: true, error: "" }
                          else Host.writeOutputsPar outputDir opts.quiet recompiledArr
                        if not wrOut.ok then
                          pure (Left [ diagnosticFromErrorString Nothing Nothing wrOut.error ])
                        else do
                          wrPack <-
                            if Array.null cacheWritesArr && not isColdManifest then
                              pure { ok: true, error: "" }
                            else
                              Host.writePackEntries packPath isColdManifest cacheWritesArr
                          if not wrPack.ok then
                            pure (Left [ diagnosticFromErrorString Nothing Nothing wrPack.error ])
                          else do
                            wrManifest <-
                              if finalSt.manifestDirty || not (Array.null cacheWritesArr) then
                                Host.writeFilesPar
                                  [ { path: manifestPath
                                    , content: encodeManifest finalManifest
                                    }
                                  ]
                              else
                                pure { ok: true, error: "" }
                            if not wrManifest.ok then
                              pure (Left [ diagnosticFromErrorString Nothing Nothing wrManifest.error ])
                            else
                              pure
                                (Right
                                  { compiled: finishBuf finalSt.compiledMem
                                  , cachedKeys: finishBuf finalSt.cachedKeys
                                  , orderedKeys
                                  , moduleEntries: map manifestEntryToSummary finalManifest
                                  , interfaces: finalSt.loadedIfaces
                                  , warnings: finishBuf finalSt.warnings
                                  }
                                )

runLevels
  :: IncrementalOptions
  -> (Array CompiledModuleMem -> Effect Unit)
  -> String
  -> (String -> String)
  -> (String -> String)
  -> Map String ModuleNode
  -> Array (Array String)
  -> Int
  -> IncState
  -> Effect (Either (Array Diagnostic) IncState)
runLevels opts onLevel packPath ifaceKey instsKey byKey levels idx st =
  case Array.index levels idx of
    Nothing -> pure (Right st)
    Just levelKeys -> do
      let
        classify acc key =
          case Map.lookup key byKey of
            Nothing -> acc
            Just node ->
              let localDeps = sortedLocalDeps node.deps byKey
              in
                case node.parsed of
                  Nothing ->
                    case node.cached of
                      Just e | depsHashesMatch localDeps e.depHashes st.curHashes ->
                        acc { clean = pushBuf acc.clean { key, node, entry: e } }
                      _ ->
                        acc { dirty = pushBuf acc.dirty { key, node, localDeps } }
                  Just _ ->
                    acc { dirty = pushBuf acc.dirty { key, node, localDeps } }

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
        runLevels opts onLevel packPath ifaceKey instsKey byKey levels (idx + 1) st1
      else do
        -- 1. Flush any pending clean modules' .insts into globalEnv in exact topological order
        eGlobal <- flushPendingInsts packPath instsKey (finishBuf st.pendingCleanInsts) st.globalEnv
        case eGlobal of
          Left err -> pure (Left [ diagnosticFromErrorString Nothing Nothing err ])
          Right globalEnv1 -> do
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
                rItems <- Host.readTextFilesPar (map (\d -> d.node.path) needParseDirty)
                case collectReadErrors rItems of
                  Left err -> pure (Left [ diagnosticFromErrorString Nothing Nothing err ])
                  Right contents ->
                    let
                      parsedArr = Host.parMap (\it -> parseOne { path: it.path, source: it.value }) contents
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
                      [ "Data.Generic.Rep", "Data.Ordering", "Data.Eq", "Data.Ord", "Data.HeytingAlgebra", "Data.Functor", "Data.Semigroup", "Data.Monoid", "Control.Apply", "Control.Applicative", "Data.Foldable", "Data.Traversable", "Data.Tuple", "Data.Either" ]
                eIfaces1 <- loadInterfaces packPath ifaceKey st.curHashes st.loadedIfaces st.loadedIfaceKeys (Array.fromFoldable neededIfaceKeys)
                case eIfaces1 of
                  Left err -> pure (Left [ diagnosticFromErrorString Nothing Nothing err ])
                  Right { ifaces: loadedIfaces1, keys: loadedIfaceKeys1 } -> do
                    -- 4. Build dirty compile jobs and run them in parallel across all cores
                    let
                      buildJob d =
                        case d.node.parsed of
                          Just p -> Right { node: d.node, parsed: p, localDeps: d.localDeps }
                          Nothing -> case Map.lookup d.key extraParsedMap of
                            Just p -> Right { node: d.node, parsed: p, localDeps: d.localDeps }
                            Nothing -> Left [ diagnosticFromErrorString (Just d.key) (Just d.node.path) ("internal error: missing parsed AST for " <> d.key) ]
                    case collectEither (map buildJob dirtyArr) of
                      Left err -> pure (Left err)
                      Right jobs -> do
                        let
                          compiledRes =
                            Host.parMap (compileOneInc opts.emitCoreFnJson loadedIfaces1 globalEnv1 st.curHashes) jobs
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
                                  , pendingCleanInsts = emptyBuf
                                  , globalEnv = globalEnv1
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
                                              { modKey: key, path: "", mtimeNs: "", size: 0, sourceHash: "", deps: Set.empty, cached: Nothing, parsed: Nothing }
                                          entry =
                                            { modKey: r.modKey
                                            , sourcePath: node.path
                                            , mtimeNs: node.mtimeNs
                                            , size: node.size
                                            , sourceHash: node.sourceHash
                                            , ifaceHash: r.ifaceHash
                                            , transInstHash: r.transInstHash
                                            , hasInsts: r.hasInsts
                                            , deps: Array.fromFoldable node.deps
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
                                              , loadedIfaces: Map.insert r.moduleName r.interface s.loadedIfaces
                                              , loadedIfaceKeys: Set.insert r.modKey s.loadedIfaceKeys
                                              , pendingCleanInsts: s.pendingCleanInsts
                                              , globalEnv: extendGlobalEnv r.localClasses r.localInstances r.localNewtypes s.globalEnv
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
                            runLevels opts onLevel packPath ifaceKey instsKey byKey levels (idx + 1) merged.st

flushPendingInsts
  :: String
  -> (String -> String)
  -> Array String
  -> GlobalEnv
  -> Effect (Either String GlobalEnv)
flushPendingInsts packPath instsKey pending globalEnv =
  if Array.null pending then pure (Right globalEnv)
  else do
    items <- Host.readPackEntries packPath (map instsKey pending)
    case collectReadErrors items of
      Left err -> pure (Left err)
      Right contents ->
        let
          decoded = Host.parMap (\it -> decodeLocalInsts it.value) contents
        in
          case collectEither decoded of
            Left err -> pure (Left err)
            Right instsArr ->
              pure (Right (foldl (\ge ci -> extendGlobalEnv ci.localClasses ci.localInstances ci.localNewtypes ge) globalEnv instsArr))

loadInterfaces
  :: String
  -> (String -> String)
  -> Map String ModHashes
  -> Map ModuleName ModuleInterface
  -> Set String
  -> Array String
  -> Effect (Either String { ifaces :: Map ModuleName ModuleInterface, keys :: Set String })
loadInterfaces packPath ifaceKey curHashes ifaces0 keys0 keysToLoad =
  if Array.null keysToLoad then pure (Right { ifaces: ifaces0, keys: keys0 })
  else do
    items <- Host.readPackEntries packPath (map ifaceKey keysToLoad)
    case collectReadErrors items of
      Left err -> pure (Left err)
      Right contents ->
        let
          decoded = Host.parMap (\it -> decodeInterface it.value) contents
        in
          case collectEither decoded of
            Left err -> pure (Left err)
            Right ifaceArr -> do
              let
                st1 =
                  foldl
                    (\acc iface ->
                      let k = Host.joinStrings "." iface.moduleName
                      in
                        { ifaces: Map.insert iface.moduleName iface acc.ifaces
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
                          let tk = Host.joinStrings "." o.targetMod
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
                pure (Right st1)
              else
                loadInterfaces packPath ifaceKey curHashes st1.ifaces st1.keys (Array.fromFoldable opTargetKeys)

compileOnePure :: Boolean -> Map ModuleName ModuleInterface -> GlobalEnv -> ParsedInput -> Either (Array Diagnostic) LevelCompiled
compileOnePure emitJson ifaces globalEnv p = do
  res <- checkModule ifaces globalEnv p.path p.surf
  let json = if emitJson then Just (moduleToJson res.coreModule) else Nothing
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
    , depHashes: []
    }

compileOneInc
  :: Boolean
  -> Map ModuleName ModuleInterface
  -> GlobalEnv
  -> Map String ModHashes
  -> { node :: ModuleNode, parsed :: ParsedInput, localDeps :: Array String }
  -> Either (Array Diagnostic) LevelCompiled
compileOneInc emitJson ifaces globalEnv curHashes job = do
  res <- checkModule ifaces globalEnv job.node.path job.parsed.surf
  let
    json = if emitJson then Just (moduleToJson res.coreModule) else Nothing
    ifaceStr = encodeInterface res.interface
    ifaceHash = Host.sha256Hex ifaceStr
    hasInsts = not (Array.null res.localClasses) || not (Array.null res.localInstances) || not (Array.null res.localNewtypes)
    instsStr = if hasInsts then encodeLocalInsts res.localClasses res.localInstances res.localNewtypes else ""
    depHashes = computeDepHashes job.localDeps curHashes
    transInstHash = computeTransInstHash instsStr job.localDeps curHashes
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
    , depHashes
    }

sortedLocalDeps :: Set String -> Map String ModuleNode -> Array String
sortedLocalDeps deps byKey =
  Array.filter (\d -> Map.member d byKey) (Array.fromFoldable deps)

computeDepHashes :: Array String -> Map String ModHashes -> Array (Tuple String String)
computeDepHashes localDeps curHashes =
  map
    (\d ->
      case Map.lookup d curHashes of
        Nothing -> Tuple d ""
        Just h -> Tuple d (h.ifaceHash <> ":" <> h.transInstHash)
    )
    localDeps

computeTransInstHash :: String -> Array String -> Map String ModHashes -> String
computeTransInstHash instsStr localDeps curHashes =
  let
    depInstHashes =
      map
        (\d -> case Map.lookup d curHashes of
          Nothing -> ""
          Just h -> h.transInstHash
        )
        localDeps
  in
    Host.sha256Hex (instsStr <> "\n" <> Host.joinStrings "|" depInstHashes)

depsHashesMatch :: Array String -> Array (Tuple String String) -> Map String ModHashes -> Boolean
depsHashesMatch localDeps saved curHashes =
  if Array.length localDeps /= Array.length saved then false
  else
    Array.all
      (\(Tuple d expected) ->
        case Map.lookup d curHashes of
          Nothing -> false
          Just h -> (h.ifaceHash <> ":" <> h.transInstHash) == expected
      )
      saved

findMissingStat :: Array Host.StatItem -> Maybe String
findMissingStat stats =
  case Array.find (\s -> not s.exists) stats of
    Nothing -> Nothing
    Just s -> Just s.path

manifestEntryToSummary :: ManifestEntry -> ModuleManifestEntry
manifestEntryToSummary e =
  let
    depStr = Host.joinStrings "," (map (\(Tuple d h) -> d <> "=" <> h) e.depHashes)
    digest = Host.sha256Hex (e.sourceHash <> "|" <> e.ifaceHash <> "|" <> e.transInstHash <> "|" <> depStr)
  in
    { name: e.modKey
    , path: e.sourcePath
    , digest
    }

collectReadErrors :: Array Host.ReadFileItem -> Either String (Array Host.ReadFileItem)
collectReadErrors items =
  case Array.find (\it -> not it.ok) items of
    Just bad -> Left ("mu: failed to read " <> bad.path <> ": " <> bad.error)
    Nothing -> Right items

wrapStrErr :: forall a. Either String a -> Either (Array Diagnostic) a
wrapStrErr = case _ of
  Left err -> Left [ diagnosticFromErrorString Nothing Nothing err ]
  Right x -> Right x

parseOne :: SourceInput -> Either (Array Diagnostic) ParsedInput
parseOne inp =
  case parseOneRaw inp of
    Left err -> Left [ diagnosticFromErrorString Nothing (Just inp.path) err ]
    Right ok -> Right ok

parseOneRaw :: SourceInput -> Either String ParsedInput
parseOneRaw inp = do
  tokens <- tokenize inp.path inp.source
  surf <- parseModule tokens
  let deps = Set.fromFoldable (map (\imp -> Host.joinStrings "." imp.moduleName) surf.imports)
  Right { path: inp.path, key: Host.joinStrings "." surf.name, surf, deps }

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
  case foldl
    (\acc item -> case acc of
      Left err -> Left err
      Right ys -> case item of
        Left err -> Left err
        Right y -> Right (pushBuf ys y)
    )
    (Right emptyBuf)
    xs of
    Left err -> Left err
    Right buf -> Right (finishBuf buf)

collectLevelErrors :: forall a. Array (Either (Array Diagnostic) a) -> Either (Array Diagnostic) (Array a)
collectLevelErrors xs =
  let
    res =
      foldl
        (\acc item -> case item of
          Left errs ->
            if Array.length acc.errs < 15 then acc { errs = acc.errs <> errs }
            else acc
          Right y -> acc { ok = pushBuf acc.ok y }
        )
        { errs: [], ok: emptyBuf }
        xs
  in
    if Array.null res.errs then Right (finishBuf res.ok)
    else Left res.errs
