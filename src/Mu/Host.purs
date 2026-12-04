module Mu.Host
  ( ReadResult
  , ReadFileItem
  , StatItem
  , WriteResult
  , WriteOutputItem
  , WriteFileItem
  , MuMinimalHost
  , MuHost
  , mkMuHost
  , module ReExport
  ) where

import Prelude

import Data.Array as Array
import Data.Foldable (foldl)
import Data.Maybe (Maybe(..))
import Data.Set as Set
import Data.String.CodeUnits as SCU
import Effect (Effect)
import Mu.CoreFn.Types (Module)
import Mu.Pure (CodePointSource, DagPlan, MuPerfOps, PtrMemo(..), StrInterner(..), internStr, purePerfOps, purePtrMemo, pureStrInterner, ptrMemoApply, runDagPure) as ReExport
import Mu.Pure (MuPerfOps, emptyBuf, finishBuf, joinStrings, purePerfOps, pushBuf, runDagPure, splitLines)

type ReadResult =
  { error :: String
  , ok :: Boolean
  , value :: String
  }

type ReadFileItem =
  { error :: String
  , ok :: Boolean
  , path :: String
  , value :: String
  }

type StatItem =
  { exists :: Boolean
  , mtimeNs :: String
  , path :: String
  , size :: Int
  }

type WriteResult =
  { error :: String
  , ok :: Boolean
  }

type WriteOutputItem =
  { json :: String
  , modName :: String
  }

type WriteFileItem =
  { content :: String
  , path :: String
  }

-- | Minimal host capability record required to run `mu` against a filesystem.
-- | External backends (`gopurs`, `purust`, `phpurs`, `javapurs`, `sharpurs`, ...)
-- | can supply just these 9 OS primitives to `mkMuHost`, and override any parallel,
-- | packfile, or `perf` hook on the returned `MuHost` if needed for speed.
type MuMinimalHost =
  { expandGlobs :: Array String -> Effect (Array String)
  , readTextFile :: String -> Effect ReadResult
  , writeTextFile :: String -> String -> Effect WriteResult
  , statFile :: String -> Effect StatItem
  , mkdirAll :: String -> Effect WriteResult
  , fileExists :: String -> Effect Boolean
  , sha256Hex :: String -> String
  , printLine :: String -> Effect Unit
  , printErrLine :: String -> Effect Unit
  }

-- | Full capability-passing host contract for `mu`.
-- | Zero FFI is required inside `mu` itself: callers inject their own adapter
-- | (or `Mu.Host.Default.defaultHost` for the standalone `mu` CLI).
type MuHost =
  { expandGlobs :: Array String -> Effect (Array String)
  , readTextFile :: String -> Effect ReadResult
  , readTextFilesPar :: Array String -> Effect (Array ReadFileItem)
  , statFilesPar :: Array String -> Effect (Array StatItem)
  , writeTextFile :: String -> String -> Effect WriteResult
  , writeFilesPar :: Array WriteFileItem -> Effect WriteResult
  , writeOutputsPar :: String -> Boolean -> Array WriteOutputItem -> Effect WriteResult
  , fileExists :: String -> Effect Boolean
  , mkdirAll :: String -> Effect WriteResult
  , packExistingKeys :: String -> Effect (Array String)
  , readPackEntries :: String -> Array String -> Effect (Array ReadFileItem)
  , writePackEntries :: String -> Boolean -> Array WriteFileItem -> Effect WriteResult
  , writeColdCache :: String -> String -> Array String -> Array String -> Array String -> Array String -> Effect WriteResult
  , startAsyncOutputWriter :: String -> Effect Int
  , enqueueOutputFile :: Int -> String -> String -> String
  , flushAsyncOutputWriter :: forall a. a -> Effect WriteResult
  , sha256Hex :: String -> String
  , parMap :: forall a b. (a -> b) -> Array a -> Array b
  , runDag
      :: forall env res
       . Int
      -> Array Int
      -> Array Int
      -> Array Int
      -> env
      -> (env -> Int -> res)
      -> (res -> env -> env)
      -> (res -> Boolean)
      -> Array res
  , printLine :: String -> Effect Unit
  , printErrLine :: String -> Effect Unit
  , printCompiledSummary :: String -> Boolean -> Array String -> Effect Unit
  , perf :: MuPerfOps
  , encodeModuleJson :: Maybe (Module -> String)
  }

-- | Build a complete `MuHost` from the minimal 9 OS primitives, using pure PureScript
-- | sequential & directory-backed defaults for batch I/O, packfiles, parallelism, and
-- | algorithmic helpers (`purePerfOps`).
mkMuHost :: MuMinimalHost -> MuHost
mkMuHost base =
  { expandGlobs: base.expandGlobs
  , readTextFile: base.readTextFile
  , readTextFilesPar: \paths ->
      mapEff (\p -> do
        r <- base.readTextFile p
        pure { path: p, ok: r.ok, value: r.value, error: r.error }
      ) paths
  , statFilesPar: \paths -> mapEff base.statFile paths
  , writeTextFile: base.writeTextFile
  , writeFilesPar: writeFilesSeq base
  , writeOutputsPar: \outputDir quiet items -> do
      mk <- base.mkdirAll outputDir
      if not mk.ok then pure mk
      else do
        wr <- writeOutputsSeq base outputDir items
        if not wr.ok then pure wr
        else do
          printSummaryDefault base outputDir quiet (map (\it -> it.modName) items)
          pure { ok: true, error: "" }
  , fileExists: base.fileExists
  , mkdirAll: base.mkdirAll
  , packExistingKeys: \packPath -> do
      r <- base.readTextFile (packIndexPath packPath)
      if not r.ok || r.value == "" then pure []
      else pure (Array.filter (\k -> k /= "") (splitLines r.value))
  , readPackEntries: \packPath keys ->
      let dir = packDirPath packPath
      in
        mapEff (\k -> do
          r <- base.readTextFile (dir <> "/" <> k)
          pure { path: k, ok: r.ok, value: r.value, error: r.error }
        ) keys
  , writePackEntries: \packPath reset items -> do
      let
        dir = packDirPath packPath
        idxPath = packIndexPath packPath
      mk <- base.mkdirAll dir
      if not mk.ok then pure mk
      else do
        prevKeys <-
          if reset then pure []
          else do
            r <- base.readTextFile idxPath
            if not r.ok || r.value == "" then pure []
            else pure (Array.filter (\k -> k /= "") (splitLines r.value))
        wr <- writePackFilesSeq base dir items
        if not wr.ok then pure wr
        else
          let
            newKeys = dedupKeys (prevKeys <> map (\it -> it.path) items)
          in
            base.writeTextFile idxPath (joinStrings "\n" newKeys)
  , writeColdCache: \packPath manifestPath modKeys ifaceStrs instsStrs manifestEntries -> do
      let
        dir = packDirPath packPath
        idxPath = packIndexPath packPath
      mk <- base.mkdirAll dir
      if not mk.ok then pure mk
      else do
        let
          n = Array.length modKeys
          buildItems i acc =
            if i >= n then finishBuf acc
            else
              let
                mkKey = case Array.index modKeys i of
                  Just k -> k
                  Nothing -> ""
                ifc = case Array.index ifaceStrs i of
                  Just s -> s
                  Nothing -> ""
                ins = case Array.index instsStrs i of
                  Just s -> s
                  Nothing -> ""
                acc1 = pushBuf acc { path: mkKey <> ".iface", content: ifc }
                acc2 = if ins == "" then acc1 else pushBuf acc1 { path: mkKey <> ".insts", content: ins }
              in
                buildItems (i + 1) acc2
          packItems = buildItems 0 emptyBuf
        wr1 <- writePackFilesSeq base dir packItems
        if not wr1.ok then pure wr1
        else do
          wr2 <- base.writeTextFile idxPath (joinStrings "\n" (map (\it -> it.path) packItems))
          if not wr2.ok then pure wr2
          else
            let
              manContent =
                "mu-externs-v2\n"
                  <> show (Array.length manifestEntries)
                  <> (if Array.null manifestEntries then "" else "\n" <> joinStrings "\n" manifestEntries)
            in
              base.writeTextFile manifestPath manContent
  , startAsyncOutputWriter: \_ -> pure 0
  , enqueueOutputFile: \_ _ _ -> ""
  , flushAsyncOutputWriter: \_ -> pure { ok: true, error: "" }
  , sha256Hex: base.sha256Hex
  , parMap: map
  , runDag: runDagPure
  , printLine: base.printLine
  , printErrLine: base.printErrLine
  , printCompiledSummary: printSummaryDefault base
  , perf: purePerfOps
  , encodeModuleJson: Nothing
  }

packDirPath :: String -> String
packDirPath packPath = packPath <> ".d"

packIndexPath :: String -> String
packIndexPath packPath = packPath <> ".d/_index"

dedupKeys :: Array String -> Array String
dedupKeys xs =
  finishBuf
    (foldl
      (\st x ->
        if Set.member x st.seen then st
        else { seen: Set.insert x st.seen, out: pushBuf st.out x }
      )
      { seen: Set.empty, out: emptyBuf }
      xs).out

mapEff :: forall a b. (a -> Effect b) -> Array a -> Effect (Array b)
mapEff f xs = go 0 emptyBuf
  where
  n = Array.length xs
  go i acc =
    if i >= n then pure (finishBuf acc)
    else case Array.index xs i of
      Nothing -> pure (finishBuf acc)
      Just x -> do
        y <- f x
        go (i + 1) (pushBuf acc y)

dirname :: String -> String
dirname p =
  let
    n = SCU.length p
    findSlash i =
      if i < 0 then 0 - 1
      else case SCU.charAt i p of
        Just '/' -> i
        _ -> findSlash (i - 1)
    idx = findSlash (n - 1)
  in
    if idx <= 0 then "." else SCU.slice 0 idx p

writeFilesSeq :: MuMinimalHost -> Array WriteFileItem -> Effect WriteResult
writeFilesSeq base items = go 0
  where
  n = Array.length items
  go i =
    if i >= n then pure { ok: true, error: "" }
    else case Array.index items i of
      Nothing -> pure { ok: true, error: "" }
      Just it -> do
        mk <- base.mkdirAll (dirname it.path)
        if not mk.ok then pure mk
        else do
          wr <- base.writeTextFile it.path it.content
          if not wr.ok then pure wr
          else go (i + 1)

writePackFilesSeq :: MuMinimalHost -> String -> Array WriteFileItem -> Effect WriteResult
writePackFilesSeq base dir items = go 0
  where
  n = Array.length items
  go i =
    if i >= n then pure { ok: true, error: "" }
    else case Array.index items i of
      Nothing -> pure { ok: true, error: "" }
      Just it -> do
        wr <- base.writeTextFile (dir <> "/" <> it.path) it.content
        if not wr.ok then pure wr
        else go (i + 1)

writeOutputsSeq :: MuMinimalHost -> String -> Array WriteOutputItem -> Effect WriteResult
writeOutputsSeq base outputDir items = go 0
  where
  n = Array.length items
  go i =
    if i >= n then pure { ok: true, error: "" }
    else case Array.index items i of
      Nothing -> pure { ok: true, error: "" }
      Just it -> do
        let modDir = outputDir <> "/" <> it.modName
        mk <- base.mkdirAll modDir
        if not mk.ok then pure mk
        else do
          wr <- base.writeTextFile (modDir <> "/corefn.json") it.json
          if not wr.ok then pure wr
          else go (i + 1)

printSummaryDefault :: MuMinimalHost -> String -> Boolean -> Array String -> Effect Unit
printSummaryDefault base outputDir quiet modNames =
  let
    n = Array.length modNames
    go i =
      if i >= n then pure unit
      else case Array.index modNames i of
        Nothing -> pure unit
        Just m -> do
          if quiet then
            base.printErrLine ("[" <> show (i + 1) <> " of " <> show n <> "] Compiling " <> m)
          else
            base.printLine ("mu: compiled " <> m <> " -> " <> outputDir <> "/" <> m <> "/corefn.json")
          go (i + 1)
  in
    go 0
