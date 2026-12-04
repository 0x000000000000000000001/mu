module Mu.Host.Default
  ( defaultPerfOps
  , defaultHost
  , compileFiles
  , compileFilesStreaming
  , openCacheSession
  , materializeFromSession
  , compileModulesFromCache
  , compileSourceFromCache
  ) where

import Prelude

import Data.Either (Either)
import Data.Map (Map)
import Data.Maybe (Maybe(..))
import Effect (Effect)
import Mu.Api
  ( CacheSession
  , CompileOptions
  , CompileResult
  , CompiledModuleMem
  , Diagnostic
  , MuHost
  , MuPerfOps
  , PtrMemo(..)
  , StrInterner(..)
  , compileFilesStreamingWithHost
  , compileFilesWithHost
  , compileModulesFromCacheWithHost
  , compileSourceFromCacheWithHost
  , materializeFromSessionWithHost
  , openCacheSessionWithHost
  )
import Mu.FFI.Host as Host
import Mu.Host.Default.ToJson as FastToJson

-- | Native Go/JS-accelerated `MuPerfOps` backed by `Mu.FFI.Host`.
-- | Confined to standalone `mu` CLI binaries; external backends embedding `mu` as a library
-- | should supply their own `MuHost` adapter via `Mu.Api.*WithHost`.
defaultPerfOps :: MuPerfOps
defaultPerfOps =
  { newPtrMemo: \capHint ->
      let m = Host.newPtrMemo capHint
      in PtrMemo (\f x -> Host.ptrMemoApply m f x)
  , newStrInterner: \capHint ->
      let m = Host.newStrInterner capHint
      in StrInterner (\s -> Host.strIntern m s)
  , joinStrings: \sep xs -> Host.joinStrings sep xs
  , joinInts: \sep xs -> Host.joinInts sep xs
  , escapeJsonString: \s -> Host.escapeJsonString s
  , escapeLine: \s -> Host.escapeLine s
  , unescapeLine: \s -> Host.unescapeLine s
  , splitLines: \s -> Host.splitLines s
  , parseNumber: \s -> Host.parseNumber s
  , parseHexInt: \s -> Host.parseHexInt s
  , charFromCode: \c -> Host.charFromCode c
  , mkCodePointSource: \s ->
      let ncp = Host.newNativeCodePoints s
      in
        { cps: Host.nativeCodePointsArray ncp
        , slice: \start end -> Host.nativeCodePointsSlice ncp start end
        }
  , codePointsToString: \cps -> Host.codePointsToString cps
  , isUnicodeLower: \c -> Host.isUnicodeLower c
  , isUnicodeUpper: \c -> Host.isUnicodeUpper c
  , isUnicodeOp: \c -> Host.isUnicodeOp c
  , buildDagPlan: \ns cs -> Host.buildDagPlan ns cs
  , computeAncestors: \os fs ss -> Host.computeAncestors os fs ss
  }

-- | Default `MuHost` adapter for the standalone `mu` CLI binary (Go + JS FFI).
defaultHost :: MuHost
defaultHost =
  { expandGlobs: Host.expandGlobs
  , readTextFile: Host.readTextFile
  , readTextFilesPar: Host.readTextFilesPar
  , statFilesPar: Host.statFilesPar
  , writeTextFile: Host.writeTextFile
  , writeFilesPar: Host.writeFilesPar
  , writeOutputsPar: Host.writeOutputsPar
  , fileExists: Host.fileExists
  , mkdirAll: Host.mkdirAll
  , packExistingKeys: Host.packExistingKeys
  , readPackEntries: Host.readPackEntries
  , writePackEntries: Host.writePackEntries
  , writeColdCache: Host.writeColdCache
  , startAsyncOutputWriter: Host.startAsyncOutputWriter
  , enqueueOutputFile: Host.enqueueOutputFile
  , flushAsyncOutputWriter: Host.flushAsyncOutputWriter
  , sha256Hex: Host.sha256Hex
  , parMap: Host.parMap
  , runDag: Host.runDag
  , printLine: Host.printLine
  , printErrLine: Host.printErrLine
  , printCompiledSummary: Host.printCompiledSummary
  , perf: defaultPerfOps
  , encodeModuleJson: Just FastToJson.moduleToJson
  }

-- | Convenience wrappers bound to `defaultHost` for standalone `mu` CLI usage.
compileFiles :: CompileOptions -> Array String -> Effect (Either (Array Diagnostic) CompileResult)
compileFiles = compileFilesWithHost defaultHost

compileFilesStreaming
  :: CompileOptions
  -> Array String
  -> (Array CompiledModuleMem -> Effect Unit)
  -> Effect (Either (Array Diagnostic) CompileResult)
compileFilesStreaming = compileFilesStreamingWithHost defaultHost

openCacheSession :: CompileOptions -> Effect (Either String CacheSession)
openCacheSession = openCacheSessionWithHost defaultHost

materializeFromSession
  :: CacheSession
  -> Array String
  -> Map String String
  -> Effect (Either (Array Diagnostic) { session :: CacheSession, modules :: Array CompiledModuleMem })
materializeFromSession = materializeFromSessionWithHost defaultHost

compileModulesFromCache :: CompileOptions -> Array String -> Effect (Either (Array Diagnostic) (Array CompiledModuleMem))
compileModulesFromCache = compileModulesFromCacheWithHost defaultHost

compileSourceFromCache :: CompileOptions -> String -> String -> Effect (Either (Array Diagnostic) CompiledModuleMem)
compileSourceFromCache = compileSourceFromCacheWithHost defaultHost
