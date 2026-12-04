module Mu.FFI.Host
  ( module ReExport
  , NumberResult
  , IntResult
  , argv
  , readTextFile
  , readTextFilesPar
  , statFilesPar
  , writeTextFile
  , writeOutputsPar
  , writeFilesPar
  , packExistingKeys
  , readPackEntries
  , writePackEntries
  , mkdirAll
  , fileExists
  , printLine
  , printErrLine
  , printErrText
  , exitCode
  , parseNumber
  , parseHexInt
  , charFromCode
  , escapeJsonString
  , joinStrings
  , joinInts
  , TypeTableBuf
  , newTypeTable
  , ttLookupPtr
  , ttIntern
  , ttInternNamed
  , ttInternUnary
  , ttInternAdt
  , ttInternTypeApp
  , ttInternFunc
  , ttInternRow
  , ttInternForAll
  , ttFormatConstraint
  , ttInternConstrained
  , ttSeq
  , ttEntriesJson
  , PtrMemo
  , newPtrMemo
  , ptrMemoApply
  , StrInterner
  , newStrInterner
  , strIntern
  , StrBuf
  , newStrBuf
  , sbWrite
  , sbWriteInt
  , sbWriteJsonStr
  , sbWriteJsonStrArray
  , sbWriteJsonIntArray
  , sbWriteTypeTable
  , sbReset
  , sbWriteLine
  , sbWriteEscapedLine
  , sbWriteIntLine
  , sbFinish
  , ArrBuf
  , newArrBuf
  , abPush
  , abToArray
  , computeAncestors
  , writeOutputFileSync
  , startAsyncOutputWriter
  , enqueueOutputFile
  , flushAsyncOutputWriter
  , writeColdCache
  , printCompiledSummary
  , runDag
  , buildDagPlan
  , LineBuf
  , mkLineBuf
  , lineBufLen
  , lineBufAt
  , splitLines
  , escapeLine
  , unescapeLine
  , sha256Hex
  , stringToCodePoints
  , codePointAt
  , codePointsToString
  , sliceCodePoints
  , NativeCodePoints
  , newNativeCodePoints
  , nativeCodePointsArray
  , nativeCodePointsSlice
  , isUnicodeLower
  , isUnicodeUpper
  , isUnicodeOp
  , parMap
  , topoSort
  , expandGlobs
  , finishProfile
  ) where

import Prelude

import Data.Maybe (Maybe(..))
import Effect (Effect)
import Mu.Host (DagPlan, ReadFileItem, ReadResult, StatItem, WriteFileItem, WriteOutputItem, WriteResult)
import Mu.Host (DagPlan, ReadFileItem, ReadResult, StatItem, WriteFileItem, WriteOutputItem, WriteResult) as ReExport

type NumberResult =
  { ok :: Boolean
  , value :: Number
  }

type IntResult =
  { ok :: Boolean
  , value :: Int
  }

foreign import argv :: Effect (Array String)
foreign import readTextFile :: String -> Effect ReadResult
foreign import readTextFilesPar :: Array String -> Effect (Array ReadFileItem)
foreign import statFilesPar :: Array String -> Effect (Array StatItem)
foreign import writeTextFile :: String -> String -> Effect WriteResult
foreign import writeOutputsPar :: String -> Boolean -> Array WriteOutputItem -> Effect WriteResult
foreign import writeFilesPar :: Array WriteFileItem -> Effect WriteResult
foreign import packExistingKeys :: String -> Effect (Array String)
foreign import readPackEntries :: String -> Array String -> Effect (Array ReadFileItem)
foreign import writePackEntries :: String -> Boolean -> Array WriteFileItem -> Effect WriteResult
foreign import mkdirAll :: String -> Effect WriteResult
foreign import fileExists :: String -> Effect Boolean
foreign import printLine :: String -> Effect Unit
foreign import printErrLine :: String -> Effect Unit
foreign import printErrText :: String -> Effect Unit
foreign import exitCode :: Int -> Effect Unit
foreign import parseNumberImpl :: String -> NumberResult
foreign import parseHexIntImpl :: String -> IntResult
foreign import charFromCode :: Int -> Char
foreign import escapeJsonString :: String -> String
foreign import joinStrings :: String -> Array String -> String
foreign import joinInts :: String -> Array Int -> String
foreign import data TypeTableBuf :: Type
foreign import newTypeTable :: Int -> TypeTableBuf
foreign import ttLookupPtr :: forall a. TypeTableBuf -> a -> Int
foreign import ttIntern :: forall a. TypeTableBuf -> a -> String -> Int
foreign import ttInternNamed :: forall a. TypeTableBuf -> a -> String -> String -> Int
foreign import ttInternUnary :: forall a. TypeTableBuf -> a -> String -> Int -> Int
foreign import ttInternAdt :: forall a. TypeTableBuf -> a -> Array String -> Array Int -> Int
foreign import ttInternTypeApp :: forall a. TypeTableBuf -> a -> Int -> Array Int -> Int
foreign import ttInternFunc :: forall a. TypeTableBuf -> a -> Array Int -> Int -> Int
foreign import ttInternRow :: forall a. TypeTableBuf -> a -> Array String -> Array Int -> Int -> Int
foreign import ttInternForAll :: forall a. TypeTableBuf -> a -> Array String -> Int -> Int
foreign import ttFormatConstraint :: Array String -> Array Int -> String
foreign import ttInternConstrained :: forall a. TypeTableBuf -> a -> Array String -> Int -> Int
foreign import ttSeq :: TypeTableBuf -> Int -> TypeTableBuf
foreign import ttEntriesJson :: TypeTableBuf -> String
foreign import data PtrMemo :: Type
foreign import newPtrMemo :: Int -> PtrMemo
foreign import ptrMemoApply :: forall a b. PtrMemo -> (a -> b) -> a -> b
foreign import data StrInterner :: Type
foreign import newStrInterner :: Int -> StrInterner
foreign import strIntern :: StrInterner -> String -> String
foreign import data StrBuf :: Type
foreign import newStrBuf :: Int -> StrBuf
foreign import sbWrite :: StrBuf -> String -> StrBuf
foreign import sbWriteInt :: StrBuf -> Int -> StrBuf
foreign import sbWriteJsonStr :: StrBuf -> String -> StrBuf
foreign import sbWriteJsonStrArray :: StrBuf -> Array String -> StrBuf
foreign import sbWriteJsonIntArray :: StrBuf -> Array Int -> StrBuf
foreign import sbWriteTypeTable :: StrBuf -> TypeTableBuf -> StrBuf
foreign import sbReset :: StrBuf -> StrBuf
foreign import sbWriteLine :: StrBuf -> String -> StrBuf
foreign import sbWriteEscapedLine :: StrBuf -> String -> StrBuf
foreign import sbWriteIntLine :: StrBuf -> Int -> StrBuf
foreign import sbFinish :: StrBuf -> String
foreign import data ArrBuf :: Type -> Type
foreign import newArrBuf :: forall a. Int -> ArrBuf a
foreign import abPush :: forall a. ArrBuf a -> a -> ArrBuf a
foreign import abToArray :: forall a. ArrBuf a -> Array a
foreign import computeAncestors :: Array Int -> Array Int -> Array Int -> Array Boolean
foreign import writeOutputFileSync :: String -> String -> String -> String
foreign import startAsyncOutputWriter :: String -> Effect Int
foreign import enqueueOutputFile :: Int -> String -> String -> String
foreign import flushAsyncOutputWriter :: forall a. a -> Effect WriteResult
foreign import writeColdCache :: String -> String -> Array String -> Array String -> Array String -> Array String -> Effect WriteResult
foreign import printCompiledSummary :: String -> Boolean -> Array String -> Effect Unit
foreign import buildDagPlan :: Array String -> Array String -> DagPlan
foreign import runDag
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
foreign import data LineBuf :: Type
foreign import mkLineBuf :: String -> LineBuf
foreign import lineBufLen :: LineBuf -> Int
foreign import lineBufAt :: Int -> LineBuf -> String
foreign import splitLines :: String -> Array String
foreign import escapeLine :: String -> String
foreign import unescapeLine :: String -> String
foreign import sha256Hex :: String -> String
foreign import stringToCodePoints :: String -> Array Int
foreign import codePointAt :: Int -> Array Int -> Int
foreign import codePointsToString :: Array Int -> String
foreign import sliceCodePoints :: Int -> Int -> Array Int -> String
foreign import data NativeCodePoints :: Type
foreign import newNativeCodePoints :: String -> NativeCodePoints
foreign import nativeCodePointsArray :: NativeCodePoints -> Array Int
foreign import nativeCodePointsSlice :: NativeCodePoints -> Int -> Int -> String
foreign import isUnicodeLower :: Int -> Boolean
foreign import isUnicodeUpper :: Int -> Boolean
foreign import isUnicodeOp :: Int -> Boolean
foreign import parMap :: forall a b. (a -> b) -> Array a -> Array b
foreign import topoSort :: Array String -> Array Int -> Array String -> Array Int
foreign import expandGlobs :: Array String -> Effect (Array String)
foreign import finishProfile :: Effect Unit

parseNumber :: String -> Maybe Number
parseNumber s =
  let res = parseNumberImpl s
  in if res.ok then Just res.value else Nothing

parseHexInt :: String -> Maybe Int
parseHexInt s =
  let res = parseHexIntImpl s
  in if res.ok then Just res.value else Nothing
