module Mu.FFI.Host
  ( ReadResult
  , ReadFileItem
  , StatItem
  , WriteResult
  , WriteOutputItem
  , WriteFileItem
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
  , ttSeq
  , ttEntriesJson
  , LineBuf
  , mkLineBuf
  , lineBufLen
  , lineBufAt
  , escapeLine
  , unescapeLine
  , sha256Hex
  , stringToCodePoints
  , codePointAt
  , codePointsToString
  , sliceCodePoints
  , isUnicodeLower
  , isUnicodeUpper
  , isUnicodeOp
  , parMap
  , expandGlobs
  , finishProfile
  ) where

import Prelude

import Data.Maybe (Maybe(..))
import Effect (Effect)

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
foreign import ttSeq :: TypeTableBuf -> Int -> TypeTableBuf
foreign import ttEntriesJson :: TypeTableBuf -> String
foreign import data LineBuf :: Type
foreign import mkLineBuf :: String -> LineBuf
foreign import lineBufLen :: LineBuf -> Int
foreign import lineBufAt :: Int -> LineBuf -> String
foreign import escapeLine :: String -> String
foreign import unescapeLine :: String -> String
foreign import sha256Hex :: String -> String
foreign import stringToCodePoints :: String -> Array Int
foreign import codePointAt :: Int -> Array Int -> Int
foreign import codePointsToString :: Array Int -> String
foreign import sliceCodePoints :: Int -> Int -> Array Int -> String
foreign import isUnicodeLower :: Int -> Boolean
foreign import isUnicodeUpper :: Int -> Boolean
foreign import isUnicodeOp :: Int -> Boolean
foreign import parMap :: forall a b. (a -> b) -> Array a -> Array b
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
