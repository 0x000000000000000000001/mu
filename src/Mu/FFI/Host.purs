module Mu.FFI.Host
  ( ReadResult
  , WriteResult
  , argv
  , readTextFile
  , writeTextFile
  , mkdirAll
  , printLine
  , printErrLine
  , exitCode
  ) where

import Prelude

import Effect (Effect)

type ReadResult =
  { ok :: Boolean
  , value :: String
  , error :: String
  }

type WriteResult =
  { ok :: Boolean
  , error :: String
  }

foreign import argv :: Effect (Array String)
foreign import readTextFile :: String -> Effect ReadResult
foreign import writeTextFile :: String -> String -> Effect WriteResult
foreign import mkdirAll :: String -> Effect WriteResult
foreign import printLine :: String -> Effect Unit
foreign import printErrLine :: String -> Effect Unit
foreign import exitCode :: Int -> Effect Unit
