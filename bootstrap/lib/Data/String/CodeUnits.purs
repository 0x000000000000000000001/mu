module Data.String.CodeUnits
  ( toCharArray
  , fromCharArray
  , singleton
  , length
  , charAt
  , slice
  , take
  , drop
  ) where

import Prelude

import Data.Maybe (Maybe(..))

foreign import toCharArray :: String -> Array Char
foreign import fromCharArray :: Array Char -> String
foreign import singleton :: Char -> String
foreign import length :: String -> Int
foreign import unsafeCharAt :: Int -> String -> Char
foreign import slice :: Int -> Int -> String -> String

charAt :: Int -> String -> Maybe Char
charAt i s =
  if i < 0 || i >= length s then Nothing
  else Just (unsafeCharAt i s)

take :: Int -> String -> String
take n s =
  let len = length s
  in if n <= 0 then "" else if n >= len then s else slice 0 n s

drop :: Int -> String -> String
drop n s =
  let len = length s
  in if n <= 0 then s else if n >= len then "" else slice n len s
