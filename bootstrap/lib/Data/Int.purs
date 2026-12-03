module Data.Int
  ( Radix
  , hexadecimal
  , toStringAs
  , fromString
  ) where

import Data.Maybe (Maybe(..))

newtype Radix = Radix Int

hexadecimal :: Radix
hexadecimal = Radix 16

foreign import toStringAsImpl :: Int -> Int -> String
foreign import fromStringImpl :: String -> { ok :: Boolean, value :: Int }

toStringAs :: Radix -> Int -> String
toStringAs (Radix r) n = toStringAsImpl r n

fromString :: String -> Maybe Int
fromString s =
  let res = fromStringImpl s
  in if res.ok then Just res.value else Nothing
