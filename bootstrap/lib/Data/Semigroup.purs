module Data.Semigroup
  ( class Semigroup
  , append
  , (<>)
  ) where

import Data.PrimArray as PA

foreign import concatString :: String -> String -> String

class Semigroup a where
  append :: a -> a -> a

infixr 5 append as <>

instance semigroupString :: Semigroup String where
  append = concatString

instance semigroupArray :: Semigroup (Array a) where
  append = PA.appendArray
