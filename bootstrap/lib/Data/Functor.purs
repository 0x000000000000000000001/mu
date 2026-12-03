module Data.Functor
  ( class Functor
  , map
  ) where

import Data.Eq ((==))
import Data.PrimArray as PA
import Data.Semiring ((+))

class Functor f where
  map :: forall a b. (a -> b) -> f a -> f b

instance functorArray :: Functor Array where
  map f xs =
    let
      len = PA.length xs
      go i acc =
        if i == len then acc
        else go (i + 1) (PA.snoc acc (f (PA.unsafeIndex xs i)))
    in
      go 0 []
