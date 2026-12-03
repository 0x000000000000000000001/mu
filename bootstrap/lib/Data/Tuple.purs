module Data.Tuple
  ( Tuple(..)
  ) where

import Prelude

data Tuple a b = Tuple a b

derive instance (Eq a, Eq b) => Eq (Tuple a b)
derive instance (Ord a, Ord b) => Ord (Tuple a b)

instance functorTuple :: Functor (Tuple a) where
  map f (Tuple a b) = Tuple a (f b)
