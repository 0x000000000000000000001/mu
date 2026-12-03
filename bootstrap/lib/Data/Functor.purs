module Data.Functor
  ( class Functor
  , map
  ) where

foreign import arrayMap :: forall a b. (a -> b) -> Array a -> Array b

class Functor f where
  map :: forall a b. (a -> b) -> f a -> f b

instance functorArray :: Functor Array where
  map = arrayMap
