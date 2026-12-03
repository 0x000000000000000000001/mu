module Control.Applicative
  ( class Applicative
  , pure
  ) where

import Data.Functor (class Functor)

class Functor f <= Applicative f where
  pure :: forall a. a -> f a
