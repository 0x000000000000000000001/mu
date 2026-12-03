module Control.Bind
  ( class Bind
  , bind
  , discard
  ) where

import Data.Functor (class Functor)
import Data.Unit (Unit)

class Functor m <= Bind m where
  bind :: forall a b. m a -> (a -> m b) -> m b

discard :: forall m b. Bind m => m Unit -> (Unit -> m b) -> m b
discard ma f = bind ma f
