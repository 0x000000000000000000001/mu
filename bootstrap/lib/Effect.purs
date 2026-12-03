module Effect
  ( Effect
  ) where

import Prelude

foreign import data Effect :: Type -> Type
foreign import pureE :: forall a. a -> Effect a
foreign import bindE :: forall a b. Effect a -> (a -> Effect b) -> Effect b

instance functorEffect :: Functor Effect where
  map f ma = bindE ma (\a -> pureE (f a))

instance applicativeEffect :: Applicative Effect where
  pure = pureE

instance bindEffect :: Bind Effect where
  bind = bindE
