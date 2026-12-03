module Data.Maybe
  ( Maybe(..)
  ) where

import Prelude

data Maybe a
  = Nothing
  | Just a

derive instance Eq a => Eq (Maybe a)
derive instance Ord a => Ord (Maybe a)

instance functorMaybe :: Functor Maybe where
  map f = case _ of
    Nothing -> Nothing
    Just a -> Just (f a)

instance applicativeMaybe :: Applicative Maybe where
  pure = Just

instance bindMaybe :: Bind Maybe where
  bind ma f = case ma of
    Nothing -> Nothing
    Just a -> f a
