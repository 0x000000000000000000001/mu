module Data.Either
  ( Either(..)
  ) where

import Prelude

data Either a b
  = Left a
  | Right b

derive instance (Eq a, Eq b) => Eq (Either a b)
derive instance (Ord a, Ord b) => Ord (Either a b)

instance functorEither :: Functor (Either e) where
  map f = case _ of
    Left e -> Left e
    Right a -> Right (f a)

instance applicativeEither :: Applicative (Either e) where
  pure = Right

instance bindEither :: Bind (Either e) where
  bind ea f = case ea of
    Left e -> Left e
    Right a -> f a
