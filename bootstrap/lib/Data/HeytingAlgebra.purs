module Data.HeytingAlgebra
  ( class HeytingAlgebra
  , conj
  , disj
  , not
  , (&&)
  , (||)
  ) where

class HeytingAlgebra a where
  conj :: a -> a -> a
  disj :: a -> a -> a
  not :: a -> a

infixr 3 conj as &&
infixr 2 disj as ||

instance heytingAlgebraBoolean :: HeytingAlgebra Boolean where
  conj a b = if a then b else false
  disj a b = if a then true else b
  not a = if a then false else true
