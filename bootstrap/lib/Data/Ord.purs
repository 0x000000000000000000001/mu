module Data.Ord
  ( class Ord
  , compare
  , lessThan
  , lessThanOrEq
  , greaterThan
  , greaterThanOrEq
  , min
  , max
  , (<)
  , (<=)
  , (>)
  , (>=)
  ) where

import Data.Eq (class Eq, (==))
import Data.Ordering (Ordering(..))
import Data.PrimArray as PA
import Data.Semiring ((+))
import Data.Unit (Unit)

foreign import cmpIntImpl :: Int -> Int -> Int
foreign import cmpNumberImpl :: Number -> Number -> Int
foreign import cmpStringImpl :: String -> String -> Int
foreign import cmpCharImpl :: Char -> Char -> Int

toOrdering :: Int -> Ordering
toOrdering n = case n of
  -1 -> LT
  0 -> EQ
  _ -> GT

class Eq a <= Ord a where
  compare :: a -> a -> Ordering

lessThan :: forall a. Ord a => a -> a -> Boolean
lessThan a b = case compare a b of
  LT -> true
  _ -> false

lessThanOrEq :: forall a. Ord a => a -> a -> Boolean
lessThanOrEq a b = case compare a b of
  GT -> false
  _ -> true

greaterThan :: forall a. Ord a => a -> a -> Boolean
greaterThan a b = case compare a b of
  GT -> true
  _ -> false

greaterThanOrEq :: forall a. Ord a => a -> a -> Boolean
greaterThanOrEq a b = case compare a b of
  LT -> false
  _ -> true

min :: forall a. Ord a => a -> a -> a
min a b = case compare a b of
  GT -> b
  _ -> a

max :: forall a. Ord a => a -> a -> a
max a b = case compare a b of
  LT -> b
  _ -> a

infixl 4 lessThan as <
infixl 4 lessThanOrEq as <=
infixl 4 greaterThan as >
infixl 4 greaterThanOrEq as >=

instance ordBoolean :: Ord Boolean where
  compare a b = case a, b of
    false, true -> LT
    true, false -> GT
    _, _ -> EQ

instance ordInt :: Ord Int where
  compare a b = toOrdering (cmpIntImpl a b)

instance ordNumber :: Ord Number where
  compare a b = toOrdering (cmpNumberImpl a b)

instance ordString :: Ord String where
  compare a b = toOrdering (cmpStringImpl a b)

instance ordChar :: Ord Char where
  compare a b = toOrdering (cmpCharImpl a b)

instance ordUnit :: Ord Unit where
  compare _ _ = EQ

instance ordOrdering :: Ord Ordering where
  compare a b = case a, b of
    LT, LT -> EQ
    LT, _ -> LT
    _, LT -> GT
    EQ, EQ -> EQ
    EQ, _ -> LT
    _, EQ -> GT
    GT, GT -> EQ

instance ordArray :: Ord a => Ord (Array a) where
  compare xs ys =
    let
      lx = PA.length xs
      ly = PA.length ys
      lim = min lx ly
      go i =
        if i == lim then compare lx ly
        else case compare (PA.unsafeIndex xs i) (PA.unsafeIndex ys i) of
          EQ -> go (i + 1)
          other -> other
    in
      go 0
