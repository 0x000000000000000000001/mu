module Data.Eq
  ( class Eq
  , eq
  , notEq
  , (==)
  , (/=)
  ) where

import Data.HeytingAlgebra (not, (&&))
import Data.Ordering (Ordering(..))
import Data.PrimArray as PA
import Data.Semiring ((+))
import Data.Unit (Unit)

foreign import eqIntImpl :: Int -> Int -> Boolean
foreign import eqNumberImpl :: Number -> Number -> Boolean
foreign import eqStringImpl :: String -> String -> Boolean
foreign import eqCharImpl :: Char -> Char -> Boolean

class Eq a where
  eq :: a -> a -> Boolean

notEq :: forall a. Eq a => a -> a -> Boolean
notEq x y = not (eq x y)

infix 4 eq as ==
infix 4 notEq as /=

instance eqBoolean :: Eq Boolean where
  eq a b = if a then b else not b

instance eqInt :: Eq Int where
  eq = eqIntImpl

instance eqNumber :: Eq Number where
  eq = eqNumberImpl

instance eqString :: Eq String where
  eq = eqStringImpl

instance eqChar :: Eq Char where
  eq = eqCharImpl

instance eqUnit :: Eq Unit where
  eq _ _ = true

instance eqOrdering :: Eq Ordering where
  eq a b = case a, b of
    LT, LT -> true
    EQ, EQ -> true
    GT, GT -> true
    _, _ -> false

instance eqArray :: Eq a => Eq (Array a) where
  eq xs ys =
    let
      lx = PA.length xs
      ly = PA.length ys
      go i =
        if eqIntImpl i lx then true
        else if eq (PA.unsafeIndex xs i) (PA.unsafeIndex ys i) then go (i + 1)
        else false
    in
      if eqIntImpl lx ly then go 0 else false
