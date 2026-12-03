module Data.Semiring
  ( class Semiring
  , add
  , mul
  , (+)
  , (*)
  ) where

foreign import intAdd :: Int -> Int -> Int
foreign import intMul :: Int -> Int -> Int

class Semiring a where
  add :: a -> a -> a
  mul :: a -> a -> a

infixl 6 add as +
infixl 7 mul as *

instance semiringInt :: Semiring Int where
  add = intAdd
  mul = intMul
