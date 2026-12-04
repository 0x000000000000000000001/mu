module Data.Ring
  ( class Ring
  , sub
  , (-)
  ) where

import Data.Semiring (class Semiring)

foreign import intSub :: Int -> Int -> Int
foreign import numSub :: Number -> Number -> Number

class Semiring a <= Ring a where
  sub :: a -> a -> a

infixl 6 sub as -

instance ringInt :: Ring Int where
  sub = intSub

instance ringNumber :: Ring Number where
  sub = numSub
