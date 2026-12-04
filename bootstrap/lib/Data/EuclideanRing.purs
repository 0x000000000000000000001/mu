module Data.EuclideanRing
  ( class EuclideanRing
  , div
  , (/)
  ) where

import Data.Ring (class Ring)

foreign import intDiv :: Int -> Int -> Int
foreign import numDiv :: Number -> Number -> Number

class Ring a <= EuclideanRing a where
  div :: a -> a -> a

infixl 7 div as /

instance euclideanRingInt :: EuclideanRing Int where
  div = intDiv

instance euclideanRingNumber :: EuclideanRing Number where
  div = numDiv
