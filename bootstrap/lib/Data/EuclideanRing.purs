module Data.EuclideanRing
  ( class EuclideanRing
  , div
  , (/)
  ) where

import Data.Ring (class Ring)

foreign import intDiv :: Int -> Int -> Int

class Ring a <= EuclideanRing a where
  div :: a -> a -> a

infixl 7 div as /

instance euclideanRingInt :: EuclideanRing Int where
  div = intDiv
