module Prelude
  ( module Data.Unit
  , module Data.Ordering
  , module Data.HeytingAlgebra
  , module Data.Semiring
  , module Data.Ring
  , module Data.EuclideanRing
  , module Data.Eq
  , module Data.Ord
  , module Data.Show
  , module Data.Semigroup
  , module Data.Functor
  , module Control.Applicative
  , module Control.Bind
  , otherwise
  , const
  , identity
  , applyFn
  , ($)
  ) where

import Control.Applicative (class Applicative, pure)
import Control.Bind (class Bind, bind, discard)
import Data.Eq (class Eq, eq, notEq, (==), (/=))
import Data.Functor (class Functor, map)
import Data.HeytingAlgebra (class HeytingAlgebra, conj, disj, not, (&&), (||))
import Data.Ord (class Ord, compare, greaterThan, greaterThanOrEq, lessThan, lessThanOrEq, max, min, (<), (<=), (>), (>=))
import Data.Ordering (Ordering(..))
import Data.Ring (class Ring, sub, (-))
import Data.EuclideanRing (class EuclideanRing, div, (/))
import Data.Semigroup (class Semigroup, append, (<>))
import Data.Semiring (class Semiring, add, mul, (+), (*))
import Data.Show (class Show, show)
import Data.Unit (Unit, unit)

otherwise :: Boolean
otherwise = true

const :: forall a b. a -> b -> a
const a _ = a

identity :: forall a. a -> a
identity a = a

applyFn :: forall a b. (a -> b) -> a -> b
applyFn f x = f x

infixr 0 applyFn as $
