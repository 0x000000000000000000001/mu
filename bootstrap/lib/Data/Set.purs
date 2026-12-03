module Data.Set
  ( Set
  , empty
  , singleton
  , insert
  , delete
  , member
  , isEmpty
  , union
  , fromFoldable
  ) where

import Prelude

import Data.Foldable (class Foldable, foldl, foldr)
import Data.Map (Map)
import Data.Map as Map

newtype Set a = Set (Map a Unit)

instance foldableSet :: Foldable Set where
  foldl f init (Set m) = foldl f init (Map.keys m)
  foldr f init (Set m) = foldr f init (Map.keys m)

empty :: forall a. Set a
empty = Set Map.empty

singleton :: forall a. Ord a => a -> Set a
singleton a = Set (Map.insert a unit Map.empty)

insert :: forall a. Ord a => a -> Set a -> Set a
insert a (Set m) = Set (Map.insert a unit m)

delete :: forall a. Ord a => a -> Set a -> Set a
delete a (Set m) = Set (Map.delete a m)

member :: forall a. Ord a => a -> Set a -> Boolean
member a (Set m) = Map.member a m

isEmpty :: forall a. Set a -> Boolean
isEmpty s = foldl (\_ _ -> false) true s

union :: forall a. Ord a => Set a -> Set a -> Set a
union (Set a) (Set b) = Set (Map.union a b)

fromFoldable :: forall f a. Foldable f => Ord a => f a -> Set a
fromFoldable xs = foldl (\acc x -> insert x acc) empty xs
