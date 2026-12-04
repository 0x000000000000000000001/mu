module Data.Array
  ( length
  , index
  , snoc
  , cons
  , uncons
  , unsnoc
  , head
  , last
  , null
  , drop
  , take
  , slice
  , zip
  , zipWith
  , elem
  , any
  , all
  , find
  , filter
  , mapMaybe
  , concatMap
  , concat
  , mapWithIndex
  , replicate
  , reverse
  , fromFoldable
  , foldl
  , foldr
  ) where

import Prelude

import Data.Foldable (class Foldable)
import Data.Foldable as Foldable
import Data.Maybe (Maybe(..))
import Data.PrimArray as PA
import Data.Tuple (Tuple(..))

length :: forall a. Array a -> Int
length = PA.length

index :: forall a. Array a -> Int -> Maybe a
index xs i =
  if i >= 0 && i < PA.length xs then Just (PA.unsafeIndex xs i)
  else Nothing

snoc :: forall a. Array a -> a -> Array a
snoc = PA.snoc

cons :: forall a. a -> Array a -> Array a
cons = PA.cons

uncons :: forall a. Array a -> Maybe { head :: a, tail :: Array a }
uncons xs =
  let len = PA.length xs
  in
    if len == 0 then Nothing
    else Just { head: PA.unsafeIndex xs 0, tail: PA.slice 1 len xs }

unsnoc :: forall a. Array a -> Maybe { init :: Array a, last :: a }
unsnoc xs =
  let len = PA.length xs
  in
    if len == 0 then Nothing
    else Just { init: PA.slice 0 (len - 1) xs, last: PA.unsafeIndex xs (len - 1) }

head :: forall a. Array a -> Maybe a
head xs = index xs 0

last :: forall a. Array a -> Maybe a
last xs = index xs (PA.length xs - 1)

null :: forall a. Array a -> Boolean
null xs = PA.length xs == 0

drop :: forall a. Int -> Array a -> Array a
drop n xs = PA.slice n (PA.length xs) xs

take :: forall a. Int -> Array a -> Array a
take n xs = PA.slice 0 n xs

slice :: forall a. Int -> Int -> Array a -> Array a
slice = PA.slice

reverse :: forall a. Array a -> Array a
reverse xs = go (PA.length xs - 1) []
  where
  go i acc =
    if i < 0 then acc
    else go (i - 1) (PA.snoc acc (PA.unsafeIndex xs i))

zip :: forall a b. Array a -> Array b -> Array (Tuple a b)
zip xs ys = zipWith Tuple xs ys

zipWith :: forall a b c. (a -> b -> c) -> Array a -> Array b -> Array c
zipWith f xs ys =
  let
    lim = min (PA.length xs) (PA.length ys)
    go i acc =
      if i == lim then acc
      else go (i + 1) (PA.snoc acc (f (PA.unsafeIndex xs i) (PA.unsafeIndex ys i)))
  in
    go 0 []

elem :: forall a. Eq a => a -> Array a -> Boolean
elem x xs = any (\y -> x == y) xs

any :: forall a. (a -> Boolean) -> Array a -> Boolean
any p xs =
  let
    len = PA.length xs
    go i =
      if i == len then false
      else if p (PA.unsafeIndex xs i) then true
      else go (i + 1)
  in
    go 0

all :: forall a. (a -> Boolean) -> Array a -> Boolean
all p xs =
  let
    len = PA.length xs
    go i =
      if i == len then true
      else if p (PA.unsafeIndex xs i) then go (i + 1)
      else false
  in
    go 0

find :: forall a. (a -> Boolean) -> Array a -> Maybe a
find p xs =
  let
    len = PA.length xs
    go i =
      if i == len then Nothing
      else
        let v = PA.unsafeIndex xs i
        in if p v then Just v else go (i + 1)
  in
    go 0

filter :: forall a. (a -> Boolean) -> Array a -> Array a
filter p xs =
  foldl (\acc x -> if p x then PA.snoc acc x else acc) [] xs

mapMaybe :: forall a b. (a -> Maybe b) -> Array a -> Array b
mapMaybe f xs =
  foldl
    (\acc x -> case f x of
      Nothing -> acc
      Just y -> PA.snoc acc y
    )
    []
    xs

concatMap :: forall a b. (a -> Array b) -> Array a -> Array b
concatMap f xs =
  foldl (\acc x -> PA.appendArray acc (f x)) [] xs

concat :: forall a. Array (Array a) -> Array a
concat xss =
  foldl (\acc xs -> PA.appendArray acc xs) [] xss

mapWithIndex :: forall a b. (Int -> a -> b) -> Array a -> Array b
mapWithIndex f xs =
  let
    len = PA.length xs
    go i acc =
      if i == len then acc
      else go (i + 1) (PA.snoc acc (f i (PA.unsafeIndex xs i)))
  in
    go 0 []

replicate :: forall a. Int -> a -> Array a
replicate n x = go 0 []
  where
  go i acc = if i >= n then acc else go (i + 1) (PA.snoc acc x)

fromFoldable :: forall f a. Foldable f => f a -> Array a
fromFoldable xs = Foldable.foldl (\acc x -> PA.snoc acc x) [] xs

foldl :: forall a b. (b -> a -> b) -> b -> Array a -> b
foldl f z xs =
  let
    n = PA.length xs
    go i acc =
      if i >= n then acc
      else go (i + 1) (f acc (PA.unsafeIndex xs i))
  in
    go 0 z

foldr :: forall a b. (a -> b -> b) -> b -> Array a -> b
foldr f z xs =
  let
    go i acc =
      if i < 0 then acc
      else go (i - 1) (f (PA.unsafeIndex xs i) acc)
  in
    go (PA.length xs - 1) z
