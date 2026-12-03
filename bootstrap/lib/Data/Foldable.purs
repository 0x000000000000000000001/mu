module Data.Foldable
  ( class Foldable
  , foldl
  , foldr
  , intercalate
  ) where

import Prelude

import Data.PrimArray as PA

class Foldable f where
  foldl :: forall a b. (b -> a -> b) -> b -> f a -> b
  foldr :: forall a b. (a -> b -> b) -> b -> f a -> b

instance foldableArray :: Foldable Array where
  foldl f init xs =
    let
      len = PA.length xs
      go i acc =
        if i == len then acc
        else go (i + 1) (f acc (PA.unsafeIndex xs i))
    in
      go 0 init

  foldr f init xs =
    let
      go i acc =
        if i < 0 then acc
        else go (i - 1) (f (PA.unsafeIndex xs i) acc)
    in
      go (PA.length xs - 1) init

intercalate :: forall f. Foldable f => String -> f String -> String
intercalate sep xs =
  let
    res =
      foldl
        (\acc s ->
          if acc.first then { first: false, str: s }
          else { first: false, str: acc.str <> sep <> s }
        )
        { first: true, str: "" }
        xs
  in
    res.str
