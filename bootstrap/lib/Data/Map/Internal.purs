module Data.Map.Internal
  ( Map
  , Tree(..)
  , empty
  , insert
  , delete
  , lookup
  , member
  , union
  , values
  , keys
  , size
  , filterKeys
  , toUnfoldable
  ) where

import Prelude

import Data.Foldable (foldl)
import Data.Maybe (Maybe(..))
import Data.PrimArray as PA
import Data.Tuple (Tuple(..))

-- | Pure AVL balanced binary search tree (zero FFI).
-- | Wrapped in `newtype Map` so polymorphic `Map k v` passes in O(1) without tree reboxing.
newtype Map k v = Map (Tree k v)

data Tree k v
  = Leaf
  | Node Int k v (Tree k v) (Tree k v)

empty :: forall k v. Map k v
empty = Map Leaf

height :: forall k v. Tree k v -> Int
height = case _ of
  Leaf -> 0
  Node h _ _ _ _ -> h

mkNode :: forall k v. k -> v -> Tree k v -> Tree k v -> Tree k v
mkNode k v l r = Node (1 + max (height l) (height r)) k v l r

balance :: forall k v. k -> v -> Tree k v -> Tree k v -> Tree k v
balance k v l r =
  let bf = height l - height r
  in
    if bf > 1 then
      case l of
        Node _ lk lv ll lr ->
          if height ll >= height lr then
            mkNode lk lv ll (mkNode k v lr r)
          else
            case lr of
              Node _ lrk lrv lrl lrr ->
                mkNode lrk lrv (mkNode lk lv ll lrl) (mkNode k v lrr r)
              Leaf -> mkNode k v l r
        Leaf -> mkNode k v l r
    else if bf < -1 then
      case r of
        Node _ rk rv rl rr ->
          if height rr >= height rl then
            mkNode rk rv (mkNode k v l rl) rr
          else
            case rl of
              Node _ rlk rlv rll rlr ->
                mkNode rlk rlv (mkNode k v l rll) (mkNode rk rv rlr rr)
              Leaf -> mkNode k v l r
        Leaf -> mkNode k v l r
    else
      mkNode k v l r

insertTree :: forall k v. Ord k => k -> v -> Tree k v -> Tree k v
insertTree k v = case _ of
  Leaf -> Node 1 k v Leaf Leaf
  Node _ nk nv l r -> case compare k nk of
    LT -> balance nk nv (insertTree k v l) r
    GT -> balance nk nv l (insertTree k v r)
    EQ -> mkNode k v l r

insert :: forall k v. Ord k => k -> v -> Map k v -> Map k v
insert k v (Map t) = Map (insertTree k v t)

lookupTree :: forall k v. Ord k => k -> Tree k v -> Maybe v
lookupTree k = case _ of
  Leaf -> Nothing
  Node _ nk nv l r -> case compare k nk of
    LT -> lookupTree k l
    GT -> lookupTree k r
    EQ -> Just nv

lookup :: forall k v. Ord k => k -> Map k v -> Maybe v
lookup k (Map t) = lookupTree k t

member :: forall k v. Ord k => k -> Map k v -> Boolean
member k m = case lookup k m of
  Nothing -> false
  Just _ -> true

deleteMin :: forall k v. Tree k v -> Maybe { key :: k, val :: v, rest :: Tree k v }
deleteMin = case _ of
  Leaf -> Nothing
  Node _ k v Leaf r -> Just { key: k, val: v, rest: r }
  Node _ k v l r -> case deleteMin l of
    Nothing -> Just { key: k, val: v, rest: r }
    Just res -> Just { key: res.key, val: res.val, rest: balance k v res.rest r }

deleteTree :: forall k v. Ord k => k -> Tree k v -> Tree k v
deleteTree k = case _ of
  Leaf -> Leaf
  Node _ nk nv l r -> case compare k nk of
    LT -> balance nk nv (deleteTree k l) r
    GT -> balance nk nv l (deleteTree k r)
    EQ -> case r of
      Leaf -> l
      _ -> case deleteMin r of
        Nothing -> l
        Just m -> balance m.key m.val l m.rest

delete :: forall k v. Ord k => k -> Map k v -> Map k v
delete k (Map t) = Map (deleteTree k t)

-- | Left-biased union matching PureScript `Data.Map.union`.
union :: forall k v. Ord k => Map k v -> Map k v -> Map k v
union (Map left) right = go left right
  where
  go t acc = case t of
    Leaf -> acc
    Node _ k v l r -> go r (insert k v (go l acc))

-- | O(N) chunked array builder to avoid O(N^2) `PA.snoc` copies on large maps.
data ChunkList a
  = CNil
  | CCons (Array a) (ChunkList a)

data ChunkAcc a = ChunkAcc (ChunkList a) (Array a)

pushChunk :: forall a. ChunkAcc a -> a -> ChunkAcc a
pushChunk (ChunkAcc cs cur) x =
  if PA.length cur >= 64 then ChunkAcc (CCons cur cs) [ x ]
  else ChunkAcc cs (PA.snoc cur x)

finishChunks :: forall a. ChunkAcc a -> Array a
finishChunks (ChunkAcc cs cur) =
  let
    revChunks list acc = case list of
      CNil -> acc
      CCons c rest -> revChunks rest (PA.cons c acc)
    ordered = revChunks (CCons cur cs) []
  in
    foldl PA.appendArray [] ordered

values :: forall k v. Map k v -> Array v
values (Map m) = finishChunks (go m (ChunkAcc CNil []))
  where
  go t acc = case t of
    Leaf -> acc
    Node _ _ v l r -> go r (pushChunk (go l acc) v)

keys :: forall k v. Map k v -> Array k
keys (Map m) = finishChunks (go m (ChunkAcc CNil []))
  where
  go t acc = case t of
    Leaf -> acc
    Node _ k _ l r -> go r (pushChunk (go l acc) k)

toUnfoldable :: forall k v. Map k v -> Array (Tuple k v)
toUnfoldable (Map m) = finishChunks (go m (ChunkAcc CNil []))
  where
  go t acc = case t of
    Leaf -> acc
    Node _ k v l r -> go r (pushChunk (go l acc) (Tuple k v))

size :: forall k v. Map k v -> Int
size (Map m) = go m
  where
  go = case _ of
    Leaf -> 0
    Node _ _ _ l r -> 1 + go l + go r

filterKeys :: forall k v. Ord k => (k -> Boolean) -> Map k v -> Map k v
filterKeys p (Map m) = go m empty
  where
  go t acc = case t of
    Leaf -> acc
    Node _ k v l r ->
      let acc1 = go l acc
      in go r (if p k then insert k v acc1 else acc1)
