module Mu.Type.Entailment
  ( GivenDict
  , ClassInstBucket
  , InstanceIndex
  , BindChunks
  , DictCache
  , emptyDictCache
  , emptyDictCacheWith
  , emptyDictCacheWithOpts
  , emptyDictCacheWithPrefix
  , finishDictCache
  , indexInstances
  , prependInstances
  , appendInstances
  , prepareExpandedGivens
  , solveConstraintCached
  , solveConstraintCachedExpanded
  , expandGivens
  , expandGivensWith
  , improveConstraints
  , isPrimMagicConstraint
  , sortFieldsByName
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl, foldr)
import Data.Int as Int
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.String.CodeUnits as SCU
import Data.Tuple (Tuple(..))
import Mu.CoreFn.Types (Bind(..), Binder(..), CaseAlternative(..), ConstructorType(..), CoreFnType(..), Expr(..), Literal(..), Meta(..), ModuleName, NewtypeCFInfo, Qualified(..), SourceSpan, emptyAnn, typedAnn)
import Mu.Pure (ChunkBuf, MuPerfOps, PtrMemo, StrInterner, emptyBuf, finishBuf, internStr, ptrMemoApply, purePerfOps, purePtrMemo, pushBuf)
import Mu.Pure as Pure
import Mu.Module.Interface (ClassFunDep, ClassInfo, InstanceInfo)
import Mu.Type.Types (TyConstraint, Subst, Ty(..), applySubst, emptySubst, freeRigidVars, hasFreeMeta, hasOuterFreeMeta, mkAdtApp, occursMeta, showConstraint, showTy, substRigid, substRigidConstraint, tyToCoreFnMemoWithSize, tyToCoreFnWith)
import Mu.Type.Unify (UnifyState, emptyUnifyState, freshMeta, unify)

type GivenDict =
  { constraint :: TyConstraint
  , expr :: Expr
  }

data BindChunks
  = BCNil
  | BCCons (Array Bind) BindChunks

type DictCache =
  { modName :: ModuleName
  , newtypes :: Map String (Array NewtypeCFInfo)
  , perf :: MuPerfOps
  , tyMemo :: PtrMemo
  , sizeMemo :: PtrMemo
  , keyMemo :: PtrMemo
  , keyIntern :: StrInterner
  , byKey :: Map String (Map String { ident :: String, cfTy :: CoreFnType })
  , binds :: ChunkBuf Bind
  , nextId :: Int
  , dictPrefix :: String
  , skipExprTypes :: Boolean
  }

emptyDictCache :: ModuleName -> Map String (Array NewtypeCFInfo) -> DictCache
emptyDictCache = emptyDictCacheWith purePerfOps

emptyDictCacheWith :: MuPerfOps -> ModuleName -> Map String (Array NewtypeCFInfo) -> DictCache
emptyDictCacheWith = emptyDictCacheWithOpts false

emptyDictCacheWithOpts :: Boolean -> MuPerfOps -> ModuleName -> Map String (Array NewtypeCFInfo) -> DictCache
emptyDictCacheWithOpts = emptyDictCacheWithPrefix "$dict_"

emptyDictCacheWithPrefix :: String -> Boolean -> MuPerfOps -> ModuleName -> Map String (Array NewtypeCFInfo) -> DictCache
emptyDictCacheWithPrefix dictPrefix skipExprTypes perf modName newtypes =
  { modName
  , newtypes
  , perf
  , tyMemo: if skipExprTypes then purePtrMemo else perf.newPtrMemo 256
  , sizeMemo: if skipExprTypes then purePtrMemo else perf.newPtrMemo 256
  , keyMemo: perf.newPtrMemo 64
  , keyIntern: perf.newStrInterner 32
  , byKey: Map.empty
  , binds: emptyBuf
  , nextId: 0
  , dictPrefix
  , skipExprTypes
  }

finishDictCache :: DictCache -> Array Bind
finishDictCache dc = finishBuf dc.binds

type ClassInstBucket =
  { byHead :: Map String (Array InstanceInfo)
  , wildcard :: Array InstanceInfo
  , byHead1 :: Map String (Array InstanceInfo)
  , wildcard1 :: Array InstanceInfo
  , chains :: Map String (Array InstanceInfo)
  }

emptyBucket :: ClassInstBucket
emptyBucket = { byHead: Map.empty, wildcard: [], byHead1: Map.empty, wildcard1: [], chains: Map.empty }

chainKey :: InstanceInfo -> String
chainKey inst = fqnKey inst.modName <> "#" <> show inst.chainId

sameInstanceChain :: InstanceInfo -> InstanceInfo -> Boolean
sameInstanceChain a b =
  a.chainId == b.chainId && a.modName == b.modName && a.classFqn == b.classFqn

precedesInChain :: InstanceInfo -> InstanceInfo -> Boolean
precedesInChain earlier later =
  sameInstanceChain earlier later && earlier.chainIndex < later.chainIndex

lookupEarlierInChain :: InstanceInfo -> ClassInstBucket -> Array InstanceInfo
lookupEarlierInChain inst b =
  if inst.chainIndex <= 0 then []
  else case Map.lookup (chainKey inst) b.chains of
    Nothing -> []
    Just members -> Array.filter (\u -> u.chainIndex < inst.chainIndex) members

allBucketInsts :: ClassInstBucket -> Array InstanceInfo
allBucketInsts b =
  b.wildcard <> Array.concat (Array.fromFoldable (Map.values b.byHead))

anyBucketInst :: (InstanceInfo -> Boolean) -> ClassInstBucket -> Boolean
anyBucketInst pred b =
  Array.any pred b.wildcard || Array.any (Array.any pred) (Array.fromFoldable (Map.values b.byHead))

type InstanceIndex = Map String ClassInstBucket

fqnKey :: Array String -> String
fqnKey = case _ of
  [ a ] -> a
  [ a, b ] -> a <> "." <> b
  [ a, b, c ] -> a <> "." <> b <> "." <> c
  [ a, b, c, d ] -> a <> "." <> b <> "." <> c <> "." <> d
  xs -> Pure.joinStrings "." xs

tyHeadKey :: Ty -> Maybe String
tyHeadKey = case _ of
  TInt -> Just "Prim.Int"
  TNumber -> Just "Prim.Number"
  TString -> Just "Prim.String"
  TBoolean -> Just "Prim.Boolean"
  TChar -> Just "Prim.Char"
  TUnit -> Just "Prim.Unit"
  TArray _ -> Just "Prim.Array"
  TFunc _ _ -> Just "Prim.Function"
  TRecord _ -> Just "Prim.Record"
  TRow _ _ -> Just "Prim.Row"
  TAdt fqn _ -> Just (fqnKey fqn)
  TApp (TAdt fqn _) _ -> Just (fqnKey fqn)
  _ -> Nothing

instArgHeadKey :: Int -> InstanceInfo -> Maybe String
instArgHeadKey idx inst = case Array.index inst.args idx of
  Nothing -> Nothing
  Just t -> tyHeadKey t

snocBucket :: ClassInstBucket -> InstanceInfo -> ClassInstBucket
snocBucket b inst =
  let
    b1 = case instArgHeadKey 0 inst of
      Nothing ->
        b { wildcard = Array.snoc b.wildcard inst }
      Just hk ->
        let
          existing = case Map.lookup hk b.byHead of
            Just xs -> xs
            Nothing -> []
        in
          b { byHead = Map.insert hk (Array.snoc existing inst) b.byHead }
  in
    if Array.length inst.args < 2 then
      b1
    else
      case instArgHeadKey 1 inst of
        Nothing ->
          b1 { wildcard1 = Array.snoc b1.wildcard1 inst }
        Just hk1 ->
          let
            existing1 = case Map.lookup hk1 b1.byHead1 of
              Just xs -> xs
              Nothing -> []
          in
            b1 { byHead1 = Map.insert hk1 (Array.snoc existing1 inst) b1.byHead1 }

type BucketBuf =
  { byHead :: Map String (ChunkBuf InstanceInfo)
  , wildcard :: ChunkBuf InstanceInfo
  , byHead1 :: Map String (ChunkBuf InstanceInfo)
  , wildcard1 :: ChunkBuf InstanceInfo
  , chains :: Map String (ChunkBuf InstanceInfo)
  }

emptyBucketBuf :: BucketBuf
emptyBucketBuf =
  { byHead: Map.empty
  , wildcard: emptyBuf
  , byHead1: Map.empty
  , wildcard1: emptyBuf
  , chains: Map.empty
  }

pushBucketBuf :: Set String -> BucketBuf -> InstanceInfo -> BucketBuf
pushBucketBuf multiChains b inst =
  let
    b1 = case instArgHeadKey 0 inst of
      Nothing ->
        b { wildcard = pushBuf b.wildcard inst }
      Just hk ->
        let
          existing = case Map.lookup hk b.byHead of
            Just buf -> buf
            Nothing -> emptyBuf
        in
          b { byHead = Map.insert hk (pushBuf existing inst) b.byHead }
    b2 =
      if Array.length inst.args < 2 then
        b1
      else
        case instArgHeadKey 1 inst of
          Nothing ->
            b1 { wildcard1 = pushBuf b1.wildcard1 inst }
          Just hk1 ->
            let
              existing1 = case Map.lookup hk1 b1.byHead1 of
                Just buf -> buf
                Nothing -> emptyBuf
            in
              b1 { byHead1 = Map.insert hk1 (pushBuf existing1 inst) b1.byHead1 }
  in
    if Set.isEmpty multiChains then b2
    else
      let ck = chainKey inst
      in
        if Set.member ck multiChains then
          let
            existingC = case Map.lookup ck b2.chains of
              Just buf -> buf
              Nothing -> emptyBuf
          in
            b2 { chains = Map.insert ck (pushBuf existingC inst) b2.chains }
        else b2

sortByChainIndex :: Array InstanceInfo -> Array InstanceInfo
sortByChainIndex xs = foldl insertSorted [] xs
  where
  insertSorted acc x = go 0
    where
    len = Array.length acc
    go i =
      if i >= len then Array.snoc acc x
      else case Array.index acc i of
        Just y | x.chainIndex < y.chainIndex ->
          Array.slice 0 i acc <> [ x ] <> Array.slice i len acc
        _ -> go (i + 1)

mergeBufIntoBucket :: ClassInstBucket -> BucketBuf -> ClassInstBucket
mergeBufIntoBucket existing buf =
  let
    mergeMap base bm =
      if Map.size bm == 0 then base
      else
        foldl
          (\m (Tuple hk cbuf) ->
            let added = finishBuf cbuf
            in case Map.lookup hk m of
              Nothing -> Map.insert hk added m
              Just ys -> Map.insert hk (ys <> added) m
          )
          base
          (Map.toUnfoldable bm :: Array (Tuple String (ChunkBuf InstanceInfo)))

    appendWild ys cbuf =
      if cbuf.len == 0 then ys
      else if Array.null ys then finishBuf cbuf
      else ys <> finishBuf cbuf

    mergedChains =
      if Map.size buf.chains == 0 then existing.chains
      else
        foldl
          (\m (Tuple ck cbuf) ->
            let added = sortByChainIndex (finishBuf cbuf)
            in Map.insert ck added m
          )
          existing.chains
          (Map.toUnfoldable buf.chains :: Array (Tuple String (ChunkBuf InstanceInfo)))
  in
    { byHead: mergeMap existing.byHead buf.byHead
    , wildcard: appendWild existing.wildcard buf.wildcard
    , byHead1: mergeMap existing.byHead1 buf.byHead1
    , wildcard1: appendWild existing.wildcard1 buf.wildcard1
    , chains: mergedChains
    }

mergeBucketPrefix :: ClassInstBucket -> ClassInstBucket -> ClassInstBucket
mergeBucketPrefix localB globalB =
  let
    mergeMap lm gm =
      if Map.size lm == 0 then gm
      else
        foldl
          (\m (Tuple hk xs) -> case Map.lookup hk m of
            Nothing -> Map.insert hk xs m
            Just ys -> Map.insert hk (xs <> ys) m
          )
          gm
          (Map.toUnfoldable lm :: Array (Tuple String (Array InstanceInfo)))
  in
    { byHead: mergeMap localB.byHead globalB.byHead
    , wildcard: if Array.null localB.wildcard then globalB.wildcard else localB.wildcard <> globalB.wildcard
    , byHead1: mergeMap localB.byHead1 globalB.byHead1
    , wildcard1: if Array.null localB.wildcard1 then globalB.wildcard1 else localB.wildcard1 <> globalB.wildcard1
    , chains:
        if Map.size localB.chains == 0 then globalB.chains
        else if Map.size globalB.chains == 0 then localB.chains
        else Map.union localB.chains globalB.chains
    }

indexInstances :: Array InstanceInfo -> InstanceIndex
indexInstances = appendInstances Map.empty

appendInstances :: InstanceIndex -> Array InstanceInfo -> InstanceIndex
appendInstances idx insts
  | Array.null insts = idx
  | otherwise =
      let
        multiChains =
          foldl
            (\s inst -> if inst.chainIndex > 0 then Set.insert (chainKey inst) s else s)
            Set.empty
            insts
      in
        if Set.isEmpty multiChains && Array.length insts <= 2 then
          foldl
            (\m inst ->
              let
                k = fqnKey inst.classFqn
                existing = case Map.lookup k m of
                  Just b -> b
                  Nothing -> emptyBucket
              in
                Map.insert k (snocBucket existing inst) m
            )
            idx
            insts
        else
          let
            grouped =
              foldl
                (\m inst ->
                  let
                    k = fqnKey inst.classFqn
                    b = case Map.lookup k m of
                      Just cur -> cur
                      Nothing -> emptyBucketBuf
                  in
                    Map.insert k (pushBucketBuf multiChains b inst) m
                )
                Map.empty
                insts
          in
            foldl
              (\m (Tuple k buf) ->
                let
                  existing = case Map.lookup k m of
                    Just b -> b
                    Nothing -> emptyBucket
                in
                  Map.insert k (mergeBufIntoBucket existing buf) m
              )
              idx
              (Map.toUnfoldable grouped :: Array (Tuple String BucketBuf))

prependInstances :: Array InstanceInfo -> InstanceIndex -> InstanceIndex
prependInstances insts idx =
  let
    localGrouped = appendInstances Map.empty insts
  in
    foldl
      (\m (Tuple k localBucket) ->
        case Map.lookup k m of
          Nothing -> Map.insert k localBucket m
          Just existing -> Map.insert k (mergeBucketPrefix localBucket existing) m
      )
      idx
      (Map.toUnfoldable localGrouped :: Array (Tuple String ClassInstBucket))

lookupMatchingBuckets :: Array String -> Array Ty -> InstanceIndex -> Tuple (Array InstanceInfo) (Array InstanceInfo)
lookupMatchingBuckets fqn args idx = case Map.lookup (fqnKey fqn) idx of
  Nothing -> Tuple [] []
  Just b ->
    let
      fromArg0 = case Array.index args 0 of
        Just TAny -> Nothing
        Just a0 -> case tyHeadKey a0 of
          Just hk -> Just (lookupPair hk b.byHead b.wildcard)
          Nothing -> Just (Tuple b.wildcard [])
        Nothing -> Nothing
    in
      case fromArg0 of
        Just res -> res
        Nothing -> case Array.index args 1 of
          Just TAny -> Tuple (allBucketInsts b) []
          Just a1 -> case tyHeadKey a1 of
            Just hk1 -> lookupPair hk1 b.byHead1 b.wildcard1
            Nothing -> Tuple b.wildcard1 []
          Nothing -> Tuple (allBucketInsts b) []
  where
  lookupPair hk m wild = case Map.lookup hk m of
    Nothing -> Tuple wild []
    Just hs -> Tuple hs wild

lookupMatchingInstances :: Array String -> Array Ty -> InstanceIndex -> Array InstanceInfo
lookupMatchingInstances fqn args idx = case lookupMatchingBuckets fqn args idx of
  Tuple a b -> if Array.null b then a else if Array.null a then b else a <> b

lookupMatchingInBucketForFd :: Array Ty -> Array Int -> ClassInstBucket -> Array InstanceInfo
lookupMatchingInBucketForFd args lhsIdxs b =
  let
    try0 =
      if Array.elem 0 lhsIdxs then
        case Array.index args 0 of
          Just TAny -> Nothing
          Just a0 -> case tyHeadKey a0 of
            Just hk -> Just (lookupInMap hk b.byHead b.wildcard)
            Nothing -> Just b.wildcard
          Nothing -> Nothing
      else Nothing
  in
    case try0 of
      Just res -> res
      Nothing ->
        if Array.elem 1 lhsIdxs then
          case Array.index args 1 of
            Just TAny -> allBucketInsts b
            Just a1 -> case tyHeadKey a1 of
              Just hk1 -> lookupInMap hk1 b.byHead1 b.wildcard1
              Nothing -> b.wildcard1
            Nothing -> allBucketInsts b
        else allBucketInsts b
  where
  lookupInMap hk m wild = case Map.lookup hk m of
    Nothing -> wild
    Just hs -> if Array.null wild then hs else hs <> wild

lookupInstancesInBucketForFd :: Array Ty -> Array Int -> ClassInstBucket -> Array InstanceInfo
lookupInstancesInBucketForFd args lhsIdxs b =
  let
    try0 =
      if Array.elem 0 lhsIdxs then
        case Array.index args 0 of
          Just a0 -> case tyHeadKey a0 of
            Just hk -> Just (lookupInMap hk b.byHead b.wildcard)
            Nothing -> Nothing
          Nothing -> Nothing
      else Nothing
  in
    case try0 of
      Just res -> res
      Nothing ->
        if Array.elem 1 lhsIdxs then
          case Array.index args 1 of
            Just a1 -> case tyHeadKey a1 of
              Just hk1 -> lookupInMap hk1 b.byHead1 b.wildcard1
              Nothing -> allBucketInsts b
            Nothing -> allBucketInsts b
        else allBucketInsts b
  where
  lookupInMap hk m wild = case Map.lookup hk m of
    Nothing -> wild
    Just hs -> if Array.null wild then hs else hs <> wild

-- | Normalize a `Ty` using `subst` and `metaNames` so generalized metas become
-- | `TRigid` for uniform entailment matching against given dictionaries and instances.
-- | Sharing-preserving O(N): applies `subst` once at the root and avoids rebuilding
-- | unchanged subtrees so pointer-identity caches (`PtrMemo` in `tyCacheKey`) hit.
normalizeTy :: Subst -> Map Int String -> Ty -> Ty
normalizeTy subst metaNames ty0 =
  let
    ty1 = applySubst subst ty0
  in
    case goOpt ty1 of
      Nothing -> ty1
      Just ty' -> ty'
  where
  hasMetaNames = Map.size metaNames > 0

  go t = case goOpt t of
    Nothing -> t
    Just t' -> t'

  mapTyOpt xs = case xs of
    [] -> Nothing
    [ a ] -> case goOpt a of
      Nothing -> Nothing
      Just a' -> Just [ a' ]
    [ a, b ] -> case goOpt a, goOpt b of
      Nothing, Nothing -> Nothing
      Just a', Nothing -> Just [ a', b ]
      Nothing, Just b' -> Just [ a, b' ]
      Just a', Just b' -> Just [ a', b' ]
    _ ->
      let
        n = Array.length xs
        scan i =
          if i >= n then Nothing
          else case Array.index xs i of
            Nothing -> Nothing
            Just x -> case goOpt x of
              Nothing -> scan (i + 1)
              Just x' ->
                let
                  copyPrefix j buf =
                    if j >= i then buf
                    else case Array.index xs j of
                      Nothing -> buf
                      Just y -> copyPrefix (j + 1) (pushBuf buf y)
                  fillRest j buf =
                    if j >= n then finishBuf buf
                    else case Array.index xs j of
                      Nothing -> finishBuf buf
                      Just y -> fillRest (j + 1) (pushBuf buf (go y))
                in
                  Just (fillRest (i + 1) (pushBuf (copyPrefix 0 emptyBuf) x'))
      in
        scan 0

  mapFieldOpt xs = case xs of
    [] -> Nothing
    [ Tuple k v ] -> case goOpt v of
      Nothing -> Nothing
      Just v' -> Just [ Tuple k v' ]
    _ ->
      let
        n = Array.length xs
        scan i =
          if i >= n then Nothing
          else case Array.index xs i of
            Nothing -> Nothing
            Just (Tuple k v) -> case goOpt v of
              Nothing -> scan (i + 1)
              Just v' ->
                let
                  copyPrefix j buf =
                    if j >= i then buf
                    else case Array.index xs j of
                      Nothing -> buf
                      Just y -> copyPrefix (j + 1) (pushBuf buf y)
                  fillRest j buf =
                    if j >= n then finishBuf buf
                    else case Array.index xs j of
                      Nothing -> finishBuf buf
                      Just (Tuple k2 v2) -> fillRest (j + 1) (pushBuf buf (Tuple k2 (go v2)))
                in
                  Just (fillRest (i + 1) (pushBuf (copyPrefix 0 emptyBuf) (Tuple k v')))
      in
        scan 0

  goOpt :: Ty -> Maybe Ty
  goOpt = case _ of
    TMeta n ->
      if hasMetaNames then
        case Map.lookup n metaNames of
          Just name -> Just (TRigid name)
          Nothing -> Nothing
      else Nothing
    TRigid _ -> Nothing
    TInt -> Nothing
    TNumber -> Nothing
    TString -> Nothing
    TBoolean -> Nothing
    TChar -> Nothing
    TUnit -> Nothing
    TAny -> Nothing
    TArray e -> map TArray (goOpt e)
    TAdt fqn args -> map (mkAdtApp fqn) (mapTyOpt args)
    TApp c args ->
      let
        mc' = goOpt c
        mArgs' = mapTyOpt args
        c' = case mc' of
          Nothing -> c
          Just x -> x
      in
        case c' of
          TAdt fqn prefix ->
            let
              args' = case mArgs' of
                Nothing -> args
                Just x -> x
            in
              Just (mkAdtApp fqn (prefix <> args'))
          _ -> case mc', mArgs' of
            Nothing, Nothing -> Nothing
            _, _ ->
              let
                args' = case mArgs' of
                  Nothing -> args
                  Just x -> x
              in
                Just (TApp c' args')
    TFunc a b -> case goOpt a, goOpt b of
      Nothing, Nothing -> Nothing
      Just a', Nothing -> Just (TFunc a' b)
      Nothing, Just b' -> Just (TFunc a b')
      Just a', Just b' -> Just (TFunc a' b')
    TRecord r -> map TRecord (goOpt r)
    TRow fs tl ->
      let
        mFs' = mapFieldOpt fs
        mTl' = case tl of
          Nothing -> Nothing
          Just t -> map Just (goOpt t)
      in
        case mFs', mTl' of
          Nothing, Nothing -> Nothing
          Just fs', Nothing -> Just (TRow fs' tl)
          Nothing, Just tl' -> Just (TRow fs tl')
          Just fs', Just tl' -> Just (TRow fs' tl')
    TForall vs vis body -> map (TForall vs vis) (goOpt body)
    TConstrained cs body ->
      let
        mBody' = goOpt body
        csChanged = Array.any (\c -> case mapTyOpt c.args of
          Nothing -> false
          Just _ -> true) cs
      in
        if not csChanged then
          case mBody' of
            Nothing -> Nothing
            Just b' -> Just (TConstrained cs b')
        else
          let
            cs' = map (\c -> case mapTyOpt c.args of
              Nothing -> c
              Just as' -> c { args = as' }) cs
            b' = case mBody' of
              Nothing -> body
              Just x -> x
          in
            Just (TConstrained cs' b')

normalizeConstraint :: Subst -> Map Int String -> TyConstraint -> TyConstraint
normalizeConstraint subst metaNames c =
  c { args = map (normalizeTy subst metaNames) c.args }

-- | Expand a list of given dictionaries by transitively projecting all superclasses:
-- | `App (Accessor "<SuperName><idx>" dictExpr) (Var Prim.undefined)`.
expandGivens
  :: Map String (Array NewtypeCFInfo)
  -> SourceSpan
  -> Map String ClassInfo
  -> Array GivenDict
  -> Array GivenDict
expandGivens = expandGivensWith false

expandGivensWith
  :: Boolean
  -> Map String (Array NewtypeCFInfo)
  -> SourceSpan
  -> Map String ClassInfo
  -> Array GivenDict
  -> Array GivenDict
expandGivensWith skipTypes ntByLast span classMap initial =
  go 8 initial initial
  where
  go depth frontier acc =
    if depth <= 0 || Array.null frontier then acc
    else
      let
        next = Array.concatMap expandOne frontier
      in
        go (depth - 1) next (acc <> next)

  expandOne :: GivenDict -> Array GivenDict
  expandOne g = case Map.lookup (fqnKey g.constraint.classFqn) classMap of
    Nothing -> []
    Just cls ->
      let
        varMap = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip cls.typeVars g.constraint.args)
      in
        Array.mapWithIndex
          (\idx superC ->
            let
              instSuper = substRigidConstraint varMap superC
              superShort = case Array.last superC.classFqn of
                Just n -> n
                Nothing -> "Super"
              fieldName = superShort <> show idx
              projAnn =
                if skipTypes then
                  { sourceSpan: span, typ: Nothing, meta: Just IsSyntheticApp, usage: Nothing }
                else
                  let superCfTy = CFAdt instSuper.classFqn (map (tyToCoreFnWith ntByLast emptySubst Map.empty) instSuper.args)
                  in typedAnn span superCfTy (Just IsSyntheticApp)
              projExpr =
                App
                  projAnn
                  (Accessor (emptyAnn span) fieldName g.expr)
                  (Var (emptyAnn span) (Qualified (Just [ "Prim" ]) "undefined"))
            in
              { constraint: instSuper, expr: projExpr }
          )
          cls.superclasses

data SolveErr
  = SolveDepthExceeded TyConstraint
  | SolveNoInstance TyConstraint

formatSolveErr :: SourceSpan -> SolveErr -> String
formatSolveErr span = case _ of
  SolveDepthExceeded c -> spanPrefix span <> "instance resolution depth exceeded for " <> showConstraint emptySubst c
  SolveNoInstance c -> spanPrefix span <> "no type class instance found for " <> showConstraint emptySubst c

-- | Normalize and transitively expand given dictionaries once per scope so
-- | `solveConstraintCachedExpanded` avoids repeating superclass projection on every `TDictApp`.
prepareExpandedGivens
  :: Boolean
  -> Map String (Array NewtypeCFInfo)
  -> SourceSpan
  -> Subst
  -> Map Int String
  -> Map String ClassInfo
  -> Array GivenDict
  -> Array GivenDict
prepareExpandedGivens skipTypes ntByLast span subst metaNames classMap givens =
  if Array.null givens then []
  else expandGivensWith skipTypes ntByLast span classMap (map (\g -> g { constraint = normalizeConstraint subst metaNames g.constraint }) givens)

-- | Resolve a wanted type-class constraint into a CoreFn dictionary expression,
-- | hoisting and memoizing reusable ground dictionaries into `DictCache`.
solveConstraintCached
  :: SourceSpan
  -> Subst
  -> Map Int String
  -> Map String ClassInfo
  -> Array GivenDict
  -> InstanceIndex
  -> Set String
  -> TyConstraint
  -> DictCache
  -> Either String (Tuple Expr DictCache)
solveConstraintCached span subst metaNames classMap givens instances forbidNames wantedRaw cache0 =
  let
    expandedGivens = prepareExpandedGivens cache0.skipExprTypes cache0.newtypes span subst metaNames classMap givens
  in
    solveConstraintCachedExpanded span subst metaNames classMap expandedGivens instances forbidNames wantedRaw cache0

-- | Same as `solveConstraintCached`, accepting pre-normalized, pre-expanded given dictionaries.
solveConstraintCachedExpanded
  :: SourceSpan
  -> Subst
  -> Map Int String
  -> Map String ClassInfo
  -> Array GivenDict
  -> InstanceIndex
  -> Set String
  -> TyConstraint
  -> DictCache
  -> Either String (Tuple Expr DictCache)
solveConstraintCachedExpanded span subst metaNames classMap expandedGivens instances forbidNames wantedRaw cache0 =
  let
    wanted = normalizeConstraint subst metaNames wantedRaw
  in
    case solveRec 2048 span classMap expandedGivens instances forbidNames wanted cache0 of
      Left err -> Left (formatSolveErr span err)
      Right ok -> Right ok

isGroundTy :: Ty -> Boolean
isGroundTy = case _ of
  TMeta _ -> false
  TRigid _ -> false
  TAny -> false
  TArray e -> isGroundTy e
  TAdt _ args -> Array.all isGroundTy args
  TApp c args -> isGroundTy c && Array.all isGroundTy args
  TFunc a b -> isGroundTy a && isGroundTy b
  TRecord r -> isGroundTy r
  TRow fs mTl ->
    Array.all (\(Tuple _ t) -> isGroundTy t) fs
      && case mTl of
        Nothing -> true
        Just tl -> isGroundTy tl
  TForall _ _ _ -> false
  TConstrained _ _ -> false
  _ -> true

tyCacheKey :: MuPerfOps -> PtrMemo -> StrInterner -> Ty -> String
tyCacheKey perf memo keyIntern = go
  where
  go t = case t of
    TInt -> "I"
    TNumber -> "N"
    TString -> "S"
    TBoolean -> "B"
    TChar -> "C"
    TUnit -> "U"
    TAny -> "?"
    TMeta n -> "m" <> show n
    TRigid v -> "r" <> perf.escapeJsonString v
    _ -> ptrMemoApply memo goCompound t

  goCompound :: Ty -> String
  goCompound = case _ of
    TArray e ->
      internStr keyIntern ("A(" <> go e <> ")")
    TAdt [ "Prim", "Symbol", s ] [] ->
      internStr keyIntern ("\"" <> perf.escapeJsonString s <> "\"")
    TAdt fqn args ->
      let headStr = "D" <> perf.joinStrings "." fqn
      in
        internStr keyIntern
          (if Array.null args then headStr
           else headStr <> "(" <> perf.joinStrings "," (map go args) <> ")")
    TApp c args ->
      internStr keyIntern ("P(" <> go c <> ";" <> perf.joinStrings "," (map go args) <> ")")
    TFunc a b ->
      internStr keyIntern ("F(" <> go a <> "," <> go b <> ")")
    TRecord r ->
      internStr keyIntern ("R{" <> go r <> "}")
    TRow fs mTl ->
      let
        fsStr = perf.joinStrings "," (map (\(Tuple k v) -> "\"" <> perf.escapeJsonString k <> "\":" <> go v) fs)
        tlStr = case mTl of
          Nothing -> ""
          Just tl -> "|" <> go tl
      in
        internStr keyIntern ("W(" <> fsStr <> tlStr <> ")")
    TForall vs vis b ->
      internStr keyIntern ("Q(" <> perf.joinStrings "," vs <> ":" <> perf.joinStrings "," (map show vis) <> ";" <> go b <> ")")
    TConstrained cs b ->
      internStr keyIntern ("K(" <> perf.joinStrings "," (map (constraintCacheKey perf memo keyIntern) cs) <> ";" <> go b <> ")")
    other -> go other

constraintCacheKey :: MuPerfOps -> PtrMemo -> StrInterner -> TyConstraint -> String
constraintCacheKey perf memo keyIntern c =
  internStr keyIntern (perf.joinStrings "." c.classFqn <> "[" <> perf.joinStrings "," (map (tyCacheKey perf memo keyIntern) c.args) <> "]")

exprHasForbidRef :: ModuleName -> Set String -> Expr -> Boolean
exprHasForbidRef modName forbid =
  if Set.isEmpty forbid then const false
  else go
  where
  go = case _ of
    Var _ (Qualified (Just mn) n) -> mn == modName && Set.member n forbid
    Var _ _ -> false
    Literal _ lit -> case lit of
      ArrayLiteral xs -> Array.any go xs
      ObjectLiteral fs -> Array.any (\(Tuple _ v) -> go v) fs
      _ -> false
    Constructor _ _ _ _ -> false
    Accessor _ _ e -> go e
    ObjectUpdate _ e _ fs -> go e || Array.any (\(Tuple _ v) -> go v) fs
    Abs _ _ b -> go b
    App _ f x -> go f || go x
    TypeApp _ e _ -> go e
    Case _ scs alts -> Array.any go scs || Array.any goAlt alts
    Let _ bs b -> Array.any goBind bs || go b
  goAlt (CaseAlternative _ res) = case res of
    Right e -> go e
    Left gs -> Array.any (\(Tuple g e) -> go g || go e) gs
  goBind = case _ of
    NonRec _ _ e -> go e
    Rec xs -> Array.any (\x -> go x.expr) xs

hoistGroundDict :: SourceSpan -> Set String -> String -> Maybe String -> TyConstraint -> Expr -> DictCache -> Tuple Expr DictCache
hoistGroundDict span forbidNames clsKey mbKey wanted expr cache = case expr of
  Var _ _ -> Tuple expr cache
  _ ->
    if exprHasForbidRef cache.modName forbidNames expr then
      Tuple expr cache
    else
      let
        key = case mbKey of
          Just k -> k
          Nothing -> constraintCacheKey cache.perf cache.keyMemo cache.keyIntern wanted
        ident = cache.dictPrefix <> show cache.nextId
        cfTy =
          if cache.skipExprTypes then CFAny
          else CFAdt wanted.classFqn (map (tyToCoreFnMemoWithSize (Just cache.sizeMemo) (Just cache.tyMemo) cache.newtypes emptySubst Map.empty) wanted.args)
        ann = if cache.skipExprTypes then emptyAnn span else typedAnn span cfTy Nothing
        bind = NonRec ann ident expr
        prevClsMap = case Map.lookup clsKey cache.byKey of
          Just m -> m
          Nothing -> Map.empty
        byKey' = Map.insert clsKey (Map.insert key { ident, cfTy } prevClsMap) cache.byKey
        cache' =
          cache { byKey = byKey', binds = pushBuf cache.binds bind, nextId = cache.nextId + 1 }
        varExpr = Var ann (Qualified (Just cache.modName) ident)
      in
        Tuple varExpr cache'

solveRec
  :: Int
  -> SourceSpan
  -> Map String ClassInfo
  -> Array GivenDict
  -> InstanceIndex
  -> Set String
  -> TyConstraint
  -> DictCache
  -> Either SolveErr (Tuple Expr DictCache)
solveRec depth span classMap givens instances forbidNames wanted cache0 =
  if depth <= 0 then
    Left (SolveDepthExceeded wanted)
  else
    -- 1. Check given dictionaries (including transitive superclasses)
    case (if Array.null givens then Nothing else Array.find (\g -> constraintEqRow g.constraint wanted) givens) of
      Just g -> Right (Tuple g.expr cache0)
      Nothing ->
        if isPrimMagicConstraint wanted.classFqn then
          if validatePrimMagic givens wanted then
            Right (Tuple (Var (typedAnn span CFUnit Nothing) (Qualified (Just [ "Prim" ]) "undefined")) cache0)
          else
            Left (SolveNoInstance wanted)
        else
          let
            canCache = Array.all isGroundTy wanted.args
          in
            if canCache then
              let clsKey = fqnKey wanted.classFqn
              in
                case Map.lookup clsKey cache0.byKey of
                  Nothing ->
                    case tryInstanceBuckets (lookupMatchingBuckets wanted.classFqn wanted.args instances) of
                      Left err -> Left err
                      Right (Tuple expr cache1) ->
                        Right (hoistGroundDict span forbidNames clsKey Nothing wanted expr cache1)
                  Just clsCache ->
                    let key = constraintCacheKey cache0.perf cache0.keyMemo cache0.keyIntern wanted
                    in
                      case Map.lookup key clsCache of
                        Just hit ->
                          let hitAnn = if cache0.skipExprTypes then emptyAnn span else typedAnn span hit.cfTy Nothing
                          in Right (Tuple (Var hitAnn (Qualified (Just cache0.modName) hit.ident)) cache0)
                        Nothing ->
                          case tryInstanceBuckets (lookupMatchingBuckets wanted.classFqn wanted.args instances) of
                            Left err -> Left err
                            Right (Tuple expr cache1) ->
                              Right (hoistGroundDict span forbidNames clsKey (Just key) wanted expr cache1)
            else
              tryInstanceBuckets (lookupMatchingBuckets wanted.classFqn wanted.args instances)
  where
  tryInstanceBuckets (Tuple primary secondary) =
    let
      len1 = Array.length primary
      len2 = Array.length secondary
      clsKey = fqnKey wanted.classFqn
      clsFundeps = case Map.lookup clsKey classMap of
        Just c -> c.fundeps
        Nothing -> []
      mClassBucket = Map.lookup clsKey instances
      blockedByEarlierChain inst =
        if inst.chainIndex <= 0 then false
        else case mClassBucket of
          Nothing -> false
          Just b ->
            let earlier = lookupEarlierInChain inst b
            in Array.any (\u -> matchInstForChain clsFundeps u wanted.args /= MS_Apart) earlier
      tryOne inst =
        if inst.classFqn == wanted.classFqn && Array.length inst.args == Array.length wanted.args && not (blockedByEarlierChain inst) then
          case matchConstraintArgs inst.typeVars inst.args wanted.args of
            Nothing -> Nothing
            Just varMap0 | not (varKindsMatch inst.varKinds varMap0) -> Nothing
            Just varMap0 ->
              let
                hasUnbound = Array.any (\v -> not (Map.member v varMap0)) inst.typeVars
              in
                if not hasUnbound then
                  let
                    subConstraints = map (substRigidConstraint varMap0) inst.constraints
                  in
                    case traverseStateEither (solveRec (depth - 1) span classMap givens instances forbidNames) subConstraints cache0 of
                      Left _ -> Nothing
                      Right (Tuple subDictExprs cache1) ->
                        Just (Tuple (buildInstanceExpr cache1.skipExprTypes cache1.sizeMemo cache1.tyMemo cache1.newtypes span inst varMap0 subDictExprs) cache1)
                else
                  let
                    Tuple varMapMeta localSt0 =
                      foldl
                        (\(Tuple m s) v ->
                          if Map.member v m then Tuple m s
                          else case freshMeta s of
                            Tuple fm s' -> Tuple (Map.insert v fm m) s'
                        )
                        (Tuple varMap0 emptyUnifyState)
                        inst.typeVars
                    rawSubCs = map (substRigidConstraint varMapMeta) inst.constraints
                  in
                    case improveConstraintsDepth 128 span classMap givens instances rawSubCs localSt0 of
                      Left _ -> Nothing
                      Right localSt1 ->
                        let
                          varMap =
                            foldl
                              (\m v -> case Map.lookup v varMapMeta of
                                Just t -> Map.insert v (applySubst localSt1.subst t) m
                                Nothing -> m
                              )
                              Map.empty
                              inst.typeVars
                          subConstraints = map (\c -> c { args = map (applySubst localSt1.subst) c.args }) rawSubCs
                        in
                          case traverseStateEither (solveRec (depth - 1) span classMap givens instances forbidNames) subConstraints cache0 of
                            Left _ -> Nothing
                            Right (Tuple subDictExprs cache1) ->
                              Just (Tuple (buildInstanceExpr cache1.skipExprTypes cache1.sizeMemo cache1.tyMemo cache1.newtypes span inst varMap subDictExprs) cache1)
        else
          Nothing
      go2 idx =
        if idx >= len2 then tryRecordBuiltin
        else case Array.index secondary idx of
          Nothing -> tryRecordBuiltin
          Just inst -> case tryOne inst of
            Just ok -> Right ok
            Nothing -> go2 (idx + 1)
      go1 idx =
        if idx >= len1 then go2 0
        else case Array.index primary idx of
          Nothing -> go2 0
          Just inst -> case tryOne inst of
            Just ok -> Right ok
            Nothing -> go1 (idx + 1)
    in
      go1 0

  tryRecordBuiltin =
    if isPrimMagicConstraint wanted.classFqn then
      if validatePrimMagic givens wanted then
        Right (Tuple (Var (typedAnn span CFUnit Nothing) (Qualified (Just [ "Prim" ]) "undefined")) cache0)
      else
        Left (SolveNoInstance wanted)
    else case wanted.args of
      [ recTy@(TRecord (TRow fields Nothing)) ]
        | wanted.classFqn == [ "Data", "Eq", "Eq" ] ->
            synthesizeRecordEq (depth - 1) span classMap givens instances forbidNames recTy fields cache0
        | wanted.classFqn == [ "Data", "Ord", "Ord" ] ->
            synthesizeRecordOrd (depth - 1) span classMap givens instances forbidNames recTy fields cache0
      [ appTy@(TApp fCon [ argTy ]) ]
        | wanted.classFqn == [ "Data", "Eq", "Eq" ] ->
            case Array.find (\g -> g.constraint == { classFqn: [ "Data", "Eq", "Eq1" ], args: [ fCon ] }) givens of
              Just gEq1 -> synthesizeEqFromEq1 (depth - 1) span classMap givens instances forbidNames appTy fCon argTy gEq1.expr cache0
              Nothing -> Left (SolveNoInstance wanted)
        | wanted.classFqn == [ "Data", "Ord", "Ord" ] ->
            case Array.find (\g -> g.constraint == { classFqn: [ "Data", "Ord", "Ord1" ], args: [ fCon ] }) givens of
              Just gOrd1 -> synthesizeOrdFromOrd1 (depth - 1) span classMap givens instances forbidNames appTy fCon argTy gOrd1.expr cache0
              Nothing -> Left (SolveNoInstance wanted)
      [ TAdt [ "Prim", "Symbol", sym ] [] ]
        | wanted.classFqn == [ "Data", "Symbol", "IsSymbol" ] ->
            Right (Tuple (synthesizeIsSymbol span sym) cache0)
      [ TAdt [ "Prim", "Symbol", sym ] [], TString ]
        | wanted.classFqn == [ "Data", "Reflectable", "Reflectable" ] ->
            Right (Tuple (synthesizeReflectable span (CFTypeLevelString sym) CFString (Literal (typedAnn span CFString Nothing) (StringLiteral sym))) cache0)
      [ TAdt [ "Prim", "Boolean", b ] [], TBoolean ]
        | wanted.classFqn == [ "Data", "Reflectable", "Reflectable" ]
        , b == "True" || b == "False" ->
            Right (Tuple (synthesizeReflectable span (CFAdt [ "Prim", "Boolean", b ] []) CFBoolean (Literal (typedAnn span CFBoolean Nothing) (BooleanLiteral (b == "True")))) cache0)
      [ TAdt [ "Prim", "Ordering", o ] [], TAdt [ "Data", "Ordering", "Ordering" ] [] ]
        | wanted.classFqn == [ "Data", "Reflectable", "Reflectable" ]
        , o == "LT" || o == "EQ" || o == "GT" ->
            let ordCfTy = CFAdt [ "Data", "Ordering", "Ordering" ] []
                ordExpr = Var (typedAnn span ordCfTy (Just (IsConstructor SumType []))) (Qualified (Just [ "Data", "Ordering" ]) o)
            in Right (Tuple (synthesizeReflectable span (CFAdt [ "Prim", "Ordering", o ] []) ordCfTy ordExpr) cache0)
      [ TAdt [ "Prim", "Int", digits ] [], TInt ]
        | wanted.classFqn == [ "Data", "Reflectable", "Reflectable" ]
        , Just n <- Int.fromString digits ->
            Right (Tuple (synthesizeReflectable span (CFAdt [ "Prim", "Int", digits ] []) CFInt (Literal (typedAnn span CFInt Nothing) (IntLiteral n))) cache0)
      _ ->
        Left (SolveNoInstance wanted)

isPrimMagicConstraint :: Array String -> Boolean
isPrimMagicConstraint = case _ of
  [ "Prim", "Row", "Cons" ] -> true
  [ "Prim", "Row", "Lacks" ] -> true
  [ "Prim", "Row", "Union" ] -> true
  [ "Prim", "Row", "Nub" ] -> true
  [ "Prim", "RowList", "RowToList" ] -> true
  [ "Prim", "Symbol", "Cons" ] -> true
  [ "Prim", "Symbol", "Append" ] -> true
  [ "Prim", "Symbol", "Compare" ] -> true
  [ "Prim", "Int", "Add" ] -> true
  [ "Prim", "Int", "Compare" ] -> true
  [ "Prim", "Int", "Mul" ] -> true
  [ "Prim", "Int", "ToString" ] -> true
  [ "Prim", "Coerce", "Coercible" ] -> true
  [ "Prim", "TypeError", "Warn" ] -> true
  _ -> false

synthesizeIsSymbol :: SourceSpan -> String -> Expr
synthesizeIsSymbol span sym =
  let
    symCfTy = CFTypeLevelString sym
    proxyCfTy = CFAdt [ "Type", "Proxy", "Proxy" ] [ symCfTy ]
    fnTy = CFFunc [ proxyCfTy ] CFString
    dictRecTy = CFRecord (CFRow [ Tuple "reflectSymbol" fnTy ] Nothing)
    headCfTy = CFAdt [ "Data", "Symbol", "IsSymbol" ] [ symCfTy ]
    ctorBaseTy =
      CFForAll [ "sym" ]
        (CFFunc
          [ CFRecord (CFRow [ Tuple "reflectSymbol" (CFFunc [ CFAdt [ "Type", "Proxy", "Proxy" ] [ CFTypeVar "sym" ] ] CFString) ] Nothing) ]
          (CFAdt [ "Data", "Symbol", "IsSymbol" ] [ CFTypeVar "sym" ])
        )
    fnExpr = Abs (typedAnn span fnTy Nothing) "$proxy" (Literal (typedAnn span CFString Nothing) (StringLiteral sym))
    dictCtor =
      TypeApp
        (typedAnn span (CFFunc [ dictRecTy ] headCfTy) Nothing)
        (Var (typedAnn span ctorBaseTy (Just IsNewtype)) (Qualified (Just [ "Data", "Symbol" ]) "IsSymbol$Dict"))
        symCfTy
  in
    App (typedAnn span headCfTy Nothing) dictCtor (Literal (typedAnn span dictRecTy Nothing) (ObjectLiteral [ Tuple "reflectSymbol" fnExpr ]))

synthesizeReflectable :: SourceSpan -> CoreFnType -> CoreFnType -> Expr -> Expr
synthesizeReflectable span vCfTy tCfTy valExpr =
  let
    proxyCfTy = CFAdt [ "Type", "Proxy", "Proxy" ] [ vCfTy ]
    fnTy = CFFunc [ proxyCfTy ] tCfTy
    dictRecTy = CFRecord (CFRow [ Tuple "reflectType" fnTy ] Nothing)
    headCfTy = CFAdt [ "Data", "Reflectable", "Reflectable" ] [ vCfTy, tCfTy ]
    ctorBaseTy =
      CFForAll [ "v", "t" ]
        (CFFunc
          [ CFRecord (CFRow [ Tuple "reflectType" (CFFunc [ CFAdt [ "Type", "Proxy", "Proxy" ] [ CFTypeVar "v" ] ] (CFTypeVar "t")) ] Nothing) ]
          (CFAdt [ "Data", "Reflectable", "Reflectable" ] [ CFTypeVar "v", CFTypeVar "t" ])
        )
    fnExpr = Abs (typedAnn span fnTy Nothing) "$proxy" valExpr
    dictCtor =
      TypeApp
        (typedAnn span (CFFunc [ dictRecTy ] headCfTy) Nothing)
        (TypeApp
          (typedAnn span (CFForAll [ "t" ] (CFFunc [ CFRecord (CFRow [ Tuple "reflectType" (CFFunc [ proxyCfTy ] (CFTypeVar "t")) ] Nothing) ] (CFAdt [ "Data", "Reflectable", "Reflectable" ] [ vCfTy, CFTypeVar "t" ]))) Nothing)
          (Var (typedAnn span ctorBaseTy (Just IsNewtype)) (Qualified (Just [ "Data", "Reflectable" ]) "Reflectable$Dict"))
          vCfTy
        )
        tCfTy
  in
    App (typedAnn span headCfTy Nothing) dictCtor (Literal (typedAnn span dictRecTy Nothing) (ObjectLiteral [ Tuple "reflectType" fnExpr ]))

synthesizeEqFromEq1
  :: Int
  -> SourceSpan
  -> Map String ClassInfo
  -> Array GivenDict
  -> InstanceIndex
  -> Set String
  -> Ty
  -> Ty
  -> Ty
  -> Expr
  -> DictCache
  -> Either SolveErr (Tuple Expr DictCache)
synthesizeEqFromEq1 depth span classMap givens instances forbidNames appTy fCon argTy eq1Dict cache0 = do
  Tuple argEqDict cache1 <- solveRec depth span classMap givens instances forbidNames { classFqn: [ "Data", "Eq", "Eq" ], args: [ argTy ] } cache0
  let
    appCfTy = if cache1.skipExprTypes then CFAny else tyToCoreFnWith cache1.newtypes emptySubst Map.empty appTy
    fCfTy = if cache1.skipExprTypes then CFAny else tyToCoreFnWith cache1.newtypes emptySubst Map.empty fCon
    argCfTy = if cache1.skipExprTypes then CFAny else tyToCoreFnWith cache1.newtypes emptySubst Map.empty argTy
    fAppACfTy = if cache1.skipExprTypes then CFAny else tyToCoreFnWith cache1.newtypes emptySubst Map.empty (TApp fCon [ TRigid "a" ])
    eqFnTy = CFFunc [ appCfTy, appCfTy ] CFBoolean
    eqDictRecTy = CFRecord (CFRow [ Tuple "eq" eqFnTy ] Nothing)
    eqHeadCfTy = CFAdt [ "Data", "Eq", "Eq" ] [ appCfTy ]
    eqDictCtorBaseTy =
      CFForAll [ "a" ]
        (CFFunc
          [ CFRecord (CFRow [ Tuple "eq" (CFFunc [ CFTypeVar "a", CFTypeVar "a" ] CFBoolean) ] Nothing) ]
          (CFAdt [ "Data", "Eq", "Eq" ] [ CFTypeVar "a" ])
        )
    eq1BaseTy =
      CFForAll [ "f", "a" ]
        (CFConstrainedType
          [ Tuple [ "Data", "Eq", "Eq1" ] [ CFTypeVar "f" ], Tuple [ "Data", "Eq", "Eq" ] [ CFTypeVar "a" ] ]
          (CFFunc [ CFTypeApp (CFTypeVar "f") [ CFTypeVar "a" ], CFTypeApp (CFTypeVar "f") [ CFTypeVar "a" ] ] CFBoolean)
        )
    eq1Ref = Var (typedAnn span eq1BaseTy Nothing) (Qualified (Just [ "Data", "Eq" ]) "eq1")
    eq1AppF = TypeApp (typedAnn span (CFForAll [ "a" ] (CFConstrainedType [ Tuple [ "Data", "Eq", "Eq1" ] [ fCfTy ], Tuple [ "Data", "Eq", "Eq" ] [ CFTypeVar "a" ] ] (CFFunc [ fAppACfTy, fAppACfTy ] CFBoolean))) Nothing) eq1Ref fCfTy
    eq1AppA = TypeApp (typedAnn span (CFConstrainedType [ Tuple [ "Data", "Eq", "Eq1" ] [ fCfTy ], Tuple [ "Data", "Eq", "Eq" ] [ argCfTy ] ] eqFnTy) Nothing) eq1AppF argCfTy
    eq1WithD1 = App (typedAnn span (CFConstrainedType [ Tuple [ "Data", "Eq", "Eq" ] [ argCfTy ] ] eqFnTy) (Just IsSyntheticApp)) eq1AppA eq1Dict
    eqFn = App (typedAnn span eqFnTy (Just IsSyntheticApp)) eq1WithD1 argEqDict
    dictCtor =
      TypeApp
        (typedAnn span (CFFunc [ eqDictRecTy ] eqHeadCfTy) Nothing)
        (Var (typedAnn span eqDictCtorBaseTy (Just IsNewtype)) (Qualified (Just [ "Data", "Eq" ]) "Eq$Dict"))
        appCfTy
  Right (Tuple (App (typedAnn span eqHeadCfTy Nothing) dictCtor (Literal (typedAnn span eqDictRecTy Nothing) (ObjectLiteral [ Tuple "eq" eqFn ]))) cache1)

synthesizeOrdFromOrd1
  :: Int
  -> SourceSpan
  -> Map String ClassInfo
  -> Array GivenDict
  -> InstanceIndex
  -> Set String
  -> Ty
  -> Ty
  -> Ty
  -> Expr
  -> DictCache
  -> Either SolveErr (Tuple Expr DictCache)
synthesizeOrdFromOrd1 depth span classMap givens instances forbidNames appTy fCon argTy ord1Dict cache0 = do
  Tuple argOrdDict cache1 <- solveRec depth span classMap givens instances forbidNames { classFqn: [ "Data", "Ord", "Ord" ], args: [ argTy ] } cache0
  Tuple appEqDict cache2 <- solveRec depth span classMap givens instances forbidNames { classFqn: [ "Data", "Eq", "Eq" ], args: [ appTy ] } cache1
  let
    appCfTy = if cache2.skipExprTypes then CFAny else tyToCoreFnWith cache2.newtypes emptySubst Map.empty appTy
    fCfTy = if cache2.skipExprTypes then CFAny else tyToCoreFnWith cache2.newtypes emptySubst Map.empty fCon
    argCfTy = if cache2.skipExprTypes then CFAny else tyToCoreFnWith cache2.newtypes emptySubst Map.empty argTy
    fAppACfTy = if cache2.skipExprTypes then CFAny else tyToCoreFnWith cache2.newtypes emptySubst Map.empty (TApp fCon [ TRigid "a" ])
    orderingCfTy = CFAdt [ "Data", "Ordering", "Ordering" ] []
    cmpFnTy = CFFunc [ appCfTy, appCfTy ] orderingCfTy
    eqThunkTy = CFFunc [ CFRecord (CFRow [] Nothing) ] (CFAdt [ "Data", "Eq", "Eq" ] [ appCfTy ])
    ordDictRecTy = CFRecord (CFRow [ Tuple "compare" cmpFnTy, Tuple "Eq0" eqThunkTy ] Nothing)
    ordHeadCfTy = CFAdt [ "Data", "Ord", "Ord" ] [ appCfTy ]
    ordDictCtorBaseTy =
      CFForAll [ "a" ]
        (CFFunc
          [ CFRecord (CFRow [ Tuple "compare" (CFFunc [ CFTypeVar "a", CFTypeVar "a" ] orderingCfTy), Tuple "Eq0" (CFFunc [ CFRecord (CFRow [] Nothing) ] (CFAdt [ "Data", "Eq", "Eq" ] [ CFTypeVar "a" ])) ] Nothing) ]
          (CFAdt [ "Data", "Ord", "Ord" ] [ CFTypeVar "a" ])
        )
    cmp1BaseTy =
      CFForAll [ "f", "a" ]
        (CFConstrainedType
          [ Tuple [ "Data", "Ord", "Ord1" ] [ CFTypeVar "f" ], Tuple [ "Data", "Ord", "Ord" ] [ CFTypeVar "a" ] ]
          (CFFunc [ CFTypeApp (CFTypeVar "f") [ CFTypeVar "a" ], CFTypeApp (CFTypeVar "f") [ CFTypeVar "a" ] ] orderingCfTy)
        )
    cmp1Ref = Var (typedAnn span cmp1BaseTy Nothing) (Qualified (Just [ "Data", "Ord" ]) "compare1")
    cmp1AppF = TypeApp (typedAnn span (CFForAll [ "a" ] (CFConstrainedType [ Tuple [ "Data", "Ord", "Ord1" ] [ fCfTy ], Tuple [ "Data", "Ord", "Ord" ] [ CFTypeVar "a" ] ] (CFFunc [ fAppACfTy, fAppACfTy ] orderingCfTy))) Nothing) cmp1Ref fCfTy
    cmp1AppA = TypeApp (typedAnn span (CFConstrainedType [ Tuple [ "Data", "Ord", "Ord1" ] [ fCfTy ], Tuple [ "Data", "Ord", "Ord" ] [ argCfTy ] ] cmpFnTy) Nothing) cmp1AppF argCfTy
    cmp1WithD1 = App (typedAnn span (CFConstrainedType [ Tuple [ "Data", "Ord", "Ord" ] [ argCfTy ] ] cmpFnTy) (Just IsSyntheticApp)) cmp1AppA ord1Dict
    cmpFn = App (typedAnn span cmpFnTy (Just IsSyntheticApp)) cmp1WithD1 argOrdDict
    eqThunk = Abs (typedAnn span eqThunkTy Nothing) "$__unused" appEqDict
    dictCtor =
      TypeApp
        (typedAnn span (CFFunc [ ordDictRecTy ] ordHeadCfTy) Nothing)
        (Var (typedAnn span ordDictCtorBaseTy (Just IsNewtype)) (Qualified (Just [ "Data", "Ord" ]) "Ord$Dict"))
        appCfTy
  Right (Tuple (App (typedAnn span ordHeadCfTy Nothing) dictCtor (Literal (typedAnn span ordDictRecTy Nothing) (ObjectLiteral [ Tuple "compare" cmpFn, Tuple "Eq0" eqThunk ]))) cache2)

synthesizeRecordEq
  :: Int
  -> SourceSpan
  -> Map String ClassInfo
  -> Array GivenDict
  -> InstanceIndex
  -> Set String
  -> Ty
  -> Array (Tuple String Ty)
  -> DictCache
  -> Either SolveErr (Tuple Expr DictCache)
synthesizeRecordEq depth span classMap givens instances forbidNames recTy fields cache0 = do
  Tuple fieldDicts cache1 <- traverseStateEither
    (\(Tuple fname fty) c -> do
      Tuple d c' <- solveRec depth span classMap givens instances forbidNames { classFqn: [ "Data", "Eq", "Eq" ], args: [ fty ] } c
      Right (Tuple { fname, fty, dict: d } c')
    )
    fields
    cache0
  let
    recCfTy = if cache1.skipExprTypes then CFAny else tyToCoreFnWith cache1.newtypes emptySubst Map.empty recTy
    eqFnTy = CFFunc [ recCfTy, recCfTy ] CFBoolean
    eqDictRecTy = CFRecord (CFRow [ Tuple "eq" eqFnTy ] Nothing)
    eqHeadCfTy = CFAdt [ "Data", "Eq", "Eq" ] [ recCfTy ]
    eqDictCtorBaseTy =
      CFForAll [ "a" ]
        (CFFunc
          [ CFRecord (CFRow [ Tuple "eq" (CFFunc [ CFTypeVar "a", CFTypeVar "a" ] CFBoolean) ] Nothing) ]
          (CFAdt [ "Data", "Eq", "Eq" ] [ CFTypeVar "a" ])
        )
    eqMethodBaseTy =
      CFForAll [ "a" ]
        (CFConstrainedType
          [ Tuple [ "Data", "Eq", "Eq" ] [ CFTypeVar "a" ] ]
          (CFFunc [ CFTypeVar "a", CFTypeVar "a" ] CFBoolean)
        )
    aVar = Var (typedAnn span recCfTy Nothing) (Qualified Nothing "$eqA")
    bVar = Var (typedAnn span recCfTy Nothing) (Qualified Nothing "$eqB")
    mkFieldEq f =
      let
        fCfTy = if cache1.skipExprTypes then CFAny else tyToCoreFnWith cache1.newtypes emptySubst Map.empty f.fty
        eqInst =
          TypeApp
            (typedAnn span (CFConstrainedType [ Tuple [ "Data", "Eq", "Eq" ] [ fCfTy ] ] (CFFunc [ fCfTy, fCfTy ] CFBoolean)) Nothing)
            (Var (typedAnn span eqMethodBaseTy Nothing) (Qualified (Just [ "Data", "Eq" ]) "eq"))
            fCfTy
        eqAppDict = App (typedAnn span (CFFunc [ fCfTy, fCfTy ] CFBoolean) (Just IsSyntheticApp)) eqInst f.dict
        accA = Accessor (typedAnn span fCfTy Nothing) f.fname aVar
        accB = Accessor (typedAnn span fCfTy Nothing) f.fname bVar
      in
        App (typedAnn span CFBoolean Nothing) (App (typedAnn span (CFFunc [ fCfTy ] CFBoolean) Nothing) eqAppDict accA) accB
    body =
      case Array.unsnoc fieldDicts of
        Nothing -> Literal (typedAnn span CFBoolean Nothing) (BooleanLiteral true)
        Just { init, last } ->
          foldr
            (\f rest ->
              Case (typedAnn span CFBoolean Nothing) [ mkFieldEq f ]
                [ CaseAlternative [ LiteralBinder (typedAnn span CFBoolean Nothing) (BooleanLiteral true) ] (Right rest)
                , CaseAlternative [ NullBinder (typedAnn span CFBoolean Nothing) ] (Right (Literal (typedAnn span CFBoolean Nothing) (BooleanLiteral false)))
                ]
            )
            (mkFieldEq last)
            init
    eqFn =
      Abs (typedAnn span eqFnTy Nothing) "$eqA"
        (Abs (typedAnn span (CFFunc [ recCfTy ] CFBoolean) Nothing) "$eqB" body)
    dictCtor =
      TypeApp
        (typedAnn span (CFFunc [ eqDictRecTy ] eqHeadCfTy) Nothing)
        (Var (typedAnn span eqDictCtorBaseTy (Just IsNewtype)) (Qualified (Just [ "Data", "Eq" ]) "Eq$Dict"))
        recCfTy
    objLit = Literal (typedAnn span eqDictRecTy Nothing) (ObjectLiteral [ Tuple "eq" eqFn ])
  Right (Tuple (App (typedAnn span eqHeadCfTy Nothing) dictCtor objLit) cache1)

synthesizeRecordOrd
  :: Int
  -> SourceSpan
  -> Map String ClassInfo
  -> Array GivenDict
  -> InstanceIndex
  -> Set String
  -> Ty
  -> Array (Tuple String Ty)
  -> DictCache
  -> Either SolveErr (Tuple Expr DictCache)
synthesizeRecordOrd depth span classMap givens instances forbidNames recTy fields cache0 = do
  Tuple eqDict cache1 <- solveRec depth span classMap givens instances forbidNames { classFqn: [ "Data", "Eq", "Eq" ], args: [ recTy ] } cache0
  Tuple fieldDicts cache2 <- traverseStateEither
    (\(Tuple fname fty) c -> do
      Tuple d c' <- solveRec depth span classMap givens instances forbidNames { classFqn: [ "Data", "Ord", "Ord" ], args: [ fty ] } c
      Right (Tuple { fname, fty, dict: d } c')
    )
    fields
    cache1
  let
    recCfTy = if cache2.skipExprTypes then CFAny else tyToCoreFnWith cache2.newtypes emptySubst Map.empty recTy
    ordCfTy = CFAdt [ "Data", "Ordering", "Ordering" ] []
    cmpFnTy = CFFunc [ recCfTy, recCfTy ] ordCfTy
    eqHeadCfTy = CFAdt [ "Data", "Eq", "Eq" ] [ recCfTy ]
    eqThunkTy = CFFunc [ CFRecord (CFRow [] Nothing) ] eqHeadCfTy
    ordDictRecTy = CFRecord (CFRow [ Tuple "compare" cmpFnTy, Tuple "Eq0" eqThunkTy ] Nothing)
    ordHeadCfTy = CFAdt [ "Data", "Ord", "Ord" ] [ recCfTy ]
    ordDictCtorBaseTy =
      CFForAll [ "a" ]
        (CFFunc
          [ CFRecord
              (CFRow
                [ Tuple "compare" (CFFunc [ CFTypeVar "a", CFTypeVar "a" ] ordCfTy)
                , Tuple "Eq0" (CFFunc [ CFRecord (CFRow [] Nothing) ] (CFAdt [ "Data", "Eq", "Eq" ] [ CFTypeVar "a" ]))
                ]
                Nothing
              )
          ]
          (CFAdt [ "Data", "Ord", "Ord" ] [ CFTypeVar "a" ])
        )
    cmpMethodBaseTy =
      CFForAll [ "a" ]
        (CFConstrainedType
          [ Tuple [ "Data", "Ord", "Ord" ] [ CFTypeVar "a" ] ]
          (CFFunc [ CFTypeVar "a", CFTypeVar "a" ] ordCfTy)
        )
    aVar = Var (typedAnn span recCfTy Nothing) (Qualified Nothing "$ordA")
    bVar = Var (typedAnn span recCfTy Nothing) (Qualified Nothing "$ordB")
    eqCtorExpr =
      Var
        (typedAnn span ordCfTy (Just (IsConstructor SumType [])))
        (Qualified (Just [ "Data", "Ordering" ]) "EQ")
    mkFieldCmp f =
      let
        fCfTy = if cache2.skipExprTypes then CFAny else tyToCoreFnWith cache2.newtypes emptySubst Map.empty f.fty
        cmpInst =
          TypeApp
            (typedAnn span (CFConstrainedType [ Tuple [ "Data", "Ord", "Ord" ] [ fCfTy ] ] (CFFunc [ fCfTy, fCfTy ] ordCfTy)) Nothing)
            (Var (typedAnn span cmpMethodBaseTy Nothing) (Qualified (Just [ "Data", "Ord" ]) "compare"))
            fCfTy
        cmpAppDict = App (typedAnn span (CFFunc [ fCfTy, fCfTy ] ordCfTy) (Just IsSyntheticApp)) cmpInst f.dict
        accA = Accessor (typedAnn span fCfTy Nothing) f.fname aVar
        accB = Accessor (typedAnn span fCfTy Nothing) f.fname bVar
      in
        App (typedAnn span ordCfTy Nothing) (App (typedAnn span (CFFunc [ fCfTy ] ordCfTy) Nothing) cmpAppDict accA) accB
    body =
      case Array.unsnoc fieldDicts of
        Nothing -> eqCtorExpr
        Just { init, last } ->
          foldr
            (\f rest ->
              Case (typedAnn span ordCfTy Nothing) [ mkFieldCmp f ]
                [ CaseAlternative
                    [ ConstructorBinder
                        (typedAnn span ordCfTy (Just (IsConstructor SumType [])))
                        (Qualified (Just [ "Data", "Ordering" ]) "Ordering")
                        (Qualified (Just [ "Data", "Ordering" ]) "EQ")
                        []
                    ]
                    (Right rest)
                , CaseAlternative
                    [ VarBinder (typedAnn span ordCfTy Nothing) "$ordRes" ]
                    (Right (Var (typedAnn span ordCfTy Nothing) (Qualified Nothing "$ordRes")))
                ]
            )
            (mkFieldCmp last)
            init
    cmpFn =
      Abs (typedAnn span cmpFnTy Nothing) "$ordA"
        (Abs (typedAnn span (CFFunc [ recCfTy ] ordCfTy) Nothing) "$ordB" body)
    eqThunk = Abs (typedAnn span eqThunkTy Nothing) "$__unused" eqDict
    dictCtor =
      TypeApp
        (typedAnn span (CFFunc [ ordDictRecTy ] ordHeadCfTy) Nothing)
        (Var (typedAnn span ordDictCtorBaseTy (Just IsNewtype)) (Qualified (Just [ "Data", "Ord" ]) "Ord$Dict"))
        recCfTy
    objLit = Literal (typedAnn span ordDictRecTy Nothing) (ObjectLiteral [ Tuple "compare" cmpFn, Tuple "Eq0" eqThunk ])
  Right (Tuple (App (typedAnn span ordHeadCfTy Nothing) dictCtor objLit) cache2)

-- | Build `App (... (Var instName) subDict0 ...) subDictK`, matching `purs` tcorefn
-- | (no intermediate `TypeApp` wrappers on dictionary applications; final `App` carries the concrete dict type).
buildInstanceExpr :: Boolean -> PtrMemo -> PtrMemo -> Map String (Array NewtypeCFInfo) -> SourceSpan -> InstanceInfo -> Map String Ty -> Array Expr -> Expr
buildInstanceExpr skipTypes sizeMemo memo ntByLast span inst varMap subDictExprs =
  let
    totalSub = Array.length subDictExprs
    synthEmptyAnn = { sourceSpan: span, typ: Nothing, meta: Just IsSyntheticApp, usage: Nothing }
    finalAnn =
      if skipTypes then
        if totalSub == 0 then emptyAnn span else synthEmptyAnn
      else
        let
          instHeadTy = TAdt inst.classFqn inst.args
          instantiatedHeadCfTy =
            tyToCoreFnMemoWithSize (Just sizeMemo) (Just memo) ntByLast emptySubst Map.empty (substRigid varMap instHeadTy)
        in
          typedAnn span instantiatedHeadCfTy (if totalSub == 0 then Nothing else Just IsSyntheticApp)
  in
    if totalSub == 0 then
      Var finalAnn (Qualified (Just inst.modName) inst.name)
    else
      let
        baseVar = Var (emptyAnn span) (Qualified (Just inst.modName) inst.name)
        afterDictApps =
          foldl
            (\st subDict ->
              let
                ann = if st.idx + 1 == totalSub then finalAnn else synthEmptyAnn
                applied = App ann st.expr subDict
              in
                { idx: st.idx + 1, expr: applied }
            )
            { idx: 0, expr: baseVar }
            subDictExprs
      in
        afterDictApps.expr

-- | One-way matching of instance head arguments against wanted concrete/rigid arguments.
-- | Only binds variables present in `instVars`.
matchConstraintArgs :: Array String -> Array Ty -> Array Ty -> Maybe (Map String Ty)
matchConstraintArgs instVars pats actuals =
  matchTyArrays instVars pats actuals 0 Map.empty

matchTyArrays :: Array String -> Array Ty -> Array Ty -> Int -> Map String Ty -> Maybe (Map String Ty)
matchTyArrays instVars pats actuals offset m0 = go 0 m0
  where
  len = Array.length pats
  go i m =
    if i >= len then Just m
    else case Array.index pats i, Array.index actuals (offset + i) of
      Just p, Just a -> case matchTy instVars p a m of
        Nothing -> Nothing
        Just m' -> go (i + 1) m'
      _, _ -> Nothing

matchTy :: Array String -> Ty -> Ty -> Map String Ty -> Maybe (Map String Ty)
matchTy instVars pat actual m = case Tuple pat actual of
  Tuple (TRigid v) rhs | not (Array.null instVars) && Array.elem v instVars ->
    case Map.lookup v m of
      Nothing -> Just (Map.insert v rhs m)
      Just prev -> if tyEqRow prev rhs then Just m else Nothing
  Tuple (TRigid a) (TRigid b) ->
    if a == b then Just m else Nothing
  Tuple TInt TInt -> Just m
  Tuple TNumber TNumber -> Just m
  Tuple TString TString -> Just m
  Tuple TBoolean TBoolean -> Just m
  Tuple TChar TChar -> Just m
  Tuple TUnit TUnit -> Just m
  Tuple TAny _ -> Just m
  Tuple _ TAny -> Just m
  Tuple (TArray p) (TArray a) -> matchTy instVars p a m
  Tuple (TFunc p1 p2) (TFunc a1 a2) ->
    case matchTy instVars p1 a1 m of
      Nothing -> Nothing
      Just m1 -> matchTy instVars p2 a2 m1
  Tuple (TAdt f1 ps) (TAdt f2 as) | f1 == f2 && Array.length ps == Array.length as ->
    matchTyArrays instVars ps as 0 m
  Tuple (TApp pc ps) (TApp ac as)
    | Array.length as >= Array.length ps ->
        let
          prefixLen = Array.length as - Array.length ps
          headActual =
            if prefixLen == 0 then ac
            else TApp ac (Array.take prefixLen as)
        in
          case matchTy instVars pc headActual m of
            Nothing -> Nothing
            Just m1 -> matchTyArrays instVars ps as prefixLen m1
  Tuple (TApp (TRigid v) [ p ]) (TArray a) | not (Array.null instVars) && Array.elem v instVars ->
    case matchTy instVars (TRigid v) (TAdt [ "Prim", "Array" ] []) m of
      Nothing -> Nothing
      Just m1 -> matchTy instVars p a m1
  Tuple (TApp (TRigid v) [ p ]) (TFunc a b) | not (Array.null instVars) && Array.elem v instVars ->
    case matchTy instVars (TRigid v) (TAdt [ "Prim", "Function" ] [ a ]) m of
      Nothing -> Nothing
      Just m1 -> matchTy instVars p b m1
  Tuple (TApp (TRigid v) [ p1, p2 ]) (TFunc a b) | not (Array.null instVars) && Array.elem v instVars ->
    case matchTy instVars (TRigid v) (TAdt [ "Prim", "Function" ] []) m of
      Nothing -> Nothing
      Just m1 -> case matchTy instVars p1 a m1 of
        Nothing -> Nothing
        Just m2 -> matchTy instVars p2 b m2
  Tuple (TApp (TRigid v) [ p ]) (TRecord r) | not (Array.null instVars) && Array.elem v instVars ->
    case matchTy instVars (TRigid v) (TAdt [ "Prim", "Record" ] []) m of
      Nothing -> Nothing
      Just m1 -> matchTy instVars p r m1
  Tuple (TApp (TRigid v) ps) (TAdt fqn as) | not (Array.null instVars) && Array.elem v instVars && Array.length as >= Array.length ps ->
    let
      prefixLen = Array.length as - Array.length ps
      prefix = Array.take prefixLen as
    in
      case matchTy instVars (TRigid v) (TAdt fqn prefix) m of
        Nothing -> Nothing
        Just m1 -> matchTyArrays instVars ps as prefixLen m1
  Tuple (TRecord pr) (TRecord ar) -> matchTy instVars pr ar m
  Tuple (TRow pfs Nothing) (TRow afs Nothing) | Array.length pfs == Array.length afs ->
    let
      spfs = sortFieldsByName pfs
      safs = sortFieldsByName afs
    in
      foldl
        (\acc (Tuple (Tuple pk pv) (Tuple ak av)) -> case acc of
          Nothing -> Nothing
          Just m' -> if pk == ak then matchTy instVars pv av m' else Nothing
        )
        (Just m)
        (Array.zip spfs safs)
  Tuple (TRow pfs (Just pt)) (TRow afs atl) ->
    let
      step acc (Tuple pk pv) = case acc of
        Nothing -> Nothing
        Just { m: m', rem } -> case extractField pk rem of
          Nothing -> Nothing
          Just { val: av, rest } -> case matchTy instVars pv av m' of
            Nothing -> Nothing
            Just m'' -> Just { m: m'', rem: rest }
    in
      case foldl step (Just { m, rem: afs }) pfs of
        Nothing -> Nothing
        Just { m: m1, rem } ->
          let
            remRow = case atl of
              Just t | Array.null rem -> t
              _ -> TRow rem atl
          in
            matchTy instVars pt remRow m1
  _ -> Nothing

tyEqWild :: Ty -> Ty -> Boolean
tyEqWild a b = case Tuple a b of
  Tuple TAny _ -> true
  Tuple _ TAny -> true
  Tuple (TRow [] (Just tl)) y -> tyEqWild tl y
  Tuple x (TRow [] (Just tl)) -> tyEqWild x tl
  Tuple (TRow _ (Just (TRow _ _))) _ -> tyEqWild (flattenRow a) b
  Tuple _ (TRow _ (Just (TRow _ _))) -> tyEqWild a (flattenRow b)
  Tuple (TArray x) (TArray y) -> tyEqWild x y
  Tuple (TFunc a1 r1) (TFunc a2 r2) -> tyEqWild a1 a2 && tyEqWild r1 r2
  Tuple (TRecord x) (TRecord y) -> tyEqWild x y
  Tuple (TAdt f1 xs) (TAdt f2 ys) ->
    f1 == f2
      && Array.length xs == Array.length ys
      && eqArrays xs ys
  Tuple (TApp c1 xs) (TApp c2 ys) ->
    tyEqWild c1 c2
      && Array.length xs == Array.length ys
      && eqArrays xs ys
  Tuple (TRow fs1 tl1) (TRow fs2 tl2) ->
    Array.length fs1 == Array.length fs2
      && eqTail tl1 tl2
      && (eqFieldsInOrder fs1 fs2 || eqFieldsInOrder (sortFieldsByName fs1) (sortFieldsByName fs2))
  _ -> a == b
  where
  eqTail tl1 tl2 = case Tuple tl1 tl2 of
    Tuple Nothing Nothing -> true
    Tuple (Just t1) (Just t2) -> tyEqWild t1 t2
    _ -> false

  eqArrays xs ys = go 0
    where
    len = Array.length xs
    go i =
      if i >= len then true
      else case Tuple (Array.index xs i) (Array.index ys i) of
        Tuple (Just x) (Just y) -> tyEqWild x y && go (i + 1)
        _ -> false

  eqFieldsInOrder fs1 fs2 = go 0
    where
    len = Array.length fs1
    go i =
      if i >= len then true
      else case Tuple (Array.index fs1 i) (Array.index fs2 i) of
        Tuple (Just (Tuple k1 v1)) (Just (Tuple k2 v2)) ->
          k1 == k2 && tyEqWild v1 v2 && go (i + 1)
        _ -> false

tyEqRow :: Ty -> Ty -> Boolean
tyEqRow a b = tyEqWild a b

constraintEqRow :: TyConstraint -> TyConstraint -> Boolean
constraintEqRow a b =
  a.classFqn == b.classFqn
    && Array.length a.args == Array.length b.args
    && go 0
  where
  len = Array.length a.args
  go i =
    if i >= len then true
    else case Array.index a.args i, Array.index b.args i of
      Just x, Just y -> tyEqRow x y && go (i + 1)
      _, _ -> false

-- | Functional dependency improvement (against given dicts, global instances,
-- | and built-in Prim.Row / Prim.RowList constraints) run to a fixpoint before zonking.
improveConstraints
  :: SourceSpan
  -> Map String ClassInfo
  -> Array GivenDict
  -> InstanceIndex
  -> Array TyConstraint
  -> UnifyState
  -> Either String UnifyState
improveConstraints span classMap givens instances wanteds st0 =
  if Array.null wanteds then Right st0
  else
    let
      expandedGivens = expandGivensWith true Map.empty span classMap givens
    in
      improveConstraintsDepth 128 span classMap expandedGivens instances wanteds st0

isPrimImprovable :: Array String -> Boolean
isPrimImprovable = case _ of
  [ "Prim", "RowList", "RowToList" ] -> true
  [ "Prim", "Row", "Nub" ] -> true
  [ "Prim", "Row", "Cons" ] -> true
  [ "Prim", "Row", "Union" ] -> true
  [ "Prim", "Symbol", "Cons" ] -> true
  [ "Prim", "Symbol", "Append" ] -> true
  [ "Prim", "Symbol", "Compare" ] -> true
  [ "Prim", "Int", "ToString" ] -> true
  [ "Data", "Reflectable", "Reflectable" ] -> true
  [ "Prim", "Int", "Add" ] -> true
  [ "Prim", "Int", "Mul" ] -> true
  [ "Prim", "Int", "Compare" ] -> true
  _ -> false

improveConstraintsDepth
  :: Int
  -> SourceSpan
  -> Map String ClassInfo
  -> Array GivenDict
  -> InstanceIndex
  -> Array TyConstraint
  -> UnifyState
  -> Either String UnifyState
improveConstraintsDepth depth span classMap expGivens instances wanteds st0 =
  if depth <= 0 || Array.null wanteds then Right st0
  else
    let
      initItems =
        Array.mapMaybe
          (\c ->
            if not (hasAnyMeta st0.subst c.args) then Nothing
            else
              let
                isPrim = isPrimImprovable c.classFqn
                mCls = case Map.lookup (fqnKey c.classFqn) classMap of
                  Just cls | not (Array.null cls.fundeps) -> Just cls
                  _ -> Nothing
                constraintCanImprove sc =
                  isPrimImprovable sc.classFqn
                    || case Map.lookup (fqnKey sc.classFqn) classMap of
                      Just scCls -> not (Array.null scCls.fundeps)
                      Nothing -> false
                tryUniqueCtx =
                  not isPrim
                    && case mCls of
                      Just _ -> false
                      Nothing ->
                        case Map.lookup (fqnKey c.classFqn) instances of
                          Just b -> anyBucketInst (\inst -> not (Array.null inst.constraints) && Array.any constraintCanImprove inst.constraints) b
                          Nothing -> false
              in
                if not isPrim && not tryUniqueCtx && case mCls of
                  Nothing -> true
                  Just _ -> false
                then Nothing
                else Just { c, isPrim, mCls, tryUniqueCtx, ranFast: false, lastFastArgs: [], ranInst: false, lastInstArgs: [] }
          )
          wanteds
    in
      if Array.null initItems then Right st0
      else loop 32 initItems st0
  where
  loop
    :: Int
    -> Array { c :: TyConstraint, isPrim :: Boolean, mCls :: Maybe ClassInfo, tryUniqueCtx :: Boolean, ranFast :: Boolean, lastFastArgs :: Array Ty, ranInst :: Boolean, lastInstArgs :: Array Ty }
    -> UnifyState
    -> Either String UnifyState
  loop fuel items st =
    if fuel <= 0 || Array.null items then Right st
    else
      case foldl improveFastOne (Right { changed: false, st, out: emptyBuf }) items of
        Left err -> Left err
        Right fastRes ->
          if fastRes.out.len == 0 then Right fastRes.st
          else
            let fastItems = finishBuf fastRes.out
            in
              if fastRes.changed then
                loop (fuel - 1) fastItems fastRes.st
              else
                case foldl improveInstOne (Right { changed: false, st: fastRes.st, out: emptyBuf }) fastItems of
                  Left err -> Left err
                  Right instRes ->
                    if instRes.changed && instRes.out.len > 0 then
                      loop (fuel - 1) (finishBuf instRes.out) instRes.st
                    else
                      Right instRes.st

  hasAnyMeta :: Subst -> Array Ty -> Boolean
  hasAnyMeta subst = Array.any (hasFreeMeta subst)

  improveFastOne acc item = case acc of
    Left err -> Left err
    Right { changed: ch0, st, out } ->
      let
        rawW = item.c
      in
        if not (hasAnyMeta st.subst rawW.args) then
          Right { changed: ch0, st, out }
        else
          let
            curArgs = map (applySubst st.subst) rawW.args
          in
            if item.ranFast && curArgs == item.lastFastArgs then
              Right { changed: ch0, st, out: pushBuf out item }
            else
              let
                w = rawW { args = curArgs }
                finish chF stF =
                  let
                    afterArgs = if chF then map (applySubst stF.subst) rawW.args else curArgs
                    isDone = chF && not (hasAnyMeta stF.subst afterArgs)
                  in
                    Right
                      { changed: ch0 || chF
                      , st: stF
                      , out: if isDone then out else pushBuf out (item { ranFast = true, lastFastArgs = afterArgs })
                      }
              in
                -- 1. Built-in Prim.RowList.RowToList / Prim.Row.* / Prim.Symbol.* / Prim.Int.* improvement
                case (if item.isPrim then improvePrimConstraint span expGivens w st else Right (Tuple false st)) of
                  Left err -> Left err
                  Right (Tuple ch1 st1) ->
                    if ch1 && not (hasAnyMeta st1.subst w.args) then
                      finish ch1 st1
                    else
                      -- 2. Class functional dependency improvement against givens (always before global instances)
                      case item.mCls of
                        Nothing -> finish ch1 st1
                        Just cls ->
                          if Array.null expGivens then
                            finish ch1 st1
                          else
                            let w1 = if ch1 then w { args = map (applySubst st1.subst) w.args } else w
                            in case improveFromGivens span cls expGivens w1 st1 of
                              Left err -> Left err
                              Right (Tuple ch2 st2) ->
                                finish (ch1 || ch2) st2

  improveInstOne acc item = case acc of
    Left err -> Left err
    Right { changed: ch0, st, out } ->
      case item.mCls of
        Nothing ->
          if not item.tryUniqueCtx then
            Right { changed: ch0, st, out: pushBuf out item }
          else
            let rawW = item.c
            in
              if not (hasAnyMeta st.subst rawW.args) then
                Right { changed: ch0, st, out }
              else
                let curArgs = map (applySubst st.subst) rawW.args
                in
                  if item.ranInst && curArgs == item.lastInstArgs then
                    Right { changed: ch0, st, out: pushBuf out item }
                  else
                    let
                      w = rawW { args = curArgs }
                      finish chF stF =
                        let
                          afterArgs = if chF then map (applySubst stF.subst) rawW.args else curArgs
                          isDone = chF && not (hasAnyMeta stF.subst afterArgs)
                        in
                          Right
                            { changed: ch0 || chF
                            , st: stF
                            , out: if isDone then out else pushBuf out (item { ranInst = true, lastInstArgs = afterArgs })
                            }
                    in
                      case improveFromUniqueInstanceContext depth span classMap expGivens instances w st of
                        Left err -> Left err
                        Right (Tuple ch3 st3) -> finish ch3 st3
        Just cls ->
          let
            rawW = item.c
          in
            if not (hasAnyMeta st.subst rawW.args) then
              Right { changed: ch0, st, out }
            else
              let
                curArgs = map (applySubst st.subst) rawW.args
              in
                if item.ranInst && curArgs == item.lastInstArgs then
                  Right { changed: ch0, st, out: pushBuf out item }
                else
                  let
                    w = rawW { args = curArgs }
                    finish chF stF =
                      let
                        afterArgs = if chF then map (applySubst stF.subst) rawW.args else curArgs
                        isDone = chF && not (hasAnyMeta stF.subst afterArgs)
                      in
                        Right
                          { changed: ch0 || chF
                          , st: stF
                          , out: if isDone then out else pushBuf out (item { ranInst = true, lastInstArgs = afterArgs })
                          }
                  in
                    case improveFromInstances depth span classMap expGivens cls instances w st of
                      Left err -> Left err
                      Right (Tuple ch3 st3) ->
                        finish ch3 st3

-- | Built-in Prim.* improvement. Precondition: `w.args` already has `st.subst` applied.
improvePrimConstraint :: SourceSpan -> Array GivenDict -> TyConstraint -> UnifyState -> Either String (Tuple Boolean UnifyState)
improvePrimConstraint span expGivens w st = case w.classFqn of
  [ "Prim", "RowList", "RowToList" ] -> case w.args of
    [ TRow fields Nothing, listArg ] ->
      let
        sorted = sortFieldsByName fields
        computed =
          foldr
            (\(Tuple k v) acc -> TAdt [ "Prim", "RowList", "Cons" ] [ TAdt [ "Prim", "Symbol", k ] [], v, acc ])
            (TAdt [ "Prim", "RowList", "Nil" ] [])
            sorted
      in
        if listArg == computed then Right (Tuple false st)
        else do
          st' <- unify span listArg computed st
          Right (Tuple true st')
    _ -> Right (Tuple false st)
  [ "Prim", "Row", "Nub" ] -> case w.args of
    [ origRaw, nubbed ] ->
      case flattenRow origRaw of
        TRow fs Nothing ->
          let deduped = TRow (dedupFields fs) Nothing
          in
            if nubbed == deduped then Right (Tuple false st)
            else do
              st' <- unify span nubbed deduped st
              let
                changed =
                  applySubst st'.subst origRaw /= origRaw
                    || applySubst st'.subst nubbed /= nubbed
              Right (Tuple changed st')
        _ -> Right (Tuple false st)
    _ -> Right (Tuple false st)
  [ "Prim", "Row", "Cons" ] -> case w.args of
    [ TAdt [ "Prim", "Symbol", lbl ] [], focusTy, tailTy, rowTy ] ->
      case rowTy of
        TRow fs mTl ->
          case extractField lbl fs of
            Just { val, rest } ->
              let
                restRow = TRow rest mTl
                needF = focusTy /= val
                needT = tailTy /= restRow
              in
                if not needF && not needT then Right (Tuple false st)
                else do
                  st1 <- if needF then unify span focusTy val st else Right st
                  st2 <- if needT then unify span tailTy restRow st1 else Right st1
                  Right (Tuple true st2)
            Nothing -> Right (Tuple false st)
        TMeta _ ->
          case tailTy of
            TRow fs mTl -> do
              st' <- unify span rowTy (TRow (Array.cons (Tuple lbl focusTy) fs) mTl) st
              Right (Tuple true st')
            _ -> Right (Tuple false st)
        _ -> Right (Tuple false st)
    _ -> Right (Tuple false st)
  [ "Prim", "Row", "Union" ] -> case w.args of
    [ lArg, rArg, uArg ] ->
      let
        l = flattenRow lArg
        r = flattenRow rArg
        u = flattenRow uArg
        didChange st' =
          applySubst st'.subst lArg /= lArg
            || applySubst st'.subst rArg /= rArg
            || applySubst st'.subst uArg /= uArg
        unifyTarget target expected =
          if expected == target then Right (Tuple false st)
          else do
            st' <- unify span target expected st
            Right (Tuple (didChange st') st')
        leftCanBeClosed = case l of
          TMeta _ -> true
          TRow _ (Just (TMeta _)) -> true
          _ -> false
      in case Tuple l (Tuple r u) of
        -- 1. Left-right -> union (only when left is a closed row, preserving left-to-right duplicate label order)
        Tuple (TRow fs1 Nothing) (Tuple (TRow fs2 mTl) _) ->
          unifyTarget uArg (flattenRow (TRow (fs1 <> fs2) mTl))
        Tuple (TRow fs1 Nothing) (Tuple (TRigid _) _) ->
          unifyTarget uArg (flattenRow (TRow fs1 (Just r)))
        -- 2. Left-union -> right (only when left is a closed row and right is a meta)
        Tuple (TRow fs1 Nothing) (Tuple (TMeta _) (TRow fsU mTl)) ->
          if Array.null fs1 then
            unifyTarget rArg u
          else case subtractAndUnifyFieldsStrict span fs1 fsU st of
            Left err -> Left err
            Right (Just (Tuple removed st1)) -> do
              st' <- unify span rArg (flattenRow (TRow removed mTl)) st1
              Right (Tuple (didChange st') st')
            Right Nothing ->
              case mTl of
                Just (TMeta _) -> Right (Tuple false st)
                _ -> Left (spanPrefix span <> "cannot solve Prim.Row.Union: missing left row labels in union row")
        Tuple (TRow fs1 Nothing) (Tuple (TMeta _) (TRigid _)) ->
          if Array.null fs1 then
            unifyTarget rArg u
          else
            Left (spanPrefix span <> "cannot solve Prim.Row.Union: non-empty left row cannot union to rigid row")
        -- 3. Right-union -> left (only when right and union have matching tails, yielding a closed left row)
        _ | leftCanBeClosed ->
          case rowTailParts r, rowTailParts u of
            Just rp, Just up | rowTailsMatch st.subst rp.tail up.tail ->
              case subtractAndUnifyFieldsRightStrict span rp.fs up.fs st of
                Left err -> Left err
                Right (Just (Tuple removed st1)) -> do
                  st' <- unify span lArg (TRow removed Nothing) st1
                  Right (Tuple (didChange st') st')
                Right Nothing ->
                  Right (Tuple false st)
            _, _ -> Right (Tuple false st)
        _ -> Right (Tuple false st)
    _ -> Right (Tuple false st)
  [ "Prim", "Symbol", "Cons" ] -> case w.args of
    [ headArg, tailArg, symArg ] ->
      case symArg of
        TAdt [ "Prim", "Symbol", s ] [] ->
          if s == "" then Right (Tuple false st)
          else
            let
              hTy = TAdt [ "Prim", "Symbol", SCU.take 1 s ] []
              tTy = TAdt [ "Prim", "Symbol", SCU.drop 1 s ] []
              needH = headArg /= hTy
              needT = tailArg /= tTy
            in
              if not needH && not needT then Right (Tuple false st)
              else do
                st1 <- if needH then unify span headArg hTy st else Right st
                st2 <- if needT then unify span tailArg tTy st1 else Right st1
                Right (Tuple true st2)
        _ -> case Tuple headArg tailArg of
          Tuple (TAdt [ "Prim", "Symbol", h ] []) (TAdt [ "Prim", "Symbol", t ] []) | h /= "" ->
            let computed = TAdt [ "Prim", "Symbol", h <> t ] []
            in
              if symArg == computed then Right (Tuple false st)
              else do
                st' <- unify span symArg computed st
                Right (Tuple true st')
          _ -> Right (Tuple false st)
    _ -> Right (Tuple false st)
  [ "Prim", "Symbol", "Append" ] -> case w.args of
    [ TAdt [ "Prim", "Symbol", s1 ] [], TAdt [ "Prim", "Symbol", s2 ] [], bothArg ] ->
      let computed = TAdt [ "Prim", "Symbol", s1 <> s2 ] []
      in
        if bothArg == computed then Right (Tuple false st)
        else do
          st' <- unify span bothArg computed st
          Right (Tuple true st')
    [ TAdt [ "Prim", "Symbol", s1 ] [], rightArg, TAdt [ "Prim", "Symbol", both ] [] ] ->
      let n1 = SCU.length s1
      in
        if SCU.length both >= n1 && SCU.take n1 both == s1 then
          let computed = TAdt [ "Prim", "Symbol", SCU.drop n1 both ] []
          in
            if rightArg == computed then Right (Tuple false st)
            else do
              st' <- unify span rightArg computed st
              Right (Tuple true st')
        else
          Left ("type error: cannot solve Prim.Symbol.Append \"" <> s1 <> "\" _ \"" <> both <> "\"")
    [ leftArg, TAdt [ "Prim", "Symbol", s2 ] [], TAdt [ "Prim", "Symbol", both ] [] ] ->
      let
        n2 = SCU.length s2
        nb = SCU.length both
      in
        if nb >= n2 && SCU.drop (nb - n2) both == s2 then
          let computed = TAdt [ "Prim", "Symbol", SCU.take (nb - n2) both ] []
          in
            if leftArg == computed then Right (Tuple false st)
            else do
              st' <- unify span leftArg computed st
              Right (Tuple true st')
        else
          Left ("type error: cannot solve Prim.Symbol.Append _ \"" <> s2 <> "\" \"" <> both <> "\"")
    _ -> Right (Tuple false st)
  [ "Prim", "Symbol", "Compare" ] -> case w.args of
    [ TAdt [ "Prim", "Symbol", s1 ] [], TAdt [ "Prim", "Symbol", s2 ] [], ordArg ] ->
      let
        ordCtor = if s1 < s2 then "LT" else if s1 > s2 then "GT" else "EQ"
        computed = TAdt [ "Prim", "Ordering", ordCtor ] []
      in
        if ordArg == computed then Right (Tuple false st)
        else do
          st' <- unify span ordArg computed st
          Right (Tuple true st')
    _ -> Right (Tuple false st)
  [ "Prim", "Int", "ToString" ] -> case w.args of
    [ TAdt [ "Prim", "Int", digits ] [], symArg ] ->
      let computed = TAdt [ "Prim", "Symbol", digits ] []
      in
        if symArg == computed then Right (Tuple false st)
        else do
          st' <- unify span symArg computed st
          Right (Tuple true st')
    _ -> Right (Tuple false st)
  [ "Data", "Reflectable", "Reflectable" ] -> case w.args of
    [ vArg, tArg ] ->
      let
        mTarget = case vArg of
          TAdt [ "Prim", "Symbol", _ ] [] -> Just TString
          TAdt [ "Prim", "Boolean", b ] [] | b == "True" || b == "False" -> Just TBoolean
          TAdt [ "Prim", "Ordering", o ] [] | o == "LT" || o == "EQ" || o == "GT" -> Just (TAdt [ "Data", "Ordering", "Ordering" ] [])
          TAdt [ "Prim", "Int", digits ] [] -> case Int.fromString digits of
            Just _ -> Just TInt
            Nothing -> Nothing
          _ -> Nothing
      in case mTarget of
        Just targetTy | tArg /= targetTy -> do
          st' <- unify span tArg targetTy st
          Right (Tuple true st')
        _ -> Right (Tuple false st)
    _ -> Right (Tuple false st)
  [ "Prim", "Int", "Add" ] -> case w.args of
    [ aArg, bArg, cArg ] -> case aArg, bArg, cArg of
      TAdt [ "Prim", "Int", aStr ] [], TAdt [ "Prim", "Int", bStr ] [], _ ->
        case Int.fromString aStr, Int.fromString bStr of
          Just a, Just b ->
            let computed = TAdt [ "Prim", "Int", show (a + b) ] []
            in
              if cArg == computed then Right (Tuple false st)
              else do
                st' <- unify span cArg computed st
                Right (Tuple true st')
          _, _ -> Right (Tuple false st)
      TAdt [ "Prim", "Int", aStr ] [], _, TAdt [ "Prim", "Int", cStr ] [] ->
        case Int.fromString aStr, Int.fromString cStr of
          Just a, Just c ->
            let computed = TAdt [ "Prim", "Int", show (c - a) ] []
            in
              if bArg == computed then Right (Tuple false st)
              else do
                st' <- unify span bArg computed st
                Right (Tuple true st')
          _, _ -> Right (Tuple false st)
      _, TAdt [ "Prim", "Int", bStr ] [], TAdt [ "Prim", "Int", cStr ] [] ->
        case Int.fromString bStr, Int.fromString cStr of
          Just b, Just c ->
            let computed = TAdt [ "Prim", "Int", show (c - b) ] []
            in
              if aArg == computed then Right (Tuple false st)
              else do
                st' <- unify span aArg computed st
                Right (Tuple true st')
          _, _ -> Right (Tuple false st)
      _, _, _ -> Right (Tuple false st)
    _ -> Right (Tuple false st)
  [ "Prim", "Int", "Mul" ] -> case w.args of
    [ TAdt [ "Prim", "Int", aStr ] [], TAdt [ "Prim", "Int", bStr ] [], cArg ] ->
      case Int.fromString aStr, Int.fromString bStr of
        Just a, Just b ->
          let computed = TAdt [ "Prim", "Int", show (a * b) ] []
          in
            if cArg == computed then Right (Tuple false st)
            else do
              st' <- unify span cArg computed st
              Right (Tuple true st')
        _, _ -> Right (Tuple false st)
    _ -> Right (Tuple false st)
  [ "Prim", "Int", "Compare" ] -> case w.args of
    [ aArg, bArg, ordArg ] ->
      case solveIntCompare expGivens aArg bArg of
        Just ordCtor ->
          let computed = TAdt [ "Prim", "Ordering", ordCtor ] []
          in
            if ordArg == computed then Right (Tuple false st)
            else do
              st' <- unify span ordArg computed st
              Right (Tuple true st')
        Nothing -> Right (Tuple false st)
    _ -> Right (Tuple false st)
  _ -> Right (Tuple false st)

subtractAndUnifyFieldsStrict
  :: SourceSpan
  -> Array (Tuple String Ty)
  -> Array (Tuple String Ty)
  -> UnifyState
  -> Either String (Maybe (Tuple (Array (Tuple String Ty)) UnifyState))
subtractAndUnifyFieldsStrict span toRemove fields st0 =
  foldl
    (\acc (Tuple k v) -> case acc of
      Left err -> Left err
      Right Nothing -> Right Nothing
      Right (Just (Tuple rem st)) -> case extractField k rem of
        Just r -> do
          st' <- unify span v r.val st
          Right (Just (Tuple r.rest st'))
        Nothing -> Right Nothing
    )
    (Right (Just (Tuple fields st0)))
    toRemove

-- | Subtract right-hand union fields from `fields` matching from the right,
-- | preserving PureScript's left-biased duplicate-label order (`u = l <> r`).
subtractAndUnifyFieldsRightStrict
  :: SourceSpan
  -> Array (Tuple String Ty)
  -> Array (Tuple String Ty)
  -> UnifyState
  -> Either String (Maybe (Tuple (Array (Tuple String Ty)) UnifyState))
subtractAndUnifyFieldsRightStrict span toRemove fields st0 =
  foldl
    (\acc (Tuple k v) -> case acc of
      Left err -> Left err
      Right Nothing -> Right Nothing
      Right (Just (Tuple rem st)) -> case extractFieldLast k rem of
        Just r -> do
          st' <- unify span v r.val st
          Right (Just (Tuple r.rest st'))
        Nothing -> Right Nothing
    )
    (Right (Just (Tuple fields st0)))
    (Array.reverse toRemove)

rowTailParts :: Ty -> Maybe { fs :: Array (Tuple String Ty), tail :: Maybe Ty }
rowTailParts = case _ of
  TRow fs mTl -> Just { fs, tail: mTl }
  TRigid v -> Just { fs: [], tail: Just (TRigid v) }
  _ -> Nothing

rowTailsMatch :: Subst -> Maybe Ty -> Maybe Ty -> Boolean
rowTailsMatch subst t1 t2 = case t1, t2 of
  Nothing, Nothing -> true
  Just a, Just b ->
    case a, b of
      TMeta m1, TMeta m2 -> m1 == m2
      _, _ -> not (hasFreeMeta subst a) && not (hasFreeMeta subst b) && tyEqRow a b
  _, _ -> false

subtractFieldsLeftExact :: Array (Tuple String Ty) -> Array (Tuple String Ty) -> Maybe (Array (Tuple String Ty))
subtractFieldsLeftExact toRemove fields =
  foldl
    (\acc (Tuple k v) -> case acc of
      Nothing -> Nothing
      Just rem -> case extractField k rem of
        Just r | tyEqRow v r.val -> Just r.rest
        _ -> Nothing
    )
    (Just fields)
    toRemove

validateRowUnion :: Array GivenDict -> Ty -> Ty -> Ty -> Boolean
validateRowUnion givens l r u = case l, r, u of
  TAny, _, _ -> true
  _, TAny, _ -> true
  _, _, TAny -> true
  TRow fs1 Nothing, _, _ ->
    tyEqRow (flattenRow (TRow fs1 (Just r))) u
  TRow fsL (Just tlL), _, TRow fsU mTlU | not (Array.null fsL) ->
    case subtractFieldsLeftExact fsL fsU of
      Nothing -> false
      Just remU ->
        let
          reduced =
            { classFqn: [ "Prim", "Row", "Union" ]
            , args: [ tlL, r, flattenRow (TRow remU mTlU) ]
            }
        in
          Array.any (\g -> constraintEqRow g.constraint reduced) givens
  _, _, _ -> false

sortFieldsByName :: Array (Tuple String Ty) -> Array (Tuple String Ty)
sortFieldsByName xs =
  let len = Array.length xs
  in
    if len <= 1 || isSorted 1 then xs
    else mergeSort xs
  where
  isSorted i =
    if i >= Array.length xs then true
    else case Tuple (Array.index xs (i - 1)) (Array.index xs i) of
      Tuple (Just (Tuple k1 _)) (Just (Tuple k2 _)) ->
        if k1 <= k2 then isSorted (i + 1) else false
      _ -> true

  mergeSort arr =
    let n = Array.length arr
    in
      if n <= 1 then arr
      else
        let
          mid = n / 2
          left = mergeSort (Array.slice 0 mid arr)
          right = mergeSort (Array.slice mid n arr)
        in
          merge left right 0 0 emptyBuf

  merge l r i j out =
    case Tuple (Array.index l i) (Array.index r j) of
      Tuple Nothing Nothing -> finishBuf out
      Tuple (Just _) Nothing -> finishBuf out <> Array.slice i (Array.length l) l
      Tuple Nothing (Just _) -> finishBuf out <> Array.slice j (Array.length r) r
      Tuple (Just a@(Tuple ka _)) (Just b@(Tuple kb _)) ->
        if ka <= kb then merge l r (i + 1) j (pushBuf out a)
        else merge l r i (j + 1) (pushBuf out b)

flattenRow :: Ty -> Ty
flattenRow = case _ of
  TRow fs (Just tl) -> case flattenRow tl of
    TRow more deep ->
      let combined = fs <> more
      in case deep of
        Just d | Array.null combined -> d
        _ -> TRow combined deep
    tl' ->
      if Array.null fs then tl' else TRow fs (Just tl')
  other -> other

dedupFields :: Array (Tuple String Ty) -> Array (Tuple String Ty)
dedupFields xs =
  finishBuf
    (foldl
      (\acc pair@(Tuple k _) ->
        if Set.member k acc.seen then acc
        else { seen: Set.insert k acc.seen, out: pushBuf acc.out pair }
      )
      { seen: Set.empty, out: emptyBuf }
      xs
    ).out

extractField :: String -> Array (Tuple String Ty) -> Maybe { val :: Ty, rest :: Array (Tuple String Ty) }
extractField target fs = go fs []
  where
  go rem prefix = case Array.uncons rem of
    Nothing -> Nothing
    Just { head: pair@(Tuple k v), tail } ->
      if k == target then Just { val: v, rest: prefix <> tail }
      else go tail (Array.snoc prefix pair)

extractFieldLast :: String -> Array (Tuple String Ty) -> Maybe { val :: Ty, rest :: Array (Tuple String Ty) }
extractFieldLast target fs = go (Array.length fs - 1)
  where
  go i
    | i < 0 = Nothing
    | otherwise = case Array.index fs i of
        Just (Tuple k v) | k == target ->
          Just { val: v, rest: Array.slice 0 i fs <> Array.slice (i + 1) (Array.length fs) fs }
        _ -> go (i - 1)

improveFromGivens
  :: SourceSpan
  -> ClassInfo
  -> Array GivenDict
  -> TyConstraint
  -> UnifyState
  -> Either String (Tuple Boolean UnifyState)
improveFromGivens span cls expGivens w st0 =
  foldl stepGiven (Right (Tuple false st0)) expGivens
  where
  stepGiven acc g = case acc of
    Left err -> Left err
    Right (Tuple ch st) ->
      if g.constraint.classFqn /= w.classFqn || Array.length g.constraint.args /= Array.length w.args then
        Right (Tuple ch st)
      else
        foldl (stepFd g.constraint) (Right (Tuple ch st)) cls.fundeps

  stepFd gC acc fd = case acc of
    Left err -> Left err
    Right (Tuple ch st) ->
      let
        lhsMatch =
          Array.all
            (\i -> case Tuple (Array.index w.args i) (Array.index gC.args i) of
              Tuple (Just wa) (Just ga) ->
                let waZ = applySubst st.subst wa
                in case ga of
                  TAny -> case waZ of
                    TAny -> true
                    TMeta _ -> true
                    _ -> false
                  _ -> tyEqRow waZ ga
              _ -> false
            )
            fd.lhs
      in
        if not lhsMatch then Right (Tuple ch st)
        else
          foldl
            (\a j -> case a of
              Left err -> Left err
              Right (Tuple c s) -> case Tuple (Array.index w.args j) (Array.index gC.args j) of
                Tuple (Just wa) (Just ga) ->
                  let waZ = applySubst s.subst wa
                  in
                    if tyEqRow waZ ga then Right (Tuple c s)
                    else do
                      s' <- unify span waZ ga s
                      Right (Tuple true s')
                _ -> Right (Tuple c s)
            )
            (Right (Tuple ch st))
            fd.rhs

improveFromInstances
  :: Int
  -> SourceSpan
  -> Map String ClassInfo
  -> Array GivenDict
  -> ClassInfo
  -> InstanceIndex
  -> TyConstraint
  -> UnifyState
  -> Either String (Tuple Boolean UnifyState)
improveFromInstances depth span classMap expGivens cls instances w st0 =
  if Array.null cls.fundeps then Right (Tuple false st0)
  else case Map.lookup (fqnKey w.classFqn) instances of
    Nothing -> Right (Tuple false st0)
    Just classBucket -> foldl (stepFd classBucket) (Right (Tuple false st0)) cls.fundeps
  where
  wArgLen = Array.length w.args

  hasFreeMetaFast st ty = hasFreeMeta st.subst ty

  applySubstFast st ty = applySubst st.subst ty

  lhsHeadsCompatAt lhsIdxs instArgs actuals = go 0
    where
    len = Array.length lhsIdxs
    go i =
      if i >= len then true
      else case Array.index lhsIdxs i of
        Nothing -> false
        Just idx -> case Array.index instArgs idx, Array.index actuals i of
          Just p, Just a -> case tyHeadKey p, tyHeadKey a of
            Just hp, Just ha -> if hp == ha then go (i + 1) else false
            _, _ -> go (i + 1)
          _, _ -> false

  matchInstForFd st fd lhsActuals inst =
    if Array.length inst.args /= wArgLen || inst.classFqn /= w.classFqn then
      Nothing
    else if not (lhsHeadsCompatAt fd.lhs inst.args lhsActuals) then
      Nothing
    else
      let
        lhsPats = Array.mapMaybe (\i -> Array.index inst.args i) fd.lhs
      in
        if Array.length lhsPats /= Array.length lhsActuals then
          Nothing
        else
          case matchConstraintArgs inst.typeVars lhsPats lhsActuals of
            Nothing -> Nothing
            Just varMap | not (varKindsMatch inst.varKinds varMap) -> Nothing
            Just varMap ->
              let
                varMapSeeded =
                  foldl
                    (\m j -> case Tuple (Array.index inst.args j) (Array.index w.args j) of
                      Tuple (Just (TRigid v)) (Just wa)
                        | Array.elem v inst.typeVars && not (Map.member v m) ->
                            let waZ = applySubstFast st wa
                            in if not (hasFreeMetaFast st waZ) then Map.insert v waZ m else m
                      _ -> m
                    )
                    varMap
                    fd.rhs
                Tuple { fullMap, freshIds } stWithFresh =
                  foldl
                    (\(Tuple r s) v ->
                      if Map.member v r.fullMap then Tuple r s
                      else case freshMeta s of
                        Tuple fm s' ->
                          let
                            fid = case fm of
                              TMeta n -> Set.insert n r.freshIds
                              _ -> r.freshIds
                          in
                            Tuple { fullMap: Map.insert v fm r.fullMap, freshIds: fid } s'
                    )
                    (Tuple { fullMap: varMapSeeded, freshIds: Set.empty } st)
                    inst.typeVars
                nonRhsCompat =
                  if Array.length fd.lhs + Array.length fd.rhs >= wArgLen then true
                  else
                    case foldl
                      (\acc (Tuple idx wa) -> case acc of
                        Left e -> Left e
                        Right sCheck ->
                          if Array.elem idx fd.rhs || Array.elem idx fd.lhs then Right sCheck
                          else case Array.index inst.args idx of
                            Just ia ->
                              unify span (applySubstFast sCheck wa) (substRigid fullMap ia) sCheck
                            Nothing -> Right sCheck
                      )
                      (Right stWithFresh)
                      (Array.mapWithIndex Tuple w.args) of
                      Right _ -> true
                      Left _ -> false
              in
                if not nonRhsCompat then Nothing
                else Just { inst, fullMap, freshIds, stWithFresh }

  tyMentionsFresh :: Set Int -> Map String Ty -> Ty -> Boolean
  tyMentionsFresh freshIds fullMap = go
    where
    go = case _ of
      TRigid v -> case Map.lookup v fullMap of
        Just (TMeta n) -> Set.member n freshIds
        _ -> false
      TArray e -> go e
      TAdt _ args -> Array.any go args
      TApp c args -> go c || Array.any go args
      TFunc a b -> go a || go b
      TRecord r -> go r
      TRow fs mTl ->
        Array.any (\(Tuple _ t) -> go t) fs
          || case mTl of
            Nothing -> false
            Just tl -> go tl
      TForall _ _ b -> go b
      TConstrained cs b ->
        go b || Array.any (\c -> Array.any go c.args) cs
      _ -> false

  evalCand lhsHasMetas fd m =
    let
      rhsUsesFresh =
        not (Set.isEmpty m.freshIds)
          && Array.any
            (\j -> case Array.index m.inst.args j of
              Just ia -> tyMentionsFresh m.freshIds m.fullMap ia
              Nothing -> false
            )
            fd.rhs
      stAfterSub =
        if depth > 1 && not (Set.isEmpty m.freshIds) && not (Array.null m.inst.constraints) && (lhsHasMetas || rhsUsesFresh) then
          let subWanteds = map (substRigidConstraint m.fullMap) m.inst.constraints
          in case improveConstraintsDepth (depth - 1) span classMap expGivens instances subWanteds m.stWithFresh of
            Right sSub -> sSub
            Left _ -> m.stWithFresh
        else
          m.stWithFresh
      rhsTargets =
        Array.mapMaybe
          (\j -> map (\ia -> applySubst stAfterSub.subst (substRigid m.fullMap ia)) (Array.index m.inst.args j))
          fd.rhs
    in
      { inst: m.inst, fullMap: m.fullMap, freshIds: m.freshIds, stAfterSub, rhsTargets }

  countVarInTy :: String -> Ty -> Int
  countVarInTy target = go
    where
    go = case _ of
      TRigid v -> if v == target then 1 else 0
      TArray e -> go e
      TAdt _ args -> foldl (\n a -> n + go a) 0 args
      TApp c args -> foldl (\n a -> n + go a) (go c) args
      TFunc a b -> go a + go b
      TRecord r -> go r
      TRow fs mTl ->
        let nFs = foldl (\n (Tuple _ t) -> n + go t) 0 fs
        in case mTl of
          Nothing -> nFs
          Just tl -> nFs + go tl
      TForall vs _ b -> if Array.elem target vs then 0 else go b
      TConstrained cs b ->
        foldl (\n c -> foldl (\m a -> m + go a) n c.args) (go b) cs
      _ -> 0

  applyCandidate ch stBefore fd cand =
    let
      loneFreshIds =
        foldl
          (\acc v -> case Map.lookup v cand.fullMap of
            Just (TMeta n) | Set.member n cand.freshIds ->
              let occs = foldl (\k a -> k + countVarInTy v a) 0 cand.inst.args
              in if occs <= 1 then Set.insert n acc else acc
            _ -> acc
          )
          Set.empty
          cand.inst.typeVars
      res =
        foldl
          (\a j -> case a of
            Left err -> Left err
            Right s -> case Tuple (Array.index w.args j) (Array.index cand.inst.args j) of
              Tuple (Just wa) (Just ia) ->
                let
                  waZ = applySubstFast s wa
                  target = applySubstFast s (substRigid cand.fullMap ia)
                  isLoneFresh = case target of
                    TMeta n -> Set.member n loneFreshIds
                    _ -> false
                  isSharedFresh = case target of
                    TMeta n -> Set.member n cand.freshIds && not isLoneFresh
                    _ -> false
                  hasOuterMeta =
                    hasFreeMetaFast s waZ
                      || hasOuterFreeMeta s.subst cand.freshIds target
                in
                  if isLoneFresh || waZ == target then
                    Right s
                  else if isSharedFresh then
                    unify span target waZ s
                  else if hasOuterMeta then
                    unify span waZ target s
                  else
                    Right s
              _ -> Right s
          )
          (Right cand.stAfterSub)
          fd.rhs
    in
      case res of
        Left err -> Left err
        Right sFinal ->
          if Map.size sFinal.subst == Map.size stBefore.subst then
            Right (Tuple ch stBefore)
          else
            let
              beforeArgs = map (applySubstFast stBefore) w.args
              afterArgs = map (applySubstFast sFinal) w.args
            in
              if afterArgs /= beforeArgs then
                Right (Tuple true sFinal)
              else
                Right (Tuple ch stBefore)

  lhsSubsumes fd instA instB =
    let
      aPats = Array.mapMaybe (\i -> Array.index instA.args i) fd.lhs
      bPats = Array.mapMaybe (\i -> Array.index instB.args i) fd.lhs
    in
      Array.length aPats == Array.length fd.lhs
        && Array.length bPats == Array.length fd.lhs
        && case matchConstraintArgs instA.typeVars aPats bPats of
          Just _ -> true
          Nothing -> false

  isViableUnmatched st fd curArgs lhsActuals inst =
    if Array.length inst.args /= wArgLen || inst.classFqn /= w.classFqn then
      false
    else if not (lhsHeadsCompatAt fd.lhs inst.args lhsActuals) then
      false
    else
      let
        lhsPats = Array.mapMaybe (\i -> Array.index inst.args i) fd.lhs
      in
        if Array.length lhsPats /= Array.length lhsActuals then
          false
        else
          case matchConstraintArgs inst.typeVars lhsPats lhsActuals of
            Just _ -> false
            Nothing ->
                let
                  Tuple freshMap stF =
                    foldl
                      (\(Tuple m s) v -> case freshMeta s of
                        Tuple fm s' -> Tuple (Map.insert v fm m) s'
                      )
                      (Tuple Map.empty st)
                      inst.typeVars
                in
                  case foldl
                    (\acc (Tuple idx wa) -> case acc of
                      Left e -> Left e
                      Right sCheck ->
                        if Array.elem idx fd.rhs then Right sCheck
                        else case Array.index inst.args idx of
                          Just ia ->
                            unify span (applySubstFast sCheck wa) (substRigid freshMap ia) sCheck
                          Nothing -> Right sCheck
                    )
                    (Right stF)
                    (Array.mapWithIndex Tuple curArgs) of
                    Right _ -> true
                    Left _ -> false

  headsSubsumable patsA patsB = go 0
    where
    len = Array.length patsA
    go i =
      if i >= len then true
      else case Tuple (Array.index patsA i) (Array.index patsB i) of
        Tuple (Just pa) (Just pb) -> case Tuple (tyHeadKey pa) (tyHeadKey pb) of
          Tuple (Just ha) (Just hb) -> if ha == hb then go (i + 1) else false
          Tuple (Just _) Nothing -> false
          _ -> go (i + 1)
        _ -> false

  stepFd classBucket acc fd = case acc of
    Left err -> Left err
    Right (Tuple ch st) ->
      let
        curArgs = if ch then map (applySubstFast st) w.args else w.args
        lhsActuals = Array.mapMaybe (\i -> Array.index curArgs i) fd.lhs
        rhsHasMetas =
          Array.any
            (\j -> case Array.index curArgs j of
              Just a -> hasFreeMetaFast st a
              Nothing -> false
            )
            fd.rhs
        lhsHasMetas = Array.any (hasFreeMetaFast st) lhsActuals
      in
        if not rhsHasMetas && not lhsHasMetas then Right (Tuple ch st)
        else
          let
            matchCands = lookupMatchingInBucketForFd curArgs fd.lhs classBucket
            matched0 =
              if Array.length lhsActuals /= Array.length fd.lhs || Array.null matchCands then []
              else
                foldl
                  (\cs inst -> case matchInstForFd st fd lhsActuals inst of
                    Nothing -> cs
                    Just c -> Array.snoc cs c
                  )
                  []
                  matchCands
          in
            if Array.null matched0 then Right (Tuple ch st)
            else
              let
                matchesNonRhs inst =
                  if Array.length fd.lhs + Array.length fd.rhs >= wArgLen then true
                  else
                    let
                      nonRhsPairs =
                        Array.mapMaybe
                          (\(Tuple idx wa) ->
                            if Array.elem idx fd.rhs then Nothing
                            else map (\ia -> Tuple ia wa) (Array.index inst.args idx)
                          )
                          (Array.mapWithIndex Tuple curArgs)
                      pats = map (\(Tuple p _) -> p) nonRhsPairs
                      acts = map (\(Tuple _ a) -> a) nonRhsPairs
                    in
                      case matchConstraintArgs inst.typeVars pats acts of
                        Just vm -> varKindsMatch inst.varKinds vm
                        Nothing -> false
                matched =
                  if Array.length matched0 <= 1 then matched0
                  else
                    Array.filter
                      (\c ->
                        not
                          (Array.any
                            (\other ->
                              if sameInstanceChain other.inst c.inst then
                                other.inst.chainIndex < c.inst.chainIndex && matchesNonRhs other.inst
                              else
                                lhsSubsumes fd c.inst other.inst && not (lhsSubsumes fd other.inst c.inst)
                            )
                            matched0
                          )
                      )
                      matched0
                chainUnblocked =
                  Array.filter
                    (\c ->
                      if c.inst.chainIndex <= 0 then true
                      else
                        let earlier = lookupEarlierInChain c.inst classBucket
                        in Array.all (\u -> matchInstForFdChain fd u curArgs == MS_Apart) earlier
                    )
                    matched
                unblockedMatched =
                  if not lhsHasMetas then chainUnblocked
                  else
                    let
                      allCands = lookupInstancesInBucketForFd curArgs fd.lhs classBucket
                    in
                      Array.filter
                        (\c ->
                          let
                            cLhsPats = Array.mapMaybe (\i -> Array.index c.inst.args i) fd.lhs
                            cLhsOk = Array.length cLhsPats == Array.length fd.lhs
                          in
                            not
                              (cLhsOk
                                && Array.any
                                  (\u ->
                                    if (u.name == c.inst.name && u.modName == c.inst.modName) || sameInstanceChain u c.inst then false
                                    else
                                      let uLhsPats = Array.mapMaybe (\i -> Array.index u.args i) fd.lhs
                                      in
                                        Array.length uLhsPats == Array.length fd.lhs
                                          && headsSubsumable cLhsPats uLhsPats
                                          && case matchConstraintArgs c.inst.typeVars cLhsPats uLhsPats of
                                            Nothing -> false
                                            Just _ ->
                                              not (lhsSubsumes fd u c.inst)
                                                && isViableUnmatched st fd curArgs lhsActuals u
                                  )
                                  allCands
                              )
                        )
                        chainUnblocked
              in
                if Array.null unblockedMatched then Right (Tuple ch st)
                else
                  let unblocked = map (evalCand lhsHasMetas fd) unblockedMatched
                  in
                    case Array.uncons unblocked of
                      Nothing -> Right (Tuple ch st)
                      Just { head: first, tail: rest } ->
                        if Array.null rest || Array.all (\c -> c.rhsTargets == first.rhsTargets) rest then
                          applyCandidate ch st fd first
                        else
                          Right (Tuple ch st)

data MatchStatus
  = MS_Match
  | MS_Unknown
  | MS_Apart

derive instance Eq MatchStatus

combineMatchStatus :: MatchStatus -> MatchStatus -> MatchStatus
combineMatchStatus a b = case a, b of
  MS_Apart, _ -> MS_Apart
  _, MS_Apart -> MS_Apart
  MS_Unknown, _ -> MS_Unknown
  _, MS_Unknown -> MS_Unknown
  MS_Match, MS_Match -> MS_Match

addMatchBind :: String -> Ty -> Map String (Array Ty) -> Map String (Array Ty)
addMatchBind k v m = case Map.lookup k m of
  Nothing -> Map.insert k [ v ] m
  Just xs -> Map.insert k (Array.snoc xs v) m

mergeMatchBinds :: Map String (Array Ty) -> Map String (Array Ty) -> Map String (Array Ty)
mergeMatchBinds m1 m2 =
  if Map.size m2 == 0 then m1
  else if Map.size m1 == 0 then m2
  else
    foldl
      (\acc (Tuple k vs) -> case Map.lookup k acc of
        Nothing -> Map.insert k vs acc
        Just xs -> Map.insert k (xs <> vs) acc
      )
      m1
      (Map.toUnfoldable m2 :: Array (Tuple String (Array Ty)))

isMetaOrRigid :: Ty -> Boolean
isMetaOrRigid = case _ of
  TMeta _ -> true
  TRigid _ -> true
  _ -> false

matchTyArrays3 :: Array String -> Array Ty -> Array Ty -> Int -> Map String (Array Ty) -> Tuple MatchStatus (Map String (Array Ty))
matchTyArrays3 instVars pats actuals offset m0 = go 0 MS_Match m0
  where
  len = Array.length pats
  go i st m =
    if i >= len || st == MS_Apart then Tuple st m
    else case Array.index pats i, Array.index actuals (offset + i) of
      Just p, Just a ->
        let Tuple st1 m1 = matchTy3 instVars p a m
        in go (i + 1) (combineMatchStatus st st1) m1
      _, _ -> Tuple MS_Apart m

matchTy3 :: Array String -> Ty -> Ty -> Map String (Array Ty) -> Tuple MatchStatus (Map String (Array Ty))
matchTy3 instVars pat actual m = case Tuple pat actual of
  Tuple (TRigid v) rhs | not (Array.null instVars) && Array.elem v instVars ->
    Tuple MS_Match (addMatchBind v rhs m)
  Tuple TAny _ -> Tuple MS_Match m
  Tuple _ TAny -> Tuple MS_Match m
  Tuple p a | isMetaOrRigid a ->
    if p == a then Tuple MS_Match m else Tuple MS_Unknown m
  Tuple TInt TInt -> Tuple MS_Match m
  Tuple TNumber TNumber -> Tuple MS_Match m
  Tuple TString TString -> Tuple MS_Match m
  Tuple TBoolean TBoolean -> Tuple MS_Match m
  Tuple TChar TChar -> Tuple MS_Match m
  Tuple TUnit TUnit -> Tuple MS_Match m
  Tuple (TArray p) (TArray a) -> matchTy3 instVars p a m
  Tuple (TFunc p1 p2) (TFunc a1 a2) ->
    let
      Tuple s1 m1 = matchTy3 instVars p1 a1 m
    in
      if s1 == MS_Apart then Tuple MS_Apart m1
      else
        let Tuple s2 m2 = matchTy3 instVars p2 a2 m1
        in Tuple (combineMatchStatus s1 s2) m2
  Tuple (TAdt f1 ps) (TAdt f2 as) ->
    if f1 == f2 && Array.length ps == Array.length as then
      matchTyArrays3 instVars ps as 0 m
    else
      Tuple MS_Apart m
  Tuple (TAdt _ ps) (TApp ac as) ->
    if Array.length ps >= Array.length as && isMetaOrRigid ac then
      let
        suffixPats = Array.drop (Array.length ps - Array.length as) ps
        Tuple stS m1 = matchTyArrays3 instVars suffixPats as 0 m
      in
        Tuple (combineMatchStatus MS_Unknown stS) m1
    else
      Tuple MS_Apart m
  Tuple (TApp pc ps) (TApp ac as) ->
    if Array.length as >= Array.length ps then
      let
        prefixLen = Array.length as - Array.length ps
        headActual =
          if prefixLen == 0 then ac
          else TApp ac (Array.take prefixLen as)
        Tuple s1 m1 = matchTy3 instVars pc headActual m
      in
        if s1 == MS_Apart then Tuple MS_Apart m1
        else
          let Tuple s2 m2 = matchTyArrays3 instVars ps as prefixLen m1
          in Tuple (combineMatchStatus s1 s2) m2
    else if isMetaOrRigid ac then
      Tuple MS_Unknown m
    else
      Tuple MS_Apart m
  Tuple (TApp (TRigid v) [ p ]) (TArray a) | not (Array.null instVars) && Array.elem v instVars ->
    let m1 = addMatchBind v (TAdt [ "Prim", "Array" ] []) m
    in matchTy3 instVars p a m1
  Tuple (TApp (TRigid v) [ p ]) (TFunc a b) | not (Array.null instVars) && Array.elem v instVars ->
    let m1 = addMatchBind v (TAdt [ "Prim", "Function" ] [ a ]) m
    in matchTy3 instVars p b m1
  Tuple (TApp (TRigid v) [ p1, p2 ]) (TFunc a b) | not (Array.null instVars) && Array.elem v instVars ->
    let
      m1 = addMatchBind v (TAdt [ "Prim", "Function" ] []) m
      Tuple s1 m2 = matchTy3 instVars p1 a m1
    in
      if s1 == MS_Apart then Tuple MS_Apart m2
      else
        let Tuple s2 m3 = matchTy3 instVars p2 b m2
        in Tuple (combineMatchStatus s1 s2) m3
  Tuple (TApp (TRigid v) [ p ]) (TRecord r) | not (Array.null instVars) && Array.elem v instVars ->
    let m1 = addMatchBind v (TAdt [ "Prim", "Record" ] []) m
    in matchTy3 instVars p r m1
  Tuple (TApp (TRigid v) ps) (TAdt fqn as) | not (Array.null instVars) && Array.elem v instVars ->
    if Array.length as >= Array.length ps then
      let
        prefixLen = Array.length as - Array.length ps
        m1 = addMatchBind v (TAdt fqn (Array.take prefixLen as)) m
      in
        matchTyArrays3 instVars ps as prefixLen m1
    else
      Tuple MS_Apart m
  Tuple (TRecord pr) (TRecord ar) -> matchTy3 instVars pr ar m
  Tuple (TRow _ _) (TRow _ _) ->
    case Tuple (flattenRow pat) (flattenRow actual) of
      Tuple (TRow pfs ptl) (TRow afs atl) ->
        let
          step acc (Tuple pk pv) =
            if acc.st == MS_Apart then acc
            else case extractField pk acc.rem of
              Just { val: av, rest } ->
                let Tuple s1 m1 = matchTy3 instVars pv av acc.m
                in acc { st = combineMatchStatus acc.st s1, m = m1, rem = rest }
              Nothing ->
                acc { pMissing = Array.snoc acc.pMissing (Tuple pk pv) }
          res = foldl step { st: MS_Match, m, rem: afs, pMissing: [] } pfs
        in
          if res.st == MS_Apart then Tuple MS_Apart res.m
          else if not (Array.null res.pMissing) then
            case atl of
              Just tl | isMetaOrRigid tl -> Tuple (combineMatchStatus res.st MS_Unknown) res.m
              _ -> Tuple MS_Apart res.m
          else
            let
              remActual =
                if Array.null res.rem then atl
                else Just (TRow res.rem atl)
            in
              case Tuple ptl remActual of
                Tuple Nothing Nothing -> Tuple res.st res.m
                Tuple (Just pt) (Just at) ->
                  let Tuple sT mT = matchTy3 instVars pt at res.m
                  in Tuple (combineMatchStatus res.st sT) mT
                Tuple (Just pt) Nothing ->
                  let Tuple sT mT = matchTy3 instVars pt (TRow [] Nothing) res.m
                  in Tuple (combineMatchStatus res.st sT) mT
                Tuple Nothing (Just (TRow [] (Just at))) | isMetaOrRigid at ->
                  Tuple (combineMatchStatus res.st MS_Unknown) res.m
                Tuple Nothing (Just at) | isMetaOrRigid at ->
                  Tuple (combineMatchStatus res.st MS_Unknown) res.m
                _ -> Tuple MS_Apart res.m
      _ -> Tuple MS_Apart m
  _ -> Tuple MS_Apart m

typesCompat3 :: Ty -> Ty -> MatchStatus
typesCompat3 a b = case Tuple a b of
  Tuple TAny _ -> MS_Match
  Tuple _ TAny -> MS_Match
  _ | a == b -> MS_Match
  Tuple (TMeta u) t ->
    if occursMeta emptySubst u t then MS_Apart else MS_Unknown
  Tuple t (TMeta u) ->
    if occursMeta emptySubst u t then MS_Apart else MS_Unknown
  Tuple (TRigid s) t ->
    if Set.member s (freeRigidVars t) then MS_Apart else MS_Unknown
  Tuple t (TRigid s) ->
    if Set.member s (freeRigidVars t) then MS_Apart else MS_Unknown
  Tuple (TArray x) (TArray y) -> typesCompat3 x y
  Tuple (TFunc a1 r1) (TFunc a2 r2) ->
    combineMatchStatus (typesCompat3 a1 a2) (typesCompat3 r1 r2)
  Tuple (TRecord x) (TRecord y) -> typesCompat3 x y
  Tuple (TAdt f1 xs) (TAdt f2 ys) ->
    if f1 == f2 && Array.length xs == Array.length ys then
      foldl (\st (Tuple x y) -> if st == MS_Apart then MS_Apart else combineMatchStatus st (typesCompat3 x y)) MS_Match (Array.zip xs ys)
    else
      MS_Apart
  Tuple (TApp c1 xs) (TApp c2 ys) ->
    let
      nx = Array.length xs
      ny = Array.length ys
    in
      if nx == ny then
        foldl (\st (Tuple x y) -> if st == MS_Apart then MS_Apart else combineMatchStatus st (typesCompat3 x y)) (typesCompat3 c1 c2) (Array.zip xs ys)
      else if nx > ny then
        let
          diff = nx - ny
          head1 = TApp c1 (Array.take diff xs)
          suf1 = Array.drop diff xs
        in
          foldl (\st (Tuple x y) -> if st == MS_Apart then MS_Apart else combineMatchStatus st (typesCompat3 x y)) (typesCompat3 head1 c2) (Array.zip suf1 ys)
      else
        let
          diff = ny - nx
          head2 = TApp c2 (Array.take diff ys)
          suf2 = Array.drop diff ys
        in
          foldl (\st (Tuple x y) -> if st == MS_Apart then MS_Apart else combineMatchStatus st (typesCompat3 x y)) (typesCompat3 c1 head2) (Array.zip xs suf2)
  Tuple (TRow _ _) (TRow _ _) ->
    case Tuple (flattenRow a) (flattenRow b) of
      Tuple (TRow fs1 tl1) (TRow fs2 tl2) ->
        let
          step acc (Tuple k v1) =
            if acc.st == MS_Apart then acc
            else case extractField k acc.rem of
              Just { val: v2, rest } ->
                acc { st = combineMatchStatus acc.st (typesCompat3 v1 v2), rem = rest }
              Nothing ->
                acc { only1 = Array.snoc acc.only1 (Tuple k v1) }
          res = foldl step { st: MS_Match, rem: fs2, only1: [] } fs1
        in
          if res.st == MS_Apart then MS_Apart
          else if not (Array.null res.only1) || not (Array.null res.rem) then
            let
              tl1Open = case tl1 of
                Just t -> isMetaOrRigid t
                Nothing -> false
              tl2Open = case tl2 of
                Just t -> isMetaOrRigid t
                Nothing -> false
              ok1 = Array.null res.only1 || tl2Open
              ok2 = Array.null res.rem || tl1Open
            in
              if ok1 && ok2 then combineMatchStatus res.st MS_Unknown else MS_Apart
          else
            case Tuple tl1 tl2 of
              Tuple Nothing Nothing -> res.st
              Tuple (Just t1) (Just t2) -> combineMatchStatus res.st (typesCompat3 t1 t2)
              Tuple (Just t1) Nothing | isMetaOrRigid t1 -> combineMatchStatus res.st MS_Unknown
              Tuple Nothing (Just t2) | isMetaOrRigid t2 -> combineMatchStatus res.st MS_Unknown
              _ -> MS_Apart
      _ -> MS_Apart
  _ -> MS_Apart

verifyMatchBindings :: InstanceInfo -> Map String (Array Ty) -> MatchStatus
verifyMatchBindings inst binds =
  let
    checkArr tys =
      let
        n = Array.length tys
        goOuter i st =
          if i >= n || st == MS_Apart then st
          else case Array.index tys i of
            Nothing -> st
            Just ti ->
              let
                goInner j stIn =
                  if j >= n || stIn == MS_Apart then stIn
                  else case Array.index tys j of
                    Nothing -> stIn
                    Just tj -> goInner (j + 1) (combineMatchStatus stIn (typesCompat3 ti tj))
              in
                goOuter (i + 1) (goInner (i + 1) st)
      in
        goOuter 0 MS_Match
    pairStatus =
      foldl
        (\st tys -> if st == MS_Apart then MS_Apart else combineMatchStatus st (checkArr tys))
        MS_Match
        (Array.fromFoldable (Map.values binds))
  in
    if pairStatus == MS_Match && not (Array.null inst.varKinds) then
      let
        kindsOk =
          Array.all
            (\(Tuple v expectedKind) ->
              case Map.lookup v binds of
                Nothing -> true
                Just tys -> case Array.head tys of
                  Nothing -> true
                  Just ty -> case inferTyKindTag ty of
                    Nothing -> true
                    Just actualKind -> actualKind == expectedKind
            )
            inst.varKinds
      in
        if kindsOk then MS_Match else MS_Apart
    else
      pairStatus

-- | PureScript instance-chain matching with functional dependency coverage and
-- | occurs-check apartness (returns `MS_Apart` only when the instance head is
-- | provably apart from `actuals`).
matchInstForChain :: Array ClassFunDep -> InstanceInfo -> Array Ty -> MatchStatus
matchInstForChain fundeps inst actuals =
  let
    n = Array.length actuals
  in
    if Array.length inst.args /= n then
      MS_Apart
    else
      let
        perArg = Array.zipWith (\p a -> matchTy3 inst.typeVars p a Map.empty) inst.args actuals
        initCovered =
          foldl
            (\s (Tuple i (Tuple st _)) -> if st == MS_Match then Set.insert i s else s)
            Set.empty
            (Array.mapWithIndex Tuple perArg)
        closeFds cov =
          let
            step (Tuple changed s) fd =
              if Array.all (\i -> Set.member i s) fd.lhs then
                foldl
                  (\(Tuple ch s2) j ->
                    if Set.member j s2 then Tuple ch s2
                    else Tuple true (Set.insert j s2)
                  )
                  (Tuple changed s)
                  fd.rhs
              else Tuple changed s
            Tuple changed cov' = foldl step (Tuple false cov) fundeps
          in
            if changed then closeFds cov' else cov'
        covered = if Array.null fundeps then initCovered else closeFds initCovered
        allCovered =
          let
            goCov i =
              if i >= n then true
              else if Set.member i covered then goCov (i + 1)
              else false
          in
            goCov 0
        allRhs = foldl (\s fd -> foldl (\s2 j -> Set.insert j s2) s fd.rhs) Set.empty fundeps
        allLhs = foldl (\s fd -> foldl (\s2 i -> Set.insert i s2) s fd.lhs) Set.empty fundeps
        isStrictlyDetermined i = Set.member i allRhs && not (Set.member i allLhs)
        collectBinds onlyMatched =
          foldl
            (\m (Tuple i (Tuple st bm)) ->
              if isStrictlyDetermined i then m
              else if onlyMatched && st /= MS_Match then m
              else mergeMatchBinds m bm
            )
            Map.empty
            (Array.mapWithIndex Tuple perArg)
      in
        if not allCovered then
          let
            hasNonDetApart =
              Array.any
                (\(Tuple i (Tuple st _)) -> not (isStrictlyDetermined i) && st == MS_Apart)
                (Array.mapWithIndex Tuple perArg)
          in
            if hasNonDetApart then MS_Apart
            else if verifyMatchBindings inst (collectBinds false) == MS_Apart then MS_Apart
            else MS_Unknown
        else
          verifyMatchBindings inst (collectBinds true)

-- | Apartness check for an earlier instance in the same chain relative to a
-- | specific functional dependency `fd` (checks all non-`fd.rhs` positions).
matchInstForFdChain :: ClassFunDep -> InstanceInfo -> Array Ty -> MatchStatus
matchInstForFdChain fd inst actuals =
  let
    n = Array.length actuals
  in
    if Array.length inst.args /= n then
      MS_Apart
    else
      let
        step acc (Tuple i actual) =
          if acc.st == MS_Apart || Array.elem i fd.rhs then acc
          else case Array.index inst.args i of
            Nothing -> acc { st = MS_Apart }
            Just pat ->
              let Tuple s1 m1 = matchTy3 inst.typeVars pat actual acc.m
              in { st: combineMatchStatus acc.st s1, m: m1 }
        res = foldl step { st: MS_Match, m: Map.empty } (Array.mapWithIndex Tuple actuals)
      in
        if res.st == MS_Apart then MS_Apart
        else combineMatchStatus res.st (verifyMatchBindings inst res.m)

spanPrefix :: SourceSpan -> String
spanPrefix sp =
  sp.name <> ":" <> show sp.start.line <> ":" <> show sp.start.column <> ": type error: "

inferTyKindTag :: Ty -> Maybe String
inferTyKindTag = case _ of
  TInt -> Just "Type"
  TNumber -> Just "Type"
  TString -> Just "Type"
  TBoolean -> Just "Type"
  TChar -> Just "Type"
  TUnit -> Just "Type"
  TArray _ -> Just "Type"
  TFunc _ _ -> Just "Type"
  TRecord _ -> Just "Type"
  TRow _ _ -> Just "Row"
  TAdt [ "Prim", "Symbol", _ ] [] -> Just "Symbol"
  TAdt [ "Prim", "Int", _ ] [] -> Just "Int"
  TAdt [ "Prim", "Boolean", _ ] [] -> Just "Boolean"
  TAdt [ "Prim", "Ordering", _ ] [] -> Just "Ordering"
  TAdt [ "Prim", "RowList", _ ] _ -> Just "RowList"
  TAdt _ _ -> Just "Type"
  _ -> Nothing

varKindsMatch :: Array (Tuple String String) -> Map String Ty -> Boolean
varKindsMatch varKinds varMap =
  if Array.null varKinds then true
  else
    Array.all
      (\(Tuple v expectedKind) ->
        case Map.lookup v varMap of
          Nothing -> true
          Just ty -> case inferTyKindTag ty of
            Nothing -> true
            Just actualKind -> actualKind == expectedKind
      )
      varKinds

validatePrimMagic :: Array GivenDict -> TyConstraint -> Boolean
validatePrimMagic givens wanted = case wanted.classFqn of
  [ "Prim", "Row", "Union" ] -> case wanted.args of
    [ lRaw, rRaw, uRaw ] ->
      validateRowUnion givens (flattenRow lRaw) (flattenRow rRaw) (flattenRow uRaw)
    _ -> true
  [ "Prim", "Row", "Nub" ] -> case wanted.args of
    [ origRaw, nubbedRaw ] ->
      let
        orig = flattenRow origRaw
        nubbed = flattenRow nubbedRaw
      in case orig of
        TRow fs Nothing ->
          tyEqRow (TRow (dedupFields fs) Nothing) nubbed
        TAny -> true
        _ -> case nubbed of
          TAny -> true
          _ -> false
    _ -> true
  [ "Prim", "Symbol", "Append" ] -> case wanted.args of
    [ TAdt [ "Prim", "Symbol", s1 ] [], TAdt [ "Prim", "Symbol", s2 ] [], TAdt [ "Prim", "Symbol", both ] [] ] ->
      s1 <> s2 == both
    [ TAdt [ "Prim", "Symbol", s1 ] [], _, TAdt [ "Prim", "Symbol", both ] [] ] ->
      let n1 = SCU.length s1
      in SCU.length both >= n1 && SCU.take n1 both == s1
    [ _, TAdt [ "Prim", "Symbol", s2 ] [], TAdt [ "Prim", "Symbol", both ] [] ] ->
      let
        n2 = SCU.length s2
        nb = SCU.length both
      in nb >= n2 && SCU.drop (nb - n2) both == s2
    _ -> true
  [ "Prim", "Int", "Compare" ] -> case wanted.args of
    [ aArg, bArg, ordArg ] ->
      case solveIntCompare givens aArg bArg of
        Just computedOrd ->
          case ordArg of
            TAdt [ "Prim", "Ordering", o ] [] -> o == computedOrd
            _ -> true
        Nothing ->
          case aArg, bArg of
            TAdt [ "Prim", "Int", _ ] [], TAdt [ "Prim", "Int", _ ] [] -> false
            _, _ -> true
    _ -> true
  _ -> true

solveIntCompare :: Array GivenDict -> Ty -> Ty -> Maybe String
solveIntCompare givens aArg bArg =
  case aArg, bArg of
    TAdt [ "Prim", "Int", aStr ] [], TAdt [ "Prim", "Int", bStr ] [] ->
      case Int.fromString aStr, Int.fromString bStr of
        Just a, Just b -> Just (if a < b then "LT" else if a > b then "GT" else "EQ")
        _, _ -> Nothing
    _, _ ->
      if aArg == bArg && not (hasFreeMeta emptySubst aArg) then Just "EQ"
      else if hasFreeMeta emptySubst aArg || hasFreeMeta emptySubst bArg then Nothing
      else
        let
          kA = showTy emptySubst aArg
          kB = showTy emptySubst bArg
          addEdge k v m = case Map.lookup k m of
            Nothing -> Map.insert k [ v ] m
            Just xs -> if Array.elem v xs then m else Map.insert k (Array.snoc xs v) m
          collectInt acc t = case t of
            TAdt [ "Prim", "Int", s ] [] -> case Int.fromString s of
              Just n -> Map.insert n (showTy emptySubst t) acc
              Nothing -> acc
            _ -> acc
          initState =
            { eqEdges: Map.empty :: Map String (Array String)
            , ltEdges: Map.empty :: Map String (Array String)
            , intTerms: collectInt (collectInt Map.empty aArg) bArg
            }
          st0 =
            foldl
              (\acc g ->
                if g.constraint.classFqn /= [ "Prim", "Int", "Compare" ] then acc
                else case g.constraint.args of
                  [ x, y, TAdt [ "Prim", "Ordering", o ] [] ] ->
                    let
                      kx = showTy emptySubst x
                      ky = showTy emptySubst y
                      ints' = collectInt (collectInt acc.intTerms x) y
                    in
                      if o == "LT" then
                        acc { ltEdges = addEdge kx ky acc.ltEdges, intTerms = ints' }
                      else if o == "GT" then
                        acc { ltEdges = addEdge ky kx acc.ltEdges, intTerms = ints' }
                      else if o == "EQ" then
                        acc { eqEdges = addEdge ky kx (addEdge kx ky acc.eqEdges), intTerms = ints' }
                      else acc
                  _ -> acc
              )
              initState
              givens
          sortedInts :: Array (Tuple Int String)
          sortedInts = Map.toUnfoldable st0.intTerms
          ltEdges =
            let
              goInts i m = case Tuple (Array.index sortedInts i) (Array.index sortedInts (i + 1)) of
                Tuple (Just (Tuple _ k1)) (Just (Tuple _ k2)) -> goInts (i + 1) (addEdge k1 k2 m)
                _ -> m
            in goInts 0 st0.ltEdges
          eqEdges = st0.eqEdges
          neighbors m u = case Map.lookup u m of
            Just xs -> xs
            Nothing -> []
          canReachEq start target = bfsEq (Set.singleton start) [ start ]
            where
            bfsEq visited queue = case Array.uncons queue of
              Nothing -> false
              Just { head: u, tail: rest } ->
                if u == target then true
                else
                  let
                    nexts = Array.filter (\v -> not (Set.member v visited)) (neighbors eqEdges u)
                    visited' = foldl (\s v -> Set.insert v s) visited nexts
                  in bfsEq visited' (rest <> nexts)
          canReachLt start target = bfsLt (Set.singleton start) Set.empty [ Tuple start false ]
            where
            bfsLt vis0 vis1 queue = case Array.uncons queue of
              Nothing -> false
              Just { head: Tuple u usedLt, tail: rest } ->
                if usedLt && u == target then true
                else if usedLt then
                  let
                    cand = neighbors eqEdges u <> neighbors ltEdges u
                    nexts = Array.filter (\v -> not (Set.member v vis1)) cand
                    vis1' = foldl (\s v -> Set.insert v s) vis1 nexts
                  in bfsLt vis0 vis1' (rest <> map (\v -> Tuple v true) nexts)
                else
                  let
                    eqNexts = Array.filter (\v -> not (Set.member v vis0)) (neighbors eqEdges u)
                    ltNexts = Array.filter (\v -> not (Set.member v vis1)) (neighbors ltEdges u)
                    vis0' = foldl (\s v -> Set.insert v s) vis0 eqNexts
                    vis1' = foldl (\s v -> Set.insert v s) vis1 ltNexts
                  in bfsLt vis0' vis1' (rest <> map (\v -> Tuple v false) eqNexts <> map (\v -> Tuple v true) ltNexts)
        in
          if canReachEq kA kB then Just "EQ"
          else if canReachLt kA kB then Just "LT"
          else if canReachLt kB kA then Just "GT"
          else Nothing

improveFromUniqueInstanceContext
  :: Int
  -> SourceSpan
  -> Map String ClassInfo
  -> Array GivenDict
  -> InstanceIndex
  -> TyConstraint
  -> UnifyState
  -> Either String (Tuple Boolean UnifyState)
improveFromUniqueInstanceContext depth span classMap expGivens instances w st0 =
  if depth <= 1 || Array.any (\g -> g.constraint == w) expGivens then
    Right (Tuple false st0)
  else
    let
      matchCands = lookupMatchingInstances w.classFqn w.args instances
      wLen = Array.length w.args
      clsKey = fqnKey w.classFqn
      clsFundeps = case Map.lookup clsKey classMap of
        Just c -> c.fundeps
        Nothing -> []
      mClassBucket = Map.lookup clsKey instances
      matched0 =
        Array.mapMaybe
          (\inst ->
            if inst.classFqn /= w.classFqn || Array.length inst.args /= wLen then Nothing
            else case matchConstraintArgs inst.typeVars inst.args w.args of
              Just varMap0 | varKindsMatch inst.varKinds varMap0 -> Just { inst, varMap0 }
              _ -> Nothing
          )
          matchCands
      matched =
        Array.filter
          (\c ->
            not (Array.any (\other -> precedesInChain other.inst c.inst) matched0)
              && case mClassBucket of
                Nothing -> true
                Just b ->
                  if c.inst.chainIndex <= 0 then true
                  else Array.all (\u -> matchInstForChain clsFundeps u w.args == MS_Apart) (lookupEarlierInChain c.inst b)
          )
          matched0
      allClassInsts = case mClassBucket of
        Just b -> allBucketInsts b
        Nothing -> []
      canUnifyWith inst =
        if inst.classFqn /= w.classFqn || Array.length inst.args /= wLen then false
        else
          let
            Tuple freshMap stF =
              foldl
                (\(Tuple m s) v -> case freshMeta s of
                  Tuple fm s' -> Tuple (Map.insert v fm m) s'
                )
                (Tuple Map.empty st0)
                inst.typeVars
            res =
              foldl
                (\acc (Tuple ia wa) -> case acc of
                  Left e -> Left e
                  Right sCur -> unify span (applySubst sCur.subst wa) (substRigid freshMap ia) sCur
                )
                (Right stF)
                (Array.zip inst.args w.args)
          in case res of
            Right _ -> true
            Left _ -> false
    in
      case matched of
        [ { inst, varMap0 } ] | not (Array.null inst.constraints) ->
          let
            hasOtherViable =
              Array.any
                (\other ->
                  (other.name /= inst.name || other.modName /= inst.modName)
                    && not (sameInstanceChain other inst)
                    && canUnifyWith other
                )
                allClassInsts
          in
            if hasOtherViable then
              Right (Tuple false st0)
            else
              let
                Tuple varMapMeta st1 =
                  foldl
                    (\(Tuple m s) v ->
                      if Map.member v m then Tuple m s
                      else case freshMeta s of
                        Tuple fm s' -> Tuple (Map.insert v fm m) s'
                    )
                    (Tuple varMap0 st0)
                    inst.typeVars
                rawSubCs = map (substRigidConstraint varMapMeta) inst.constraints
              in
                case improveConstraintsDepth (depth - 1) span classMap expGivens instances rawSubCs st1 of
                  Left err -> Left err
                  Right st2 ->
                    let afterArgs = map (applySubst st2.subst) w.args
                    in
                      if afterArgs /= w.args then Right (Tuple true st2)
                      else Right (Tuple false st0)
        _ -> Right (Tuple false st0)

traverseStateEither :: forall e s a b. (a -> s -> Either e (Tuple b s)) -> Array a -> s -> Either e (Tuple (Array b) s)
traverseStateEither f xs s0 =
  case
    foldl
      (\acc x -> case acc of
        Left err -> Left err
        Right (Tuple ys s) -> case f x s of
          Left err -> Left err
          Right (Tuple y s') -> Right (Tuple (pushBuf ys y) s')
      )
      (Right (Tuple emptyBuf s0))
      xs
  of
    Left err -> Left err
    Right (Tuple buf sFinal) -> Right (Tuple (finishBuf buf) sFinal)
