module Mu.Type.Unify
  ( UnifyState
  , emptyUnifyState
  , emptyUnifyStateWith
  , freshMeta
  , freshName
  , instantiate
  , instantiateWithArgs
  , walk
  , unify
  , unifyWithSkip
  , checkSkolemEscape
  , checkSkolemEscapeWith
  , generalize
  , generalizeWithConstraints
  , generalizeLocal
  , generalizeLocalWithConstraints
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl, intercalate)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Mu.CoreFn.Types (SourceSpan)
import Mu.Pure (PtrMemo, emptyBuf, finishBuf, purePtrMemo, pushBuf)
import Mu.Type.Types (TyConstraint, Scheme, Subst, Ty(..), applySubst, emptySubst, freeMetas, freeRigidVars, mkAdtApp, occursMeta, showTy, substRigid, substRigidConstraint, tyHasRawMetaMemo)

type UnifyState =
  { subst :: Subst
  , nextMeta :: Int
  , groundMemo :: PtrMemo
  }

emptyUnifyState :: UnifyState
emptyUnifyState =
  { subst: emptySubst
  , nextMeta: 0
  , groundMemo: purePtrMemo
  }

emptyUnifyStateWith :: PtrMemo -> UnifyState
emptyUnifyStateWith groundMemo =
  { subst: emptySubst
  , nextMeta: 0
  , groundMemo
  }

freshMeta :: UnifyState -> Tuple Ty UnifyState
freshMeta st =
  Tuple (TMeta st.nextMeta) (st { nextMeta = st.nextMeta + 1 })

freshName :: String -> UnifyState -> Tuple String UnifyState
freshName prefix st =
  Tuple (prefix <> show st.nextMeta) (st { nextMeta = st.nextMeta + 1 })

-- | Instantiate a polymorphic (possibly constrained) `Scheme` with fresh unification metas.
instantiate
  :: Scheme
  -> UnifyState
  -> Tuple { ty :: Ty, typeArgs :: Array Ty, constraints :: Array TyConstraint, consumed :: Int } UnifyState
instantiate scheme st0 = instantiateWithArgs scheme [] st0

instantiateWithArgs
  :: Scheme
  -> Array Ty
  -> UnifyState
  -> Tuple { ty :: Ty, typeArgs :: Array Ty, constraints :: Array TyConstraint, consumed :: Int } UnifyState
instantiateWithArgs scheme explicitArgs st0 =
  let
    -- Peel nested Rank-N `TForall` / `TConstrained` when explicit VTA `@Type` args are supplied
    peel vs vis cs ty = case ty of
      TForall vs2 vis2 inner ->
        let
          off = Array.length vs
          vis' =
            if Array.null vis2 then vis
            else if off == 0 then vis2
            else vis <> map (\i -> i + off) vis2
        in peel (vs <> vs2) vis' cs inner
      TConstrained cs2 inner -> peel vs vis (cs <> cs2) inner
      _ -> { vars: vs, visibleVars: vis, constraints: cs, ty }
    eff =
      if Array.null explicitArgs then scheme
      else peel scheme.vars scheme.visibleVars scheme.constraints scheme.ty
  in
    if Array.null eff.vars && Array.null eff.constraints then
      Tuple { ty: eff.ty, typeArgs: [], constraints: [], consumed: 0 } st0
    else if Array.null explicitArgs then
      case eff.vars of
        [ v ] ->
          let
            Tuple m st1 = freshMeta st0
            mapping = Map.insert v m Map.empty
          in
            Tuple
              { ty: substRigid mapping eff.ty
              , typeArgs: [ m ]
              , constraints: map (substRigidConstraint mapping) eff.constraints
              , consumed: 0
              }
              st1
        _ ->
          let
            step (Tuple acc st) varName =
              case freshMeta st of
                Tuple m st' ->
                  Tuple
                    { mapping: Map.insert varName m acc.mapping
                    , args: pushBuf acc.args m
                    }
                    st'
            Tuple res st1 = foldl step (Tuple { mapping: Map.empty, args: emptyBuf } st0) eff.vars
          in
            Tuple
              { ty: substRigid res.mapping eff.ty
              , typeArgs: finishBuf res.args
              , constraints: map (substRigidConstraint res.mapping) eff.constraints
              , consumed: 0
              }
              st1
    else
      let
        step (Tuple acc st) varName =
          let
            isVis = case Array.index eff.visibleVars acc.visPos of
              Just vIdx -> vIdx == acc.varIdx
              Nothing -> false
            visPos' = if isVis then acc.visPos + 1 else acc.visPos
          in
            if isVis then
              case Array.index explicitArgs acc.argIdx of
                Just explicitTy ->
                  Tuple
                    { varIdx: acc.varIdx + 1
                    , visPos: visPos'
                    , argIdx: acc.argIdx + 1
                    , mapping: Map.insert varName explicitTy acc.mapping
                    , args: pushBuf acc.args explicitTy
                    }
                    st
                Nothing ->
                  case freshMeta st of
                    Tuple m st' ->
                      Tuple
                        { varIdx: acc.varIdx + 1
                        , visPos: visPos'
                        , argIdx: acc.argIdx
                        , mapping: Map.insert varName m acc.mapping
                        , args: pushBuf acc.args m
                        }
                        st'
            else
              case freshMeta st of
                Tuple m st' ->
                  Tuple
                    { varIdx: acc.varIdx + 1
                    , visPos: visPos'
                    , argIdx: acc.argIdx
                    , mapping: Map.insert varName m acc.mapping
                    , args: pushBuf acc.args m
                    }
                    st'
        Tuple res st1 =
          foldl step
            (Tuple { varIdx: 0, visPos: 0, argIdx: 0, mapping: Map.empty, args: emptyBuf } st0)
            eff.vars
      in
        Tuple
          { ty: substRigid res.mapping eff.ty
          , typeArgs: finishBuf res.args
          , constraints: map (substRigidConstraint res.mapping) eff.constraints
          , consumed: res.argIdx
          }
          st1

-- | Generalize all free metas in `ty` that are not free in the environment.
generalize :: Set Int -> Subst -> Ty -> { scheme :: Scheme, metaNames :: Map Int String }
generalize envMetas subst ty = generalizeWithConstraints envMetas subst ty []

generalizeWithConstraints :: Set Int -> Subst -> Ty -> Array TyConstraint -> { scheme :: Scheme, metaNames :: Map Int String }
generalizeWithConstraints envMetas subst ty constraints =
  let
    zTy = applySubst subst ty
    zCs = map (\c -> c { args = map (applySubst subst) c.args }) constraints
    allMetas =
      foldl
        (\acc c ->
          foldl
            (\a arg ->
              foldl (\xs m -> if Array.elem m xs then xs else Array.snoc xs m) a (freeMetas subst arg)
            )
            acc
            c.args
        )
        (freeMetas subst zTy)
        zCs
    metas = Array.filter (\m -> not (Set.member m envMetas)) allMetas
    usedRigids =
      foldl
        (\acc c -> foldl (\a arg -> Set.union a (freeRigidVars arg)) acc c.args)
        (freeRigidVars zTy)
        zCs
    pickNames =
      foldl
        (\acc m ->
          let name = nextVarName acc.idx acc.used
          in
            { idx: acc.idx + 1
            , used: Set.insert name acc.used
            , vars: Array.snoc acc.vars name
            , mapping: Map.insert m name acc.mapping
            , metaToRigid: Map.insert m (TRigid name) acc.metaToRigid
            }
        )
        { idx: 0, used: usedRigids, vars: [], mapping: Map.empty, metaToRigid: Map.empty }
        metas
    schemeTy = applySubst pickNames.metaToRigid zTy
  in
    { scheme: { vars: pickNames.vars, visibleVars: [], constraints: [], ty: schemeTy }
    , metaNames: pickNames.mapping
    }

-- | Capture-avoiding generalization for nested `let`/`where` bindings:
-- | uses meta-unique names (`_t<metaId>`) so inner generalized type variables
-- | can never shadow enclosing generalized or explicit `forall` variables during
-- | zonking or AOT monomorphization.
generalizeLocal :: Set Int -> Subst -> Ty -> { scheme :: Scheme, metaNames :: Map Int String }
generalizeLocal envMetas subst ty = generalizeLocalWithConstraints envMetas subst ty []

generalizeLocalWithConstraints :: Set Int -> Subst -> Ty -> Array TyConstraint -> { scheme :: Scheme, metaNames :: Map Int String }
generalizeLocalWithConstraints envMetas subst ty constraints =
  let
    zTy = applySubst subst ty
    zCs = map (\c -> c { args = map (applySubst subst) c.args }) constraints
    allMetas =
      foldl
        (\acc c ->
          foldl
            (\a arg ->
              foldl (\xs m -> if Array.elem m xs then xs else Array.snoc xs m) a (freeMetas subst arg)
            )
            acc
            c.args
        )
        (freeMetas subst zTy)
        zCs
    metas = Array.filter (\m -> not (Set.member m envMetas)) allMetas
    usedRigids =
      foldl
        (\acc c -> foldl (\a arg -> Set.union a (freeRigidVars arg)) acc c.args)
        (freeRigidVars zTy)
        zCs
    pickNames =
      foldl
        (\acc m ->
          let name = nextLocalVarName ("_t" <> show m) acc.used
          in
            { used: Set.insert name acc.used
            , vars: Array.snoc acc.vars name
            , mapping: Map.insert m name acc.mapping
            , metaToRigid: Map.insert m (TRigid name) acc.metaToRigid
            }
        )
        { used: usedRigids, vars: [], mapping: Map.empty, metaToRigid: Map.empty }
        metas
    schemeTy = applySubst pickNames.metaToRigid zTy
  in
    { scheme: { vars: pickNames.vars, visibleVars: [], constraints: [], ty: schemeTy }
    , metaNames: pickNames.mapping
    }

nextLocalVarName :: String -> Set String -> String
nextLocalVarName cand used =
  if Set.member cand used then nextLocalVarName (cand <> "_") used else cand

nextVarName :: Int -> Set String -> String
nextVarName idx used =
  let
    base = case Array.index letters idx of
      Just l -> l
      Nothing -> "t" <> show idx
  in
    if Set.member base used then nextVarName (idx + 1) used else base
  where
  letters =
    [ "a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m"
    , "n", "o", "p", "q", "r", "s", "t", "u", "v", "w", "x", "y", "z"
    ]

-- | Shallow head dereferencing of a type under `Subst` (O(1) instead of O(size) `applySubst`).
walk :: Subst -> Ty -> Ty
walk s = case _ of
  TMeta n -> case Map.lookup n s of
    Just t -> walk s t
    Nothing -> TMeta n
  TApp c args -> case walk s c of
    TAdt fqn prefix -> mkAdtApp fqn (prefix <> args)
    TApp inner prefix -> TApp inner (prefix <> args)
    c' -> TApp c' args
  TRow fs (Just tl) -> case walk s tl of
    TRow more deep -> walk s (TRow (fs <> more) deep)
    tl' -> if Array.null fs then tl' else TRow fs (Just tl')
  t -> t

-- | Hindley-Milner + Row Polymorphism unification.
unify :: SourceSpan -> Ty -> Ty -> UnifyState -> Either String UnifyState
unify span t1Raw t2Raw st0 = unifyWithSkip span Set.empty t1Raw t2Raw st0

unifyWithSkip :: SourceSpan -> Set Int -> Ty -> Ty -> UnifyState -> Either String UnifyState
unifyWithSkip span skipMetas t1Raw t2Raw st0 =
  let
    t1 = walk st0.subst t1Raw
    t2 = walk st0.subst t2Raw
  in
    case t1, t2 of
      TInt, TInt -> Right st0
      TNumber, TNumber -> Right st0
      TString, TString -> Right st0
      TBoolean, TBoolean -> Right st0
      TChar, TChar -> Right st0
      TUnit, TUnit -> Right st0
      TAny, _ -> Right st0
      _, TAny -> Right st0
      TRigid a, TRigid b | a == b -> Right st0
      TMeta a, TMeta b | a == b -> Right st0
      TMeta a, other -> bindMeta span a other st0
      other, TMeta b -> bindMeta span b other st0
      TArray a, TArray b -> unify span a b st0
      TFunc a1 r1, TFunc a2 r2 -> do
        st1 <- unify span a1 a2 st0
        unify span r1 r2 st1
      TAdt fqn1 args1, TAdt fqn2 args2
        | fqn1 == fqn2 && Array.length args1 == Array.length args2 ->
            unifyList span args1 args2 st0
      TApp c1 args1, TApp c2 args2 ->
        let
          len1 = Array.length args1
          len2 = Array.length args2
        in
          if len1 == len2 then do
            st1 <- unify span c1 c2 st0
            unifyList span args1 args2 st1
          else if len1 > len2 then do
            let
              prefixLen = len1 - len2
              prefix = Array.take prefixLen args1
              suffix = Array.drop prefixLen args1
            st1 <- unify span (TApp c1 prefix) c2 st0
            unifyList span suffix args2 st1
          else do
            let
              prefixLen = len2 - len1
              prefix = Array.take prefixLen args2
              suffix = Array.drop prefixLen args2
            st1 <- unify span c1 (TApp c2 prefix) st0
            unifyList span args1 suffix st1
      TApp (TMeta m) args1, TAdt fqn args2
        | Array.length args2 >= Array.length args1 -> do
            let
              prefixLen = Array.length args2 - Array.length args1
              prefix = Array.take prefixLen args2
              suffix = Array.drop prefixLen args2
            st1 <- unify span (TMeta m) (TAdt fqn prefix) st0
            unifyList span args1 suffix st1
      TAdt fqn args2, TApp (TMeta m) args1
        | Array.length args2 >= Array.length args1 -> do
            let
              prefixLen = Array.length args2 - Array.length args1
              prefix = Array.take prefixLen args2
              suffix = Array.drop prefixLen args2
            st1 <- unify span (TMeta m) (TAdt fqn prefix) st0
            unifyList span args1 suffix st1
      TApp (TMeta m) [ elemA ], TArray elemB -> do
        st1 <- unify span (TMeta m) (TAdt [ "Prim", "Array" ] []) st0
        unify span elemA elemB st1
      TArray elemB, TApp (TMeta m) [ elemA ] -> do
        st1 <- unify span (TMeta m) (TAdt [ "Prim", "Array" ] []) st0
        unify span elemA elemB st1
      TApp (TMeta m) [ argB ], TFunc fnA fnB -> do
        st1 <- unify span (TMeta m) (TAdt [ "Prim", "Function" ] [ fnA ]) st0
        unify span argB fnB st1
      TFunc fnA fnB, TApp (TMeta m) [ argB ] -> do
        st1 <- unify span (TMeta m) (TAdt [ "Prim", "Function" ] [ fnA ]) st0
        unify span argB fnB st1
      TApp (TMeta m) [ argA, argB ], TFunc fnA fnB -> do
        st1 <- unify span (TMeta m) (TAdt [ "Prim", "Function" ] []) st0
        st2 <- unify span argA fnA st1
        unify span argB fnB st2
      TFunc fnA fnB, TApp (TMeta m) [ argA, argB ] -> do
        st1 <- unify span (TMeta m) (TAdt [ "Prim", "Function" ] []) st0
        st2 <- unify span argA fnA st1
        unify span argB fnB st2
      TApp (TMeta m) [ rowA ], TRecord rowB -> do
        st1 <- unify span (TMeta m) (TAdt [ "Prim", "Record" ] []) st0
        unify span rowA rowB st1
      TRecord rowB, TApp (TMeta m) [ rowA ] -> do
        st1 <- unify span (TMeta m) (TAdt [ "Prim", "Record" ] []) st0
        unify span rowA rowB st1
      TApp (TAdt [ "Prim", "Array" ] []) [ elemA ], TArray elemB ->
        unify span elemA elemB st0
      TArray elemB, TApp (TAdt [ "Prim", "Array" ] []) [ elemA ] ->
        unify span elemA elemB st0
      TRecord r1, TRecord r2 ->
        unify span r1 r2 st0
      TRecord r1, TAdt [ "Prim", "Record" ] [ r2 ] ->
        unify span r1 r2 st0
      TAdt [ "Prim", "Record" ] [ r1 ], TRecord r2 ->
        unify span r1 r2 st0
      TRow [] (Just tl), other ->
        unify span tl other st0
      other, TRow [] (Just tl) ->
        unify span other tl st0
      TRow fs1 tail1, TRow fs2 tail2 ->
        unifyRows span fs1 tail1 fs2 tail2 st0
      TForall vs1 _ b1, TForall vs2 _ b2 | Array.length vs1 == Array.length vs2 ->
        let
          metaCutoff = st0.nextMeta
          step (Tuple acc st) (Tuple v1 v2) =
            case freshName (v1 <> "$sk") st of
              Tuple sk st' ->
                Tuple
                  { sub1: Map.insert v1 (TRigid sk) acc.sub1
                  , sub2: Map.insert v2 (TRigid sk) acc.sub2
                  , orig: Map.insert sk v1 acc.orig
                  }
                  st'
          Tuple res st1 =
            foldl step (Tuple { sub1: Map.empty, sub2: Map.empty, orig: Map.empty } st0) (Array.zip vs1 vs2)
        in do
          st2 <- unify span (substRigid res.sub1 b1) (substRigid res.sub2 b2) st1
          _ <- checkSkolemEscapeWith span res.orig metaCutoff skipMetas st0.subst st2.subst
          Right st2
      TForall vs _ b1, other ->
        let
          Tuple inst st1 = instantiate { vars: vs, visibleVars: [], constraints: [], ty: b1 } st0
        in
          unify span inst.ty other st1
      other, TForall vs _ b2 ->
        let
          Tuple inst st1 = instantiate { vars: vs, visibleVars: [], constraints: [], ty: b2 } st0
        in
          unify span other inst.ty st1
      TConstrained cs1 b1, TConstrained cs2 b2 | Array.length cs1 == Array.length cs2 -> do
        st1 <- foldl
          (\acc (Tuple c1 c2) -> case acc of
            Left err -> Left err
            Right st ->
              if c1.classFqn == c2.classFqn && Array.length c1.args == Array.length c2.args then
                unifyList span c1.args c2.args st
              else
                Left (unifyErr span st.subst t1 t2)
          )
          (Right st0)
          (Array.zip cs1 cs2)
        unify span b1 b2 st1
      _, _ ->
        Left (unifyErr span st0.subst t1 t2)

bindMeta :: SourceSpan -> Int -> Ty -> UnifyState -> Either String UnifyState
bindMeta span n ty st =
  case ty of
    -- Already walked and `n /= m` (checked by `unify`): atomic types can never contain `TMeta n`.
    TInt -> Right (st { subst = Map.insert n ty st.subst })
    TNumber -> Right (st { subst = Map.insert n ty st.subst })
    TString -> Right (st { subst = Map.insert n ty st.subst })
    TBoolean -> Right (st { subst = Map.insert n ty st.subst })
    TChar -> Right (st { subst = Map.insert n ty st.subst })
    TUnit -> Right (st { subst = Map.insert n ty st.subst })
    TAny -> Right (st { subst = Map.insert n ty st.subst })
    TRigid _ -> Right (st { subst = Map.insert n ty st.subst })
    TMeta _ -> Right (st { subst = Map.insert n ty st.subst })
    TAdt _ [] -> Right (st { subst = Map.insert n ty st.subst })
    _ ->
      if tyHasRawMetaMemo st.groundMemo ty && occursMeta st.subst n ty then
        Left (spanPrefix span <> "infinite type: ?t" <> show n <> " ~ " <> showTy st.subst ty)
      else
        Right (st { subst = Map.insert n ty st.subst })

unifyList :: SourceSpan -> Array Ty -> Array Ty -> UnifyState -> Either String UnifyState
unifyList span xs ys st0 = go 0 st0
  where
  n = min (Array.length xs) (Array.length ys)
  go i st =
    if i >= n then Right st
    else case Array.index xs i, Array.index ys i of
      Just x, Just y -> case unify span x y st of
        Left err -> Left err
        Right st1 -> go (i + 1) st1
      _, _ -> Right st

sameRowOrder :: Array (Tuple String Ty) -> Array (Tuple String Ty) -> Boolean
sameRowOrder xs ys =
  n == Array.length ys && go 0
  where
  n = Array.length xs
  go i =
    if i >= n then true
    else case Array.index xs i, Array.index ys i of
      Just (Tuple k1 _), Just (Tuple k2 _) -> k1 == k2 && go (i + 1)
      _, _ -> false

unifyRowValues :: SourceSpan -> Array (Tuple String Ty) -> Array (Tuple String Ty) -> UnifyState -> Either String UnifyState
unifyRowValues span xs ys st0 = go 0 st0
  where
  n = Array.length xs
  go i st =
    if i >= n then Right st
    else case Array.index xs i, Array.index ys i of
      Just (Tuple _ t1), Just (Tuple _ t2) -> case unify span t1 t2 st of
        Left err -> Left err
        Right st1 -> go (i + 1) st1
      _, _ -> Right st

unifyRows
  :: SourceSpan
  -> Array (Tuple String Ty)
  -> Maybe Ty
  -> Array (Tuple String Ty)
  -> Maybe Ty
  -> UnifyState
  -> Either String UnifyState
unifyRows span fs1 tail1 fs2 tail2 st0 =
  if sameRowOrder fs1 fs2 then do
    st1 <- unifyRowValues span fs1 fs2 st0
    case tail1, tail2 of
      Nothing, Nothing -> Right st1
      Nothing, Just tR -> unify span tR (TRow [] Nothing) st1
      Just tL, Nothing -> unify span tL (TRow [] Nothing) st1
      Just tL, Just tR -> unify span tL tR st1
  else do
    let split1 = partitionFields fs1 fs2
    st1 <- foldl
      (\acc (Tuple t1 t2) -> case acc of
        Left err -> Left err
        Right st -> unify span t1 t2 st
      )
      (Right st0)
      split1.shared
    case tail1, tail2 of
      Nothing, Nothing ->
        if Array.null split1.leftOnly && Array.null split1.rightOnly then
          Right st1
        else
          Left (spanPrefix span <> "record row mismatch (extra/missing fields: " <> fieldNames (split1.leftOnly <> split1.rightOnly) <> ")")
      Nothing, Just tR ->
        if Array.null split1.rightOnly then
          unify span tR (TRow split1.leftOnly Nothing) st1
        else
          Left (spanPrefix span <> "record is missing required fields: " <> fieldNames split1.rightOnly)
      Just tL, Nothing ->
        if Array.null split1.leftOnly then
          unify span tL (TRow split1.rightOnly Nothing) st1
        else
          Left (spanPrefix span <> "record is missing required fields: " <> fieldNames split1.leftOnly)
      Just tL, Just tR ->
        if Array.null split1.leftOnly && Array.null split1.rightOnly then
          unify span tL tR st1
        else
          let Tuple mid st2 = freshMeta st1
          in do
            st3 <- unify span tL (if Array.null split1.rightOnly then mid else TRow split1.rightOnly (Just mid)) st2
            unify span tR (if Array.null split1.leftOnly then mid else TRow split1.leftOnly (Just mid)) st3

-- | O(N log N) label-indexed field partition (preserves duplicate-label multiplicity
-- | and field order without O(N^2) Array.index/slice reboxing on large b8x rows).
partitionFields
  :: Array (Tuple String Ty)
  -> Array (Tuple String Ty)
  -> { shared :: Array (Tuple Ty Ty)
     , leftOnly :: Array (Tuple String Ty)
     , rightOnly :: Array (Tuple String Ty)
     }
partitionFields left right =
  if Array.null left then
    { shared: [], leftOnly: [], rightOnly: right }
  else if Array.null right then
    { shared: [], leftOnly: left, rightOnly: [] }
  else
    let
      rightIndexed =
        foldl
          (\acc (Tuple k v) ->
            let
              idx = acc.idx
              m' = case Map.lookup k acc.byKey of
                Nothing -> Map.insert k [ Tuple idx v ] acc.byKey
                Just xs -> Map.insert k (Array.snoc xs (Tuple idx v)) acc.byKey
            in
              { idx: idx + 1, byKey: m' }
          )
          { idx: 0, byKey: Map.empty }
          right

      step acc (Tuple k v1) =
        case Map.lookup k acc.byKey of
          Nothing ->
            acc { leftOnly = pushBuf acc.leftOnly (Tuple k v1) }
          Just xs ->
            case Array.uncons xs of
              Nothing ->
                acc { leftOnly = pushBuf acc.leftOnly (Tuple k v1) }
              Just { head: Tuple rIdx v2, tail } ->
                let
                  byKey' =
                    if Array.null tail then Map.delete k acc.byKey
                    else Map.insert k tail acc.byKey
                in
                  { shared: pushBuf acc.shared (Tuple v1 v2)
                  , leftOnly: acc.leftOnly
                  , byKey: byKey'
                  , usedRight: Set.insert rIdx acc.usedRight
                  , usedCount: acc.usedCount + 1
                  }

      res =
        foldl step
          { shared: emptyBuf, leftOnly: emptyBuf, byKey: rightIndexed.byKey, usedRight: Set.empty, usedCount: 0 }
          left

      rightOnly =
        if res.usedCount == Array.length right then []
        else
          finishBuf
            (foldl
              (\acc item ->
                let
                  out' =
                    if Set.member acc.idx res.usedRight then acc.out
                    else pushBuf acc.out item
                in
                  { idx: acc.idx + 1, out: out' }
              )
              { idx: 0, out: emptyBuf }
              right).out
    in
      { shared: finishBuf res.shared
      , leftOnly: finishBuf res.leftOnly
      , rightOnly
      }

fieldNames :: Array (Tuple String Ty) -> String
fieldNames fs = intercalate ", " (map (\(Tuple k _) -> k) fs)

unifyErr :: SourceSpan -> Subst -> Ty -> Ty -> String
unifyErr span subst t1 t2 =
  spanPrefix span <> "cannot unify " <> showTy subst t1 <> " with " <> showTy subst t2

spanPrefix :: SourceSpan -> String
spanPrefix sp =
  sp.name <> ":" <> show sp.start.line <> ":" <> show sp.start.column <> ": type error: "

checkSkolemEscape :: SourceSpan -> Map String String -> Int -> Subst -> Subst -> Either String Unit
checkSkolemEscape span skToOrig metaCutoff substBefore substAfter =
  checkSkolemEscapeWith span skToOrig metaCutoff Set.empty substBefore substAfter

checkSkolemEscapeWith :: SourceSpan -> Map String String -> Int -> Set Int -> Subst -> Subst -> Either String Unit
checkSkolemEscapeWith span skToOrig metaCutoff skipMetas substBefore substAfter =
  if Map.size skToOrig == 0 || Map.size substAfter == Map.size substBefore then
    Right unit
  else
    foldl checkEntry (Right unit) (Map.toUnfoldable substAfter :: Array (Tuple Int Ty))
  where
  checkEntry acc (Tuple m rhs) = case acc of
    Left err -> Left err
    Right _ ->
      if m >= metaCutoff || Set.member m skipMetas || Map.member m substBefore then
        Right unit
      else
        let
          zonked = applySubst substAfter rhs
          rigids = freeRigidVars zonked
          escapedOrig =
            foldl
              (\found r -> case found of
                Just _ -> found
                Nothing -> Map.lookup r skToOrig
              )
              Nothing
              (Array.fromFoldable rigids :: Array String)
        in
          case escapedOrig of
            Nothing -> Right unit
            Just origVar ->
              Left
                (spanPrefix span
                  <> "type variable " <> origVar <> " has escaped its scope, appearing in " <> showTy substAfter zonked)
