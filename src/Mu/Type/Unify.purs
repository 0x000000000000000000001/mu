module Mu.Type.Unify
  ( UnifyState
  , emptyUnifyState
  , freshMeta
  , freshName
  , instantiate
  , unify
  , generalize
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
import Mu.Type.Types (TyConstraint, Scheme, Subst, Ty(..), applySubst, emptySubst, freeMetas, freeRigidVars, showTy, substRigid, substRigidConstraint)

type UnifyState =
  { subst :: Subst
  , nextMeta :: Int
  }

emptyUnifyState :: UnifyState
emptyUnifyState =
  { subst: emptySubst
  , nextMeta: 0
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
  -> Tuple { ty :: Ty, typeArgs :: Array Ty, constraints :: Array TyConstraint } UnifyState
instantiate scheme st0 =
  if Array.null scheme.vars then
    Tuple { ty: scheme.ty, typeArgs: [], constraints: scheme.constraints } st0
  else
    let
      step (Tuple acc st) varName =
        case freshMeta st of
          Tuple m st' ->
            Tuple
              { mapping: Map.insert varName m acc.mapping
              , args: Array.snoc acc.args m
              }
              st'
      Tuple res st1 = foldl step (Tuple { mapping: Map.empty, args: [] } st0) scheme.vars
    in
      Tuple
        { ty: substRigid res.mapping scheme.ty
        , typeArgs: res.args
        , constraints: map (substRigidConstraint res.mapping) scheme.constraints
        }
        st1

-- | Generalize all free metas in `ty` that are not free in the environment.
generalize :: Set Int -> Subst -> Ty -> { scheme :: Scheme, metaNames :: Map Int String }
generalize envMetas subst ty =
  let
    zTy = applySubst subst ty
    metas = Array.filter (\m -> not (Set.member m envMetas)) (freeMetas subst zTy)
    usedRigids = freeRigidVars zTy
    pickNames =
      foldl
        (\acc m ->
          let name = nextVarName acc.idx usedRigids
          in
            { idx: acc.idx + 1
            , vars: Array.snoc acc.vars name
            , mapping: Map.insert m name acc.mapping
            , metaToRigid: Map.insert m (TRigid name) acc.metaToRigid
            }
        )
        { idx: 0, vars: [], mapping: Map.empty, metaToRigid: Map.empty }
        metas
    schemeTy = applySubst pickNames.metaToRigid zTy
  in
    { scheme: { vars: pickNames.vars, constraints: [], ty: schemeTy }
    , metaNames: pickNames.mapping
    }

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

-- | Hindley-Milner + Row Polymorphism unification.
unify :: SourceSpan -> Ty -> Ty -> UnifyState -> Either String UnifyState
unify span t1Raw t2Raw st0 =
  let
    t1 = applySubst st0.subst t1Raw
    t2 = applySubst st0.subst t2Raw
  in
    case Tuple t1 t2 of
      Tuple TInt TInt -> Right st0
      Tuple TNumber TNumber -> Right st0
      Tuple TString TString -> Right st0
      Tuple TBoolean TBoolean -> Right st0
      Tuple TChar TChar -> Right st0
      Tuple TUnit TUnit -> Right st0
      Tuple TAny _ -> Right st0
      Tuple _ TAny -> Right st0
      Tuple (TRigid a) (TRigid b) | a == b -> Right st0
      Tuple (TMeta a) (TMeta b) | a == b -> Right st0
      Tuple (TMeta a) other -> bindMeta span a other st0
      Tuple other (TMeta b) -> bindMeta span b other st0
      Tuple (TArray a) (TArray b) -> unify span a b st0
      Tuple (TFunc a1 r1) (TFunc a2 r2) -> do
        st1 <- unify span a1 a2 st0
        unify span r1 r2 st1
      Tuple (TAdt fqn1 args1) (TAdt fqn2 args2)
        | fqn1 == fqn2 && Array.length args1 == Array.length args2 ->
            unifyList span args1 args2 st0
      Tuple (TApp c1 args1) (TApp c2 args2)
        | Array.length args1 == Array.length args2 -> do
            st1 <- unify span c1 c2 st0
            unifyList span args1 args2 st1
      Tuple (TApp (TMeta m) args1) (TAdt fqn args2)
        | Array.length args2 >= Array.length args1 -> do
            let
              prefixLen = Array.length args2 - Array.length args1
              prefix = Array.take prefixLen args2
              suffix = Array.drop prefixLen args2
            st1 <- unify span (TMeta m) (TAdt fqn prefix) st0
            unifyList span args1 suffix st1
      Tuple (TAdt fqn args2) (TApp (TMeta m) args1)
        | Array.length args2 >= Array.length args1 -> do
            let
              prefixLen = Array.length args2 - Array.length args1
              prefix = Array.take prefixLen args2
              suffix = Array.drop prefixLen args2
            st1 <- unify span (TMeta m) (TAdt fqn prefix) st0
            unifyList span args1 suffix st1
      Tuple (TApp (TMeta m) [ elemA ]) (TArray elemB) -> do
        st1 <- unify span (TMeta m) (TAdt [ "Prim", "Array" ] []) st0
        unify span elemA elemB st1
      Tuple (TArray elemB) (TApp (TMeta m) [ elemA ]) -> do
        st1 <- unify span (TMeta m) (TAdt [ "Prim", "Array" ] []) st0
        unify span elemA elemB st1
      Tuple (TApp (TAdt [ "Prim", "Array" ] []) [ elemA ]) (TArray elemB) ->
        unify span elemA elemB st0
      Tuple (TArray elemB) (TApp (TAdt [ "Prim", "Array" ] []) [ elemA ]) ->
        unify span elemA elemB st0
      Tuple (TRecord r1) (TRecord r2) ->
        unify span r1 r2 st0
      Tuple (TRow fs1 tail1) (TRow fs2 tail2) ->
        unifyRows span fs1 tail1 fs2 tail2 st0
      _ ->
        Left (unifyErr span st0.subst t1 t2)

bindMeta :: SourceSpan -> Int -> Ty -> UnifyState -> Either String UnifyState
bindMeta span n ty st =
  if Array.elem n (freeMetas st.subst ty) then
    Left (spanPrefix span <> "infinite type: ?t" <> show n <> " ~ " <> showTy st.subst ty)
  else
    Right (st { subst = Map.insert n ty st.subst })

unifyList :: SourceSpan -> Array Ty -> Array Ty -> UnifyState -> Either String UnifyState
unifyList span xs ys st0 =
  foldl
    (\acc (Tuple x y) -> case acc of
      Left err -> Left err
      Right st -> unify span x y st
    )
    (Right st0)
    (Array.zip xs ys)

unifyRows
  :: SourceSpan
  -> Array (Tuple String Ty)
  -> Maybe Ty
  -> Array (Tuple String Ty)
  -> Maybe Ty
  -> UnifyState
  -> Either String UnifyState
unifyRows span fs1 tail1 fs2 tail2 st0 = do
  let split1 = partitionFields fs1 fs2
  st1 <- foldl
    (\acc (Tuple t1 t2) -> case acc of
      Left err -> Left err
      Right st -> unify span t1 t2 st
    )
    (Right st0)
    split1.shared
  case Tuple tail1 tail2 of
    Tuple Nothing Nothing ->
      if Array.null split1.leftOnly && Array.null split1.rightOnly then
        Right st1
      else
        Left (spanPrefix span <> "record row mismatch (extra/missing fields: " <> fieldNames (split1.leftOnly <> split1.rightOnly) <> ")")
    Tuple Nothing (Just tR) ->
      if Array.null split1.rightOnly then
        unify span tR (TRow split1.leftOnly Nothing) st1
      else
        Left (spanPrefix span <> "record is missing required fields: " <> fieldNames split1.rightOnly)
    Tuple (Just tL) Nothing ->
      if Array.null split1.leftOnly then
        unify span tL (TRow split1.rightOnly Nothing) st1
      else
        Left (spanPrefix span <> "record is missing required fields: " <> fieldNames split1.leftOnly)
    Tuple (Just tL) (Just tR) ->
      if Array.null split1.leftOnly && Array.null split1.rightOnly then
        unify span tL tR st1
      else
        let Tuple mid st2 = freshMeta st1
        in do
          st3 <- unify span tL (TRow split1.rightOnly (Just mid)) st2
          unify span tR (TRow split1.leftOnly (Just mid)) st3

partitionFields
  :: Array (Tuple String Ty)
  -> Array (Tuple String Ty)
  -> { shared :: Array (Tuple Ty Ty)
     , leftOnly :: Array (Tuple String Ty)
     , rightOnly :: Array (Tuple String Ty)
     }
partitionFields left right =
  let
    step acc (Tuple k v1) =
      case findAndRemove k acc.remaining of
        Nothing ->
          acc { leftOnly = Array.snoc acc.leftOnly (Tuple k v1) }
        Just { value: v2, rest } ->
          acc
            { shared = Array.snoc acc.shared (Tuple v1 v2)
            , remaining = rest
            }
    res = foldl step { shared: [], leftOnly: [], remaining: right } left
  in
    { shared: res.shared
    , leftOnly: res.leftOnly
    , rightOnly: res.remaining
    }

findAndRemove
  :: String
  -> Array (Tuple String Ty)
  -> Maybe { value :: Ty, rest :: Array (Tuple String Ty) }
findAndRemove key xs = go 0
  where
  go i = case Array.index xs i of
    Nothing -> Nothing
    Just (Tuple k v) ->
      if k == key then
        Just { value: v, rest: Array.slice 0 i xs <> Array.slice (i + 1) (Array.length xs) xs }
      else
        go (i + 1)

fieldNames :: Array (Tuple String Ty) -> String
fieldNames fs = intercalate ", " (map (\(Tuple k _) -> k) fs)

unifyErr :: SourceSpan -> Subst -> Ty -> Ty -> String
unifyErr span subst t1 t2 =
  spanPrefix span <> "cannot unify " <> showTy subst t1 <> " with " <> showTy subst t2

spanPrefix :: SourceSpan -> String
spanPrefix sp =
  sp.name <> ":" <> show sp.start.line <> ":" <> show sp.start.column <> ": type error: "
