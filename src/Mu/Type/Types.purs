module Mu.Type.Types
  ( Ty(..)
  , TyConstraint
  , Scheme
  , Subst
  , emptySubst
  , monoScheme
  , applySubst
  , applySubstConstraint
  , substRigid
  , substRigidConstraint
  , freeMetas
  , freeMetasConstraint
  , freeRigidVars
  , tyToCoreFn
  , constraintToCoreFn
  , schemeToCoreFn
  , showTy
  , showConstraint
  ) where

import Prelude

import Data.Array as Array
import Data.Foldable (foldl, intercalate)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Mu.CoreFn.Types (CoreFnType(..))

-- | Internal inference type representation.
data Ty
  = TMeta Int
  | TRigid String
  | TInt
  | TNumber
  | TString
  | TBoolean
  | TChar
  | TUnit
  | TAny
  | TArray Ty
  | TAdt (Array String) (Array Ty)
  | TApp Ty (Array Ty)
  | TFunc Ty Ty
  | TRecord Ty
  | TRow (Array (Tuple String Ty)) (Maybe Ty)

derive instance Eq Ty

type TyConstraint =
  { classFqn :: Array String
  , args :: Array Ty
  }

type Scheme =
  { vars :: Array String
  , constraints :: Array TyConstraint
  , ty :: Ty
  }

type Subst = Map Int Ty

emptySubst :: Subst
emptySubst = Map.empty

monoScheme :: Ty -> Scheme
monoScheme ty = { vars: [], constraints: [], ty }

applySubst :: Subst -> Ty -> Ty
applySubst s = go
  where
  go = case _ of
    TMeta n -> case Map.lookup n s of
      Nothing -> TMeta n
      Just t -> go t
    TRigid v -> TRigid v
    TInt -> TInt
    TNumber -> TNumber
    TString -> TString
    TBoolean -> TBoolean
    TChar -> TChar
    TUnit -> TUnit
    TAny -> TAny
    TArray t -> TArray (go t)
    TAdt fqn args -> TAdt fqn (map go args)
    TApp c args ->
      let
        c' = go c
        args' = map go args
      in
        case c' of
          TAdt fqn prefix ->
            if fqn == [ "Prim", "Array" ] && Array.length args' == 1 then
              case Array.head args' of
                Just e -> TArray e
                Nothing -> TApp c' args'
            else
              TAdt fqn (prefix <> args')
          _ -> TApp c' args'
    TFunc a b -> TFunc (go a) (go b)
    TRecord r -> TRecord (go r)
    TRow fields mTail ->
      let
        fields' = map (\(Tuple k v) -> Tuple k (go v)) fields
      in
        case map go mTail of
          Just (TRow moreFields deepTail) ->
            TRow (fields' <> moreFields) deepTail
          otherTail ->
            TRow fields' otherTail

applySubstConstraint :: Subst -> TyConstraint -> TyConstraint
applySubstConstraint s c = c { args = map (applySubst s) c.args }

substRigid :: Map String Ty -> Ty -> Ty
substRigid m = go
  where
  go = case _ of
    TRigid v -> case Map.lookup v m of
      Nothing -> TRigid v
      Just t -> t
    TMeta n -> TMeta n
    TInt -> TInt
    TNumber -> TNumber
    TString -> TString
    TBoolean -> TBoolean
    TChar -> TChar
    TUnit -> TUnit
    TAny -> TAny
    TArray t -> TArray (go t)
    TAdt fqn args -> TAdt fqn (map go args)
    TApp c args ->
      let
        c' = go c
        args' = map go args
      in
        case c' of
          TAdt fqn prefix ->
            if fqn == [ "Prim", "Array" ] && Array.length args' == 1 then
              case Array.head args' of
                Just e -> TArray e
                Nothing -> TApp c' args'
            else
              TAdt fqn (prefix <> args')
          _ -> TApp c' args'
    TFunc a b -> TFunc (go a) (go b)
    TRecord r -> TRecord (go r)
    TRow fields mTail ->
      TRow (map (\(Tuple k v) -> Tuple k (go v)) fields) (map go mTail)

substRigidConstraint :: Map String Ty -> TyConstraint -> TyConstraint
substRigidConstraint m c = c { args = map (substRigid m) c.args }

-- | Collect free unification variables in deterministic left-to-right order.
freeMetas :: Subst -> Ty -> Array Int
freeMetas s ty =
  (collect (applySubst s ty) { seen: Set.empty, acc: [] }).acc
  where
  collect t st = case t of
    TMeta n ->
      if Set.member n st.seen then st
      else { seen: Set.insert n st.seen, acc: Array.snoc st.acc n }
    TRigid _ -> st
    TInt -> st
    TNumber -> st
    TString -> st
    TBoolean -> st
    TChar -> st
    TUnit -> st
    TAny -> st
    TArray e -> collect e st
    TAdt _ args -> foldl (\acc a -> collect a acc) st args
    TApp c args -> foldl (\acc a -> collect a acc) (collect c st) args
    TFunc a b -> collect b (collect a st)
    TRecord r -> collect r st
    TRow fields mTail ->
      let st1 = foldl (\acc (Tuple _ v) -> collect v acc) st fields
      in case mTail of
        Nothing -> st1
        Just tailTy -> collect tailTy st1

freeMetasConstraint :: Subst -> TyConstraint -> Array Int
freeMetasConstraint s c =
  Array.concatMap (freeMetas s) c.args

freeRigidVars :: Ty -> Set String
freeRigidVars = case _ of
  TMeta _ -> Set.empty
  TRigid v -> Set.singleton v
  TInt -> Set.empty
  TNumber -> Set.empty
  TString -> Set.empty
  TBoolean -> Set.empty
  TChar -> Set.empty
  TUnit -> Set.empty
  TAny -> Set.empty
  TArray e -> freeRigidVars e
  TAdt _ args -> foldl (\acc a -> Set.union acc (freeRigidVars a)) Set.empty args
  TApp c args -> foldl (\acc a -> Set.union acc (freeRigidVars a)) (freeRigidVars c) args
  TFunc a b -> Set.union (freeRigidVars a) (freeRigidVars b)
  TRecord r -> freeRigidVars r
  TRow fields mTail ->
    let s1 = foldl (\acc (Tuple _ v) -> Set.union acc (freeRigidVars v)) Set.empty fields
    in case mTail of
      Nothing -> s1
      Just t -> Set.union s1 (freeRigidVars t)

-- | Convert a zonked `Ty` into `CoreFnType`, flattening curried `TFunc` into `CFFunc`.
tyToCoreFn :: Subst -> Map Int String -> Ty -> CoreFnType
tyToCoreFn subst metaNames ty = go (applySubst subst ty)
  where
  go = case _ of
    TMeta n -> case Map.lookup n metaNames of
      Just name -> CFTypeVar name
      Nothing -> CFAny
    TRigid v -> CFTypeVar v
    TInt -> CFInt
    TNumber -> CFNumber
    TString -> CFString
    TBoolean -> CFBoolean
    TChar -> CFChar
    TUnit -> CFUnit
    TAny -> CFAny
    TArray e -> CFArray (go e)
    TAdt fqn args -> CFAdt fqn (map go args)
    TApp c args -> CFTypeApp (go c) (map go args)
    TFunc a b ->
      let
        a' = go a
        b' = go b
      in
        case b' of
          CFFunc args ret -> CFFunc (Array.cons a' args) ret
          _ -> CFFunc [ a' ] b'
    TRecord r -> CFRecord (go r)
    TRow fields mTail ->
      CFRow (map (\(Tuple k v) -> Tuple k (go v)) fields) (map go mTail)

constraintToCoreFn :: Subst -> Map Int String -> TyConstraint -> Tuple (Array String) (Array CoreFnType)
constraintToCoreFn subst metaNames c =
  Tuple c.classFqn (map (tyToCoreFn subst metaNames) c.args)

schemeToCoreFn :: Subst -> Map Int String -> Scheme -> CoreFnType
schemeToCoreFn subst metaNames scheme =
  let
    body0 = tyToCoreFn subst metaNames scheme.ty
    body1 =
      if Array.null scheme.constraints then body0
      else CFConstrainedType (map (constraintToCoreFn subst metaNames) scheme.constraints) body0
  in
    if Array.null scheme.vars then body1
    else CFForAll scheme.vars body1

showTy :: Subst -> Ty -> String
showTy subst ty = go (applySubst subst ty)
  where
  go = case _ of
    TMeta n -> "?t" <> show n
    TRigid v -> v
    TInt -> "Int"
    TNumber -> "Number"
    TString -> "String"
    TBoolean -> "Boolean"
    TChar -> "Char"
    TUnit -> "Unit"
    TAny -> "Any"
    TArray e -> "Array (" <> go e <> ")"
    TAdt fqn args ->
      let base = intercalate "." fqn
      in if Array.null args then base else base <> " " <> intercalate " " (map goAtom args)
    TApp c args ->
      goAtom c <> " " <> intercalate " " (map goAtom args)
    TFunc a b ->
      let lhs = case a of
            TFunc _ _ -> "(" <> go a <> ")"
            _ -> go a
      in lhs <> " -> " <> go b
    TRecord r -> "{" <> showRow r <> "}"
    TRow _ _ -> "(" <> showRow ty <> ")"
  goAtom t = case t of
    TFunc _ _ -> "(" <> go t <> ")"
    TAdt _ args | not (Array.null args) -> "(" <> go t <> ")"
    TApp _ _ -> "(" <> go t <> ")"
    TArray _ -> "(" <> go t <> ")"
    _ -> go t
  showRow = case _ of
    TRow fields mTail ->
      let
        fs = intercalate ", " (map (\(Tuple k v) -> k <> " :: " <> go v) fields)
        tl = case mTail of
          Nothing -> ""
          Just t -> " | " <> go t
      in
        if Array.null fields && mTail == Nothing then ""
        else " " <> fs <> tl <> " "
    other -> " | " <> go other <> " "

showConstraint :: Subst -> TyConstraint -> String
showConstraint subst c =
  intercalate "." c.classFqn
    <> (if Array.null c.args then "" else " " <> intercalate " " (map (showTy subst) c.args))
