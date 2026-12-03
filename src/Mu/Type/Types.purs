module Mu.Type.Types
  ( Ty(..)
  , Scheme
  , Subst
  , emptySubst
  , monoScheme
  , applySubst
  , substRigid
  , freeMetas
  , freeRigidVars
  , tyToCoreFn
  , schemeToCoreFn
  , showTy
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
-- | Binary `TFunc` makes HM unification simple and exact; flattened to
-- | `CFFunc` when converting to `tcorefn`.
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

type Scheme =
  { vars :: Array String
  , ty :: Ty
  }

type Subst = Map Int Ty

emptySubst :: Subst
emptySubst = Map.empty

monoScheme :: Ty -> Scheme
monoScheme ty = { vars: [], ty }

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
    TApp c args -> TApp (go c) (map go args)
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
    TApp c args -> TApp (go c) (map go args)
    TFunc a b -> TFunc (go a) (go b)
    TRecord r -> TRecord (go r)
    TRow fields mTail ->
      TRow (map (\(Tuple k v) -> Tuple k (go v)) fields) (map go mTail)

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

schemeToCoreFn :: Subst -> Map Int String -> Scheme -> CoreFnType
schemeToCoreFn subst metaNames scheme =
  let body = tyToCoreFn subst metaNames scheme.ty
  in
    if Array.null scheme.vars then body
    else CFForAll scheme.vars body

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
          Just t -> (if Array.null fields then " " else " ") <> "| " <> go t
      in
        if Array.null fields && mTail == Nothing then ""
        else " " <> fs <> tl <> " "
    other -> " | " <> go other <> " "
