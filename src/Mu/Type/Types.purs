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
  , mkAdtApp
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
  | TForall (Array String) Ty
  | TConstrained (Array TyConstraint) Ty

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

mkAdtApp :: Array String -> Array Ty -> Ty
mkAdtApp fqn allArgs =
  if fqn == [ "Prim", "Array" ] then
    case allArgs of
      [ e ] -> TArray e
      _ -> TAdt fqn allArgs
  else if fqn == [ "Prim", "Function" ] then
    case allArgs of
      [ a, b ] -> TFunc a b
      _ -> TAdt fqn allArgs
  else if fqn == [ "Prim", "Record" ] then
    case allArgs of
      [ r ] -> TRecord r
      _ -> TAdt fqn allArgs
  else
    TAdt fqn allArgs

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
    TAdt fqn args -> mkAdtApp fqn (map go args)
    TApp c args ->
      let
        c' = go c
        args' = map go args
      in
        case c' of
          TAdt fqn prefix -> mkAdtApp fqn (prefix <> args')
          TApp inner prefix -> TApp inner (prefix <> args')
          _ -> TApp c' args'
    TFunc a b -> TFunc (go a) (go b)
    TRecord r -> TRecord (go r)
    TRow fields mTail ->
      let
        fields' = map (\(Tuple k v) -> Tuple k (go v)) fields
      in
        case map go mTail of
          Just (TRow moreFields deepTail) ->
            let combined = fields' <> moreFields
            in case deepTail of
              Just dt | Array.null combined -> dt
              _ -> TRow combined deepTail
          Just tl | Array.null fields' -> tl
          otherTail ->
            TRow fields' otherTail
    TForall vs body ->
      let
        bodyMetas = rawMetas body
        metaRigids =
          foldl
            (\acc m -> case Map.lookup m s of
              Nothing -> acc
              Just t -> Set.union acc (freeRigidVars (go t))
            )
            Set.empty
            bodyMetas
        hasCapture = Array.any (\v -> Set.member v metaRigids) vs
      in
        if not hasCapture then
          TForall vs (go body)
        else
          let
            avoid0 = Set.union metaRigids (Set.union (freeRigidVars body) (Set.fromFoldable vs))
            pickFresh base avoid = goN 1
              where
              goN n =
                let cand = base <> "$" <> show n
                in if Set.member cand avoid then goN (n + 1) else cand
            renamed =
              foldl
                (\acc v ->
                  if Set.member v metaRigids then
                    let v' = pickFresh v acc.avoid
                    in
                      { avoid: Set.insert v' acc.avoid
                      , vs: Array.snoc acc.vs v'
                      , sub: Map.insert v (TRigid v') acc.sub
                      }
                  else
                    acc { vs = Array.snoc acc.vs v }
                )
                { avoid: avoid0, vs: [], sub: Map.empty }
                vs
          in
            TForall renamed.vs (go (substRigid renamed.sub body))
    TConstrained cs body -> TConstrained (map (\c -> c { args = map go c.args }) cs) (go body)

  rawMetas :: Ty -> Array Int
  rawMetas = goM []
    where
    goM acc = case _ of
      TMeta n -> Array.snoc acc n
      TArray t -> goM acc t
      TAdt _ args -> foldl goM acc args
      TApp c args -> foldl goM (goM acc c) args
      TFunc a b -> goM (goM acc a) b
      TRecord r -> goM acc r
      TRow fs mTail ->
        let acc1 = foldl (\a (Tuple _ t) -> goM a t) acc fs
        in case mTail of
          Nothing -> acc1
          Just tl -> goM acc1 tl
      TForall _ b -> goM acc b
      TConstrained cs b ->
        let acc1 = foldl (\a c -> foldl goM a c.args) acc cs
        in goM acc1 b
      _ -> acc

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
    TAdt fqn args -> mkAdtApp fqn (map go args)
    TApp c args ->
      let
        c' = go c
        args' = map go args
      in
        case c' of
          TAdt fqn prefix -> mkAdtApp fqn (prefix <> args')
          TApp inner prefix -> TApp inner (prefix <> args')
          _ -> TApp c' args'
    TFunc a b -> TFunc (go a) (go b)
    TRecord r -> TRecord (go r)
    TRow fields mTail ->
      let
        fields' = map (\(Tuple k v) -> Tuple k (go v)) fields
      in
        case map go mTail of
          Just (TRow moreFields deepTail) ->
            let combined = fields' <> moreFields
            in case deepTail of
              Just dt | Array.null combined -> dt
              _ -> TRow combined deepTail
          Just tl | Array.null fields' -> tl
          otherTail ->
            TRow fields' otherTail
    TForall vs body ->
      let
        m' = foldl (\acc v -> Map.delete v acc) m vs
        rhsRigids = foldl (\s t -> Set.union s (freeRigidVars t)) Set.empty (Array.fromFoldable (Map.values m'))
        hasCapture = Array.any (\v -> Set.member v rhsRigids) vs
      in
        if not hasCapture then
          TForall vs (substRigid m' body)
        else
          let
            avoid0 = Set.union rhsRigids (Set.union (freeRigidVars body) (Set.fromFoldable vs))
            pickFresh base avoid = goN 1
              where
              goN n =
                let cand = base <> "$" <> show n
                in if Set.member cand avoid then goN (n + 1) else cand
            renamed =
              foldl
                (\acc v ->
                  if Set.member v rhsRigids then
                    let v' = pickFresh v acc.avoid
                    in
                      { avoid: Set.insert v' acc.avoid
                      , vs: Array.snoc acc.vs v'
                      , sub: Map.insert v (TRigid v') acc.sub
                      }
                  else
                    acc { vs = Array.snoc acc.vs v }
                )
                { avoid: avoid0, vs: [], sub: m' }
                vs
          in
            TForall renamed.vs (substRigid renamed.sub body)
    TConstrained cs body ->
      TConstrained (map (substRigidConstraint m) cs) (go body)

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
    TForall _ body -> collect body st
    TConstrained cs body ->
      let st1 = foldl (\acc c -> foldl (\a x -> collect x a) acc c.args) st cs
      in collect body st1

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
  TForall vs body ->
    foldl (\s v -> Set.delete v s) (freeRigidVars body) vs
  TConstrained cs body ->
    let s1 = foldl (\acc c -> foldl (\a x -> Set.union a (freeRigidVars x)) acc c.args) Set.empty cs
    in Set.union s1 (freeRigidVars body)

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
    TAdt [ "Prim", "Symbol", s ] [] -> CFTypeLevelString s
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
    TForall vs body ->
      CFForAll vs (go body)
    TConstrained cs body ->
      CFConstrainedType (map (\c -> Tuple c.classFqn (map go c.args)) cs) (go body)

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
    TArray e -> "Array " <> goAtom e
    TAdt [ "Prim", "Symbol", s ] [] -> "\"" <> s <> "\""
    TAdt [ "Prim", name ] args ->
      if Array.null args then name else name <> " " <> intercalate " " (map goAtom args)
    TAdt fqn args ->
      let base = intercalate "." fqn
      in if Array.null args then base else base <> " " <> intercalate " " (map goAtom args)
    TApp c args ->
      goAtom c <> " " <> intercalate " " (map goAtom args)
    TFunc a b ->
      let lhs = case a of
            TFunc _ _ -> "(" <> go a <> ")"
            TForall _ _ -> "(" <> go a <> ")"
            TConstrained _ _ -> "(" <> go a <> ")"
            _ -> go a
      in lhs <> " -> " <> go b
    TRecord r -> case r of
      TRow _ _ -> "{" <> showRow r <> "}"
      _ -> "Record " <> goAtom r
    r@(TRow _ _) -> "(" <> showRow r <> ")"
    TForall vs body -> "forall " <> intercalate " " vs <> ". " <> go body
    TConstrained cs body -> intercalate " => " (map (showConstraint subst) cs) <> " => " <> go body
  goAtom t = case t of
    TFunc _ _ -> "(" <> go t <> ")"
    TForall _ _ -> "(" <> go t <> ")"
    TConstrained _ _ -> "(" <> go t <> ")"
    TAdt _ args | not (Array.null args) -> "(" <> go t <> ")"
    TApp _ _ -> "(" <> go t <> ")"
    TArray _ -> "(" <> go t <> ")"
    TRecord (TRow _ _) -> go t
    TRecord _ -> "(" <> go t <> ")"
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
  let
    clsName = case c.classFqn of
      [ "Prim", name ] -> name
      _ -> intercalate "." c.classFqn
    showArg t = case applySubst subst t of
      TFunc _ _ -> "(" <> showTy subst t <> ")"
      TForall _ _ -> "(" <> showTy subst t <> ")"
      TConstrained _ _ -> "(" <> showTy subst t <> ")"
      TAdt _ args | not (Array.null args) -> "(" <> showTy subst t <> ")"
      TApp _ _ -> "(" <> showTy subst t <> ")"
      TArray _ -> "(" <> showTy subst t <> ")"
      _ -> showTy subst t
  in
    clsName
      <> (if Array.null c.args then "" else " " <> intercalate " " (map showArg c.args))
