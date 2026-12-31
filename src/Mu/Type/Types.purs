module Mu.Type.Types
  ( Ty(..)
  , TyConstraint
  , Scheme
  , Subst
  , emptySubst
  , monoScheme
  , applySubst
  , applySubstConstraint
  , derefMeta
  , substRigid
  , substRigidConstraint
  , mkAdtApp
  , tyHasAny
  , schemeHasAny
  , freeMetas
  , occursMeta
  , tyHasRawMetaMemo
  , hasFreeMeta
  , hasOuterFreeMeta
  , freeMetasConstraint
  , freeRigidVars
  , tyToCoreFn
  , tyToCoreFnWith
  , tyToCoreFnMemo
  , tyToCoreFnMemoWithSize
  , constraintToCoreFn
  , constraintToCoreFnWith
  , constraintToCoreFnMemo
  , constraintToCoreFnMemoWithSize
  , schemeToCoreFn
  , schemeToCoreFnWith
  , schemeToCoreFnMemo
  , schemeToCoreFnMemoWithSize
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
import Mu.CoreFn.Types (CoreFnType(..), NewtypeCFInfo, cfAvoidCapture)
import Mu.Pure (PtrMemo, emptyBuf, finishBuf, ptrMemoApply, pushBuf)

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
  | TForall (Array String) (Array Int) Ty
  | TConstrained (Array TyConstraint) Ty

derive instance Eq Ty

type TyConstraint =
  { classFqn :: Array String
  , args :: Array Ty
  }

type Scheme =
  { vars :: Array String
  , visibleVars :: Array Int
  , constraints :: Array TyConstraint
  , ty :: Ty
  }

type Subst = Map Int Ty

emptySubst :: Subst
emptySubst = Map.empty

monoScheme :: Ty -> Scheme
monoScheme ty = { vars: [], visibleVars: [], constraints: [], ty }

mkAdtApp :: Array String -> Array Ty -> Ty
mkAdtApp fqn allArgs =
  if Array.null allArgs then
    if fqn == [ "Prim", "Int" ] then TInt
    else if fqn == [ "Prim", "Number" ] then TNumber
    else if fqn == [ "Prim", "String" ] then TString
    else if fqn == [ "Prim", "Boolean" ] then TBoolean
    else if fqn == [ "Prim", "Char" ] then TChar
    else if fqn == [ "Data", "Unit", "Unit" ] then TUnit
    else TAdt fqn allArgs
  else if fqn == [ "Prim", "Array" ] then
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

-- | Sharing-preserving substitution: returns the original `Ty` reference (zero allocations)
-- | whenever no meta variable inside `ty` is bound in `s`.
applySubst :: Subst -> Ty -> Ty
applySubst s ty =
  if Map.size s == 0 then ty
  else applySubstNonEmpty s ty

applySubstNonEmpty :: Subst -> Ty -> Ty
applySubstNonEmpty s ty =
  case goOpt ty of
    Nothing -> ty
    Just ty' -> ty'
  where
  go :: Ty -> Ty
  go t = case goOpt t of
    Nothing -> t
    Just t' -> t'

  mapTyOpt :: Array Ty -> Maybe (Array Ty)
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

  mapFieldOpt :: Array (Tuple String Ty) -> Maybe (Array (Tuple String Ty))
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

  mapConstraintOpt :: Array TyConstraint -> Maybe (Array TyConstraint)
  mapConstraintOpt xs =
    let
      n = Array.length xs
      scan i =
        if i >= n then Nothing
        else case Array.index xs i of
          Nothing -> Nothing
          Just c -> case mapTyOpt c.args of
            Nothing -> scan (i + 1)
            Just args' ->
              let
                prefix = Array.slice 0 i xs
                rest = Array.slice (i + 1) n xs
              in
                Just (prefix <> [ c { args = args' } ] <> map (\c2 -> case mapTyOpt c2.args of
                  Nothing -> c2
                  Just as2 -> c2 { args = as2 }) rest)
    in
      scan 0

  goOpt :: Ty -> Maybe Ty
  goOpt = case _ of
    TMeta n -> case Map.lookup n s of
      Nothing -> Nothing
      Just t -> Just (go t)
    TRigid _ -> Nothing
    TInt -> Nothing
    TNumber -> Nothing
    TString -> Nothing
    TBoolean -> Nothing
    TChar -> Nothing
    TUnit -> Nothing
    TAny -> Nothing
    TArray t -> map TArray (goOpt t)
    TAdt fqn args -> map (mkAdtApp fqn) (mapTyOpt args)
    TApp c args ->
      let
        mc' = goOpt c
        mArgs' = mapTyOpt args
      in
        case mc', mArgs' of
          Nothing, Nothing -> Nothing
          _, _ ->
            let
              c' = case mc' of
                Nothing -> c
                Just x -> x
              args' = case mArgs' of
                Nothing -> args
                Just x -> x
            in
              Just case c' of
                TAdt fqn prefix -> mkAdtApp fqn (prefix <> args')
                TApp inner prefix -> TApp inner (prefix <> args')
                _ -> TApp c' args'
    TFunc a b ->
      case goOpt a, goOpt b of
        Nothing, Nothing -> Nothing
        Just a', Nothing -> Just (TFunc a' b)
        Nothing, Just b' -> Just (TFunc a b')
        Just a', Just b' -> Just (TFunc a' b')
    TRecord r -> map TRecord (goOpt r)
    TRow fields mTail ->
      let
        mFields' = mapFieldOpt fields
        mTail' = case mTail of
          Nothing -> Nothing
          Just tl -> map Just (goOpt tl)
        needsFlatten = case mTail' of
          Just (Just (TRow _ _)) -> true
          Just (Just _) -> Array.null fields
          _ -> false
      in
        if not needsFlatten then
          case mFields', mTail' of
            Nothing, Nothing -> Nothing
            Just fs', Nothing -> Just (TRow fs' mTail)
            Nothing, Just tl' -> Just (TRow fields tl')
            Just fs', Just tl' -> Just (TRow fs' tl')
        else
          let
            fields' = case mFields' of
              Nothing -> fields
              Just fs' -> fs'
            tailVal = case mTail' of
              Just t -> t
              Nothing -> mTail
          in
            Just case tailVal of
              Just (TRow moreFields deepTail) ->
                let combined = fields' <> moreFields
                in case deepTail of
                  Just dt | Array.null combined -> dt
                  _ -> TRow combined deepTail
              Just tl | Array.null fields' -> tl
              otherTail ->
                TRow fields' otherTail
    TForall vs vis body ->
      if not (hasBoundMeta body) then Nothing
      else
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
            map (TForall vs vis) (goOpt body)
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
              Just (TForall renamed.vs vis (go (substRigid renamed.sub body)))
    TConstrained cs body ->
      let
        mCs' = mapConstraintOpt cs
        mBody' = goOpt body
      in
        case mCs', mBody' of
          Nothing, Nothing -> Nothing
          Just cs', Nothing -> Just (TConstrained cs' body)
          Nothing, Just body' -> Just (TConstrained cs body')
          Just cs', Just body' -> Just (TConstrained cs' body')

  hasBoundMeta :: Ty -> Boolean
  hasBoundMeta = case _ of
    TMeta n -> Map.member n s
    TArray t -> hasBoundMeta t
    TAdt _ args -> Array.any hasBoundMeta args
    TApp c args -> hasBoundMeta c || Array.any hasBoundMeta args
    TFunc a b -> hasBoundMeta a || hasBoundMeta b
    TRecord r -> hasBoundMeta r
    TRow fs mTail ->
      Array.any (\(Tuple _ t) -> hasBoundMeta t) fs
        || case mTail of
          Nothing -> false
          Just tl -> hasBoundMeta tl
    TForall _ _ b -> hasBoundMeta b
    TConstrained cs b ->
      Array.any (\c -> Array.any hasBoundMeta c.args) cs || hasBoundMeta b
    _ -> false

  rawMetas :: Ty -> Array Int
  rawMetas t0 = finishBuf (goM emptyBuf t0)
    where
    goM acc = case _ of
      TMeta n -> pushBuf acc n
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
      TForall _ _ b -> goM acc b
      TConstrained cs b ->
        let acc1 = foldl (\a c -> foldl goM a c.args) acc cs
        in goM acc1 b
      _ -> acc

applySubstConstraint :: Subst -> TyConstraint -> TyConstraint
applySubstConstraint s c = c { args = map (applySubst s) c.args }

-- | Follow top-level `TMeta` bindings in `s` without traversing compound subtrees (zero allocations).
derefMeta :: Subst -> Ty -> Ty
derefMeta s =
  if Map.size s == 0 then identity
  else go
  where
  go ty = case ty of
    TMeta n -> case Map.lookup n s of
      Just t -> go t
      Nothing -> ty
    _ -> ty

-- | Sharing-preserving rigid variable substitution: returns the original `Ty` reference
-- | whenever no rigid variable inside `ty` is bound in `m`.
substRigid :: Map String Ty -> Ty -> Ty
substRigid m ty =
  let sz = Map.size m
  in
    if sz == 0 then ty
    else if sz == 1 then
      case Array.head (Map.toUnfoldable m :: Array (Tuple String Ty)) of
        Just (Tuple key value) -> substRigidOne key value ty
        Nothing -> ty
    else substRigidNonEmpty m ty

substRigidOne :: String -> Ty -> Ty -> Ty
substRigidOne k0 v0 ty =
  case goOpt ty of
    Nothing -> ty
    Just ty' -> ty'
  where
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

  goOpt = case _ of
    TRigid v -> if v == k0 then Just v0 else Nothing
    TMeta _ -> Nothing
    TInt -> Nothing
    TNumber -> Nothing
    TString -> Nothing
    TBoolean -> Nothing
    TChar -> Nothing
    TUnit -> Nothing
    TAny -> Nothing
    TArray t -> map TArray (goOpt t)
    TAdt fqn args -> map (mkAdtApp fqn) (mapTyOpt args)
    TApp c args ->
      let
        mc' = goOpt c
        mArgs' = mapTyOpt args
      in
        case mc', mArgs' of
          Nothing, Nothing -> Nothing
          _, _ ->
            let
              c' = case mc' of
                Nothing -> c
                Just x -> x
              args' = case mArgs' of
                Nothing -> args
                Just x -> x
            in
              Just case c' of
                TAdt fqn prefix -> mkAdtApp fqn (prefix <> args')
                TApp inner prefix -> TApp inner (prefix <> args')
                _ -> TApp c' args'
    TFunc a b ->
      case goOpt a, goOpt b of
        Nothing, Nothing -> Nothing
        Just a', Nothing -> Just (TFunc a' b)
        Nothing, Just b' -> Just (TFunc a b')
        Just a', Just b' -> Just (TFunc a' b')
    TRecord r -> map TRecord (goOpt r)
    TRow fields mTail ->
      let
        mFields' = mapFieldOpt fields
        mTail' = case mTail of
          Nothing -> Nothing
          Just tl -> map Just (goOpt tl)
        needsFlatten = case mTail' of
          Just (Just (TRow _ _)) -> true
          Just (Just _) -> Array.null fields
          _ -> false
      in
        if not needsFlatten then
          case mFields', mTail' of
            Nothing, Nothing -> Nothing
            Just fs', Nothing -> Just (TRow fs' mTail)
            Nothing, Just tl' -> Just (TRow fields tl')
            Just fs', Just tl' -> Just (TRow fs' tl')
        else
          let
            fields' = case mFields' of
              Nothing -> fields
              Just fs' -> fs'
            tailVal = case mTail' of
              Just t -> t
              Nothing -> mTail
          in
            Just case tailVal of
              Just (TRow moreFields deepTail) ->
                let combined = fields' <> moreFields
                in case deepTail of
                  Just dt | Array.null combined -> dt
                  _ -> TRow combined deepTail
              Just tl | Array.null fields' -> tl
              otherTail -> TRow fields' otherTail
    TForall vs vis body ->
      if Array.elem k0 vs then Nothing
      else
        let rhsRigids = freeRigidVars v0
        in
          if not (Array.any (\v -> Set.member v rhsRigids) vs) then
            map (TForall vs vis) (goOpt body)
          else
            Just (substRigidNonEmpty (Map.insert k0 v0 Map.empty) (TForall vs vis body))
    TConstrained cs body ->
      let
        mBody' = goOpt body
        csChanged = Array.any (\c -> case mapTyOpt c.args of
          Nothing -> false
          Just _ -> true) cs
      in
        if not csChanged then map (TConstrained cs) mBody'
        else
          let
            cs' = map (\c -> case mapTyOpt c.args of
              Nothing -> c
              Just as' -> c { args = as' }) cs
            body' = case mBody' of
              Nothing -> body
              Just x -> x
          in
            Just (TConstrained cs' body')

tyHasAny :: Ty -> Boolean
tyHasAny = case _ of
  TAny -> true
  TArray e -> tyHasAny e
  TAdt _ args -> Array.any tyHasAny args
  TApp c args -> tyHasAny c || Array.any tyHasAny args
  TFunc a b -> tyHasAny a || tyHasAny b
  TRecord r -> tyHasAny r
  TRow fs mTl ->
    Array.any (\(Tuple _ t) -> tyHasAny t) fs
      || case mTl of
        Nothing -> false
        Just tl -> tyHasAny tl
  TForall _ _ b -> tyHasAny b
  TConstrained cs b ->
    Array.any (\c -> Array.any tyHasAny c.args) cs || tyHasAny b
  _ -> false

schemeHasAny :: Scheme -> Boolean
schemeHasAny sc =
  tyHasAny sc.ty || Array.any (\c -> Array.any tyHasAny c.args) sc.constraints

substRigidNonEmpty :: Map String Ty -> Ty -> Ty
substRigidNonEmpty m ty =
  case goOpt ty of
    Nothing -> ty
    Just ty' -> ty'
  where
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

  mapConstraintOpt xs =
    let
      n = Array.length xs
      scan i =
        if i >= n then Nothing
        else case Array.index xs i of
          Nothing -> Nothing
          Just c -> case mapTyOpt c.args of
            Nothing -> scan (i + 1)
            Just args' ->
              Just (Array.slice 0 i xs <> [ c { args = args' } ] <> map (\c2 -> case mapTyOpt c2.args of
                Nothing -> c2
                Just as2 -> c2 { args = as2 }) (Array.slice (i + 1) n xs))
    in
      scan 0

  goOpt = case _ of
    TRigid v -> Map.lookup v m
    TMeta _ -> Nothing
    TInt -> Nothing
    TNumber -> Nothing
    TString -> Nothing
    TBoolean -> Nothing
    TChar -> Nothing
    TUnit -> Nothing
    TAny -> Nothing
    TArray t -> map TArray (goOpt t)
    TAdt fqn args -> map (mkAdtApp fqn) (mapTyOpt args)
    TApp c args ->
      let
        mc' = goOpt c
        mArgs' = mapTyOpt args
      in
        case mc', mArgs' of
          Nothing, Nothing -> Nothing
          _, _ ->
            let
              c' = case mc' of
                Nothing -> c
                Just x -> x
              args' = case mArgs' of
                Nothing -> args
                Just x -> x
            in
              Just case c' of
                TAdt fqn prefix -> mkAdtApp fqn (prefix <> args')
                TApp inner prefix -> TApp inner (prefix <> args')
                _ -> TApp c' args'
    TFunc a b ->
      case goOpt a, goOpt b of
        Nothing, Nothing -> Nothing
        Just a', Nothing -> Just (TFunc a' b)
        Nothing, Just b' -> Just (TFunc a b')
        Just a', Just b' -> Just (TFunc a' b')
    TRecord r -> map TRecord (goOpt r)
    TRow fields mTail ->
      let
        mFields' = mapFieldOpt fields
        mTail' = case mTail of
          Nothing -> Nothing
          Just tl -> map Just (goOpt tl)
        needsFlatten = case mTail' of
          Just (Just (TRow _ _)) -> true
          Just (Just _) -> Array.null fields
          _ -> false
      in
        if not needsFlatten then
          case mFields', mTail' of
            Nothing, Nothing -> Nothing
            Just fs', Nothing -> Just (TRow fs' mTail)
            Nothing, Just tl' -> Just (TRow fields tl')
            Just fs', Just tl' -> Just (TRow fs' tl')
        else
          let
            fields' = case mFields' of
              Nothing -> fields
              Just fs' -> fs'
            tailVal = case mTail' of
              Just t -> t
              Nothing -> mTail
          in
            Just case tailVal of
              Just (TRow moreFields deepTail) ->
                let combined = fields' <> moreFields
                in case deepTail of
                  Just dt | Array.null combined -> dt
                  _ -> TRow combined deepTail
              Just tl | Array.null fields' -> tl
              otherTail ->
                TRow fields' otherTail
    TForall vs vis body ->
      let
        m' = foldl (\acc v -> Map.delete v acc) m vs
      in
        if Map.size m' == 0 then Nothing
        else
          let
            rhsRigids = foldl (\s t -> Set.union s (freeRigidVars t)) Set.empty (Array.fromFoldable (Map.values m'))
            hasCapture = Array.any (\v -> Set.member v rhsRigids) vs
          in
            if not hasCapture then
              map (TForall vs vis) (substRigidOpt m' body)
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
                Just (TForall renamed.vs vis (substRigid renamed.sub body))
    TConstrained cs body ->
      let
        mCs' = mapConstraintOpt cs
        mBody' = goOpt body
      in
        case mCs', mBody' of
          Nothing, Nothing -> Nothing
          Just cs', Nothing -> Just (TConstrained cs' body)
          Nothing, Just body' -> Just (TConstrained cs body')
          Just cs', Just body' -> Just (TConstrained cs' body')

substRigidOpt :: Map String Ty -> Ty -> Maybe Ty
substRigidOpt m ty =
  if Map.size m == 0 then Nothing
  else Just (substRigidNonEmpty m ty)

substRigidConstraint :: Map String Ty -> TyConstraint -> TyConstraint
substRigidConstraint m c =
  if Map.size m == 0 then c
  else c { args = map (substRigidNonEmpty m) c.args }

-- | Memoized pure check for whether an immutable `Ty` tree contains any `TMeta` constructor.
-- | Independent of `Subst`: if `false`, `occursMeta s n ty` is guaranteed `false` under every `Subst`.
tyHasRawMetaMemo :: PtrMemo -> Ty -> Boolean
tyHasRawMetaMemo memo = go
  where
  go = case _ of
    TMeta _ -> true
    TRigid _ -> false
    TInt -> false
    TNumber -> false
    TString -> false
    TBoolean -> false
    TChar -> false
    TUnit -> false
    TAny -> false
    TAdt _ [] -> false
    t -> ptrMemoApply memo goCompound t

  goCompound = case _ of
    TArray e -> go e
    TAdt _ args -> Array.any go args
    TApp c args -> go c || Array.any go args
    TFunc a b -> go a || go b
    TRecord r -> go r
    TRow fields mTail ->
      Array.any (\(Tuple _ v) -> go v) fields
        || case mTail of
          Nothing -> false
          Just tl -> go tl
    TForall _ _ body -> go body
    TConstrained cs body ->
      Array.any (\c -> Array.any go c.args) cs || go body
    _ -> false

-- | Zero-allocation occurs check: returns true iff `target` occurs free in `ty` under `s`.
occursMeta :: Subst -> Int -> Ty -> Boolean
occursMeta s target = go
  where
  hasSub = Map.size s > 0
  go = case _ of
    TMeta n ->
      if n == target then true
      else if hasSub then
        case Map.lookup n s of
          Nothing -> false
          Just t -> go t
      else false
    TRigid _ -> false
    TInt -> false
    TNumber -> false
    TString -> false
    TBoolean -> false
    TChar -> false
    TUnit -> false
    TAny -> false
    TArray e -> go e
    TAdt _ args -> Array.any go args
    TApp c args -> go c || Array.any go args
    TFunc a b -> go a || go b
    TRecord r -> go r
    TRow fields mTail ->
      Array.any (\(Tuple _ v) -> go v) fields
        || case mTail of
          Nothing -> false
          Just tl -> go tl
    TForall _ _ body -> go body
    TConstrained cs body ->
      Array.any (\c -> Array.any go c.args) cs || go body

-- | Collect free unification variables in deterministic left-to-right order
-- | without deep-copying `ty` through `applySubst`.
freeMetas :: Subst -> Ty -> Array Int
freeMetas s ty =
  finishBuf (collect ty { seen: Set.empty, acc: emptyBuf }).acc
  where
  hasSub = Map.size s > 0
  collect t st = case t of
    TMeta n ->
      if hasSub then
        case Map.lookup n s of
          Just t' -> collect t' st
          Nothing ->
            if Set.member n st.seen then st
            else { seen: Set.insert n st.seen, acc: pushBuf st.acc n }
      else if Set.member n st.seen then st
      else { seen: Set.insert n st.seen, acc: pushBuf st.acc n }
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
    TForall _ _ body -> collect body st
    TConstrained cs body ->
      let st1 = foldl (\acc c -> foldl (\a x -> collect x a) acc c.args) st cs
      in collect body st1

-- | Zero-allocation check whether `ty` contains any unresolved unification variable.
hasFreeMeta :: Subst -> Ty -> Boolean
hasFreeMeta s = go
  where
  hasSub = Map.size s > 0
  go = case _ of
    TMeta n ->
      if hasSub then
        case Map.lookup n s of
          Nothing -> true
          Just t -> go t
      else true
    TRigid _ -> false
    TInt -> false
    TNumber -> false
    TString -> false
    TBoolean -> false
    TChar -> false
    TUnit -> false
    TAny -> false
    TArray e -> go e
    TAdt _ args -> Array.any go args
    TApp c args -> go c || Array.any go args
    TFunc a b -> go a || go b
    TRecord r -> go r
    TRow fields mTail ->
      Array.any (\(Tuple _ v) -> go v) fields
        || case mTail of
          Nothing -> false
          Just tl -> go tl
    TForall _ _ body -> go body
    TConstrained cs body ->
      Array.any (\c -> Array.any go c.args) cs || go body

-- | Zero-allocation check whether `ty` contains any unresolved unification variable NOT in `ignore`.
hasOuterFreeMeta :: Subst -> Set Int -> Ty -> Boolean
hasOuterFreeMeta s ignore = go
  where
  hasSub = Map.size s > 0
  go = case _ of
    TMeta n ->
      if hasSub then
        case Map.lookup n s of
          Nothing -> not (Set.member n ignore)
          Just t -> go t
      else not (Set.member n ignore)
    TRigid _ -> false
    TInt -> false
    TNumber -> false
    TString -> false
    TBoolean -> false
    TChar -> false
    TUnit -> false
    TAny -> false
    TArray e -> go e
    TAdt _ args -> Array.any go args
    TApp c args -> go c || Array.any go args
    TFunc a b -> go a || go b
    TRecord r -> go r
    TRow fields mTail ->
      Array.any (\(Tuple _ v) -> go v) fields
        || case mTail of
          Nothing -> false
          Just tl -> go tl
    TForall _ _ body -> go body
    TConstrained cs body ->
      Array.any (\c -> Array.any go c.args) cs || go body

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
  TForall vs _ body ->
    foldl (\s v -> Set.delete v s) (freeRigidVars body) vs
  TConstrained cs body ->
    let s1 = foldl (\acc c -> foldl (\a x -> Set.union a (freeRigidVars x)) acc c.args) Set.empty cs
    in Set.union s1 (freeRigidVars body)

clampSize :: Int -> Int
clampSize n = if n > 1000000000 then 1000000000 else n

cfTypeSizeMemo :: Maybe PtrMemo -> CoreFnType -> Int
cfTypeSizeMemo mSizeMemo = go
  where
  go ty = case ty of
    CFInt -> 1
    CFNumber -> 1
    CFString -> 1
    CFBoolean -> 1
    CFChar -> 1
    CFUnit -> 1
    CFAny -> 1
    CFTypeLevelString _ -> 1
    CFTypeVar _ -> 1
    _ -> case mSizeMemo of
      Nothing -> goCompound ty
      Just memo -> ptrMemoApply memo goCompound ty

  goCompound = case _ of
    CFAdt _ args -> clampSize (1 + goArgs args)
    CFArray t -> clampSize (1 + go t)
    CFTypeApp c args -> clampSize (1 + go c + goArgs args)
    CFFunc args ret -> clampSize (1 + goArgs args + go ret)
    CFRecord r -> clampSize (1 + go r)
    CFRow fs mTail ->
      clampSize
        (1 + goFields fs + case mTail of
          Just t -> go t
          Nothing -> 0)
    CFForAll _ b -> clampSize (1 + go b)
    CFTypeLam _ b -> clampSize (1 + go b)
    CFConstrainedType cs b -> clampSize (1 + goConstraints cs + go b)
    _ -> 1

  goArgs args = goA 0 0
    where
    n = Array.length args
    goA i acc =
      if i >= n || acc >= 1000000000 then acc
      else case Array.index args i of
        Just a -> goA (i + 1) (clampSize (acc + go a))
        Nothing -> acc

  goFields fs = goF 0 0
    where
    n = Array.length fs
    goF i acc =
      if i >= n || acc >= 1000000000 then acc
      else case Array.index fs i of
        Just (Tuple _ v) -> goF (i + 1) (clampSize (acc + go v))
        Nothing -> acc

  goConstraints cs = goC 0 0
    where
    n = Array.length cs
    goC i acc =
      if i >= n || acc >= 1000000000 then acc
      else case Array.index cs i of
        Just (Tuple _ as) -> goC (i + 1) (clampSize (acc + goArgs as))
        Nothing -> acc

cfArgsSizeMemo :: Maybe PtrMemo -> Array CoreFnType -> Int
cfArgsSizeMemo mSizeMemo args = go 0 0
  where
  sizeOf = cfTypeSizeMemo mSizeMemo
  n = Array.length args
  go i acc =
    if i >= n || acc >= 1000000000 then acc
    else case Array.index args i of
      Just a -> go (i + 1) (clampSize (acc + sizeOf a))
      Nothing -> acc

-- | Convert a `Ty` directly into an unwrapped `CoreFnType`, resolving `subst`
-- | on the fly (zero intermediate `applySubst` tree allocation), expanding
-- | pre-unwrapped newtypes from `ntByLast` in a single pass, and memoizing
-- | compound `Ty` pointers in `memo` (turning O(N^2) shared RowList chains into O(N)
-- | and preserving pointer sharing for `ToJson.ttLookupPtr`).
tyToCoreFnMemo :: Maybe PtrMemo -> Map String (Array NewtypeCFInfo) -> Subst -> Map Int String -> Ty -> CoreFnType
tyToCoreFnMemo = tyToCoreFnMemoWithSize Nothing

tyToCoreFnMemoWithSize :: Maybe PtrMemo -> Maybe PtrMemo -> Map String (Array NewtypeCFInfo) -> Subst -> Map Int String -> Ty -> CoreFnType
tyToCoreFnMemoWithSize mSizeMemo mMemo ntByLast subst metaNames = go
  where
  hasSub :: Boolean
  hasSub = Map.size subst > 0

  hasNt :: Boolean
  hasNt = Map.size ntByLast > 0

  lookupNt :: Array String -> Maybe NewtypeCFInfo
  lookupNt fqn =
    if not hasNt then Nothing
    else case Array.last fqn of
      Nothing -> Nothing
      Just lastName ->
        if lastName == "EffectFnAff" && fqn == [ "Effect", "Aff", "Compat", "EffectFnAff" ] then
          Nothing
        else case Map.lookup lastName ntByLast of
          Nothing -> Nothing
          Just arr -> case arr of
            [ single ] -> if single.fqn == fqn then Just single else Nothing
            _ -> Array.find (\nt -> nt.fqn == fqn) arr

  mkCFFunc' :: Array CoreFnType -> CoreFnType -> CoreFnType
  mkCFFunc' args ret = case ret of
    CFFunc more ret2 -> CFFunc (args <> more) ret2
    _ -> CFFunc args ret

  isRecExp :: Array { fqn :: Array String, args :: Array CoreFnType } -> Array String -> Array CoreFnType -> Boolean
  isRecExp visited fqn rawArgs =
    if not (Array.any (\v -> v.fqn == fqn) visited) then false
    else
      let rawSz = cfArgsSizeMemo mSizeMemo rawArgs
      in Array.any (\v -> v.fqn == fqn && rawSz >= cfArgsSizeMemo mSizeMemo v.args) visited

  isPartialNtCF :: CoreFnType -> Boolean
  isPartialNtCF = case _ of
    CFAdt fqn args -> case lookupNt fqn of
      Just nt -> Array.length args < Array.length nt.typeVars
      Nothing -> false
    _ -> false

  -- Convert a type argument passed to a newtype: preserve under-applied newtype
  -- constructors (e.g. `Identity` in `ExceptT e Identity a`) unexpanded so they
  -- receive their missing arguments inside the enclosing newtype's body, while
  -- converting all other arguments through memoized `go` to preserve DAG sharing.
  goNtArg :: Ty -> CoreFnType
  goNtArg t = case t of
    TMeta n | hasSub -> case Map.lookup n subst of
      Just t' -> goNtArg t'
      Nothing -> go t
    TAdt fqn args ->
      case lookupNt fqn of
        Just nt | Array.length args < Array.length nt.typeVars ->
          CFAdt fqn (map goNtArg args)
        _ -> go t
    TApp c args ->
      case flattenTApp c args of
        Tuple (TAdt fqn allArgs) [] ->
          case lookupNt fqn of
            Just nt | Array.length allArgs < Array.length nt.typeVars ->
              CFAdt fqn (map goNtArg allArgs)
            _ -> go t
        _ -> go t
    _ -> go t

  flattenCFAppRaw :: CoreFnType -> Array CoreFnType -> Tuple CoreFnType (Array CoreFnType)
  flattenCFAppRaw c extra = case c of
    CFTypeApp inner more -> flattenCFAppRaw inner (more <> extra)
    CFAdt fqn prev -> Tuple (CFAdt fqn (prev <> extra)) []
    _ -> Tuple c extra

  applyExtraCF :: Array { fqn :: Array String, args :: Array CoreFnType } -> CoreFnType -> Array CoreFnType -> CoreFnType
  applyExtraCF visited base extra =
    if Array.null extra then base
    else case base of
      CFAdt fqn args ->
        let allArgs = args <> extra
        in
          if fqn == [ "Prim", "Array" ] then
            case allArgs of
              [ e ] -> CFArray (finalizeNtArg visited e)
              _ -> CFAdt fqn (map (finalizeNtArg visited) allArgs)
          else if fqn == [ "Prim", "Function" ] then
            case allArgs of
              [ a, b ] -> mkCFFunc' [ finalizeNtArg visited a ] (finalizeNtArg visited b)
              _ -> CFAdt fqn (map (finalizeNtArg visited) allArgs)
          else if fqn == [ "Prim", "Record" ] then
            case allArgs of
              [ r ] -> CFRecord (finalizeNtArg visited r)
              _ -> CFAdt fqn (map (finalizeNtArg visited) allArgs)
          else
            expandCF visited fqn allArgs
      CFTypeLam vars body ->
        let
          nVars = Array.length vars
          nExtra = Array.length extra
        in
          if nExtra < nVars then
            let
              boundVars = Array.take nExtra vars
              remVars = Array.drop nExtra vars
              sub0 = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip boundVars extra)
              avoided = cfAvoidCapture remVars extra body sub0
            in
              CFTypeLam avoided.vars (substCF visited avoided.sub body)
          else
            let
              sub = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip vars (Array.take nVars extra))
              remExtra = Array.drop nVars extra
              unwrapped = substCF visited sub body
            in
              applyExtraCF visited unwrapped remExtra
      CFTypeApp h args -> CFTypeApp h (args <> map (finalizeNtArg visited) extra)
      other -> CFTypeApp other (map (finalizeNtArg visited) extra)

  finalizeNtArg :: Array { fqn :: Array String, args :: Array CoreFnType } -> CoreFnType -> CoreFnType
  finalizeNtArg visited t = case t of
    CFAdt fqn args | isPartialNtCF t -> expandCF visited fqn args
    _ -> t

  expandCF :: Array { fqn :: Array String, args :: Array CoreFnType } -> Array String -> Array CoreFnType -> CoreFnType
  expandCF visited fqn args' =
    if not hasNt then CFAdt fqn (map (finalizeNtArg visited) args')
    else if not (Array.null visited) && isRecExp visited fqn args' then
      CFAdt fqn (map (finalizeNtArg visited) args')
    else case lookupNt fqn of
      Nothing -> CFAdt fqn (map (finalizeNtArg visited) args')
      Just nt ->
        let
          visited' = Array.cons { fqn, args: args' } visited
          nVars = Array.length nt.typeVars
          nArgs = Array.length args'
        in
          if nArgs == 0 then
            if nVars == 0 then nt.body
            else CFTypeLam nt.typeVars nt.body
          else if nArgs < nVars then
            let
              boundVars = Array.take nArgs nt.typeVars
              remVars = Array.drop nArgs nt.typeVars
              sub0 = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip boundVars args')
              avoided = cfAvoidCapture remVars args' nt.body sub0
            in
              CFTypeLam avoided.vars (substCF visited' avoided.sub nt.body)
          else case nt.typeVars of
            [] ->
              applyExtraCF visited' nt.body args'
            [ v0 ] ->
              case args' of
                [ a0 ] -> substCF1 visited' v0 a0 nt.body
                _ -> case Array.uncons args' of
                  Just { head: a0, tail: remArgs } ->
                    applyExtraCF visited' (substCF1 visited' v0 a0 nt.body) remArgs
                  Nothing -> nt.body
            _ ->
              let
                sub = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip nt.typeVars (Array.take nVars args'))
                remArgs = Array.drop nVars args'
                unwrapped = substCF visited' sub nt.body
              in
                applyExtraCF visited' unwrapped remArgs

  substCF1Head :: Array { fqn :: Array String, args :: Array CoreFnType } -> String -> CoreFnType -> CoreFnType -> CoreFnType
  substCF1Head visited v0 t0 = case _ of
    CFTypeVar v -> if v == v0 then t0 else CFTypeVar v
    other -> substCF1 visited v0 t0 other

  substCF1 :: Array { fqn :: Array String, args :: Array CoreFnType } -> String -> CoreFnType -> CoreFnType -> CoreFnType
  substCF1 visited v0 t0 = go1
    where
    go1 = case _ of
      CFTypeVar v -> if v == v0 then finalizeNtArg visited t0 else CFTypeVar v
      CFAdt fqn args -> expandCF visited fqn (map (substCF1Head visited v0 t0) args)
      CFArray t -> CFArray (go1 t)
      CFTypeApp c args ->
        case flattenCFAppRaw c args of
          Tuple (CFAdt fqn allArgs) [] -> expandCF visited fqn (map (substCF1Head visited v0 t0) allArgs)
          Tuple h allArgs -> applyExtraCF visited (substCF1Head visited v0 t0 h) (map (substCF1Head visited v0 t0) allArgs)
      CFFunc args ret -> mkCFFunc' (map go1 args) (go1 ret)
      CFRecord r -> CFRecord (go1 r)
      CFRow fs mTail ->
        let fs' = map (\(Tuple k v) -> Tuple k (go1 v)) fs
        in case map go1 mTail of
          Just (CFRow more deep) -> CFRow (fs' <> more) deep
          other -> CFRow fs' other
      CFForAll vs b ->
        if Array.elem v0 vs then CFForAll vs b
        else
          let avoided = cfAvoidCapture vs [ t0 ] b (Map.insert v0 t0 Map.empty)
          in
            if avoided.vars == vs then CFForAll vs (go1 b)
            else CFForAll avoided.vars (substCF visited avoided.sub b)
      CFTypeLam vs b ->
        if Array.elem v0 vs then CFTypeLam vs b
        else
          let avoided = cfAvoidCapture vs [ t0 ] b (Map.insert v0 t0 Map.empty)
          in
            if avoided.vars == vs then CFTypeLam vs (go1 b)
            else CFTypeLam avoided.vars (substCF visited avoided.sub b)
      CFConstrainedType cs b ->
        CFConstrainedType (map (\(Tuple q as) -> Tuple q (map go1 as)) cs) (go1 b)
      other -> other

  substCFHead :: Array { fqn :: Array String, args :: Array CoreFnType } -> Map String CoreFnType -> CoreFnType -> CoreFnType
  substCFHead visited sub = case _ of
    CFTypeVar v -> case Map.lookup v sub of
      Just t -> t
      Nothing -> CFTypeVar v
    other -> substCF visited sub other

  substCF :: Array { fqn :: Array String, args :: Array CoreFnType } -> Map String CoreFnType -> CoreFnType -> CoreFnType
  substCF visited sub = goSub
    where
    goSub = case _ of
      CFTypeVar v -> case Map.lookup v sub of
        Just t -> finalizeNtArg visited t
        Nothing -> CFTypeVar v
      CFAdt fqn args -> expandCF visited fqn (map (substCFHead visited sub) args)
      CFArray t -> CFArray (goSub t)
      CFTypeApp c args ->
        case flattenCFAppRaw c args of
          Tuple (CFAdt fqn allArgs) [] -> expandCF visited fqn (map (substCFHead visited sub) allArgs)
          Tuple h allArgs -> applyExtraCF visited (substCFHead visited sub h) (map (substCFHead visited sub) allArgs)
      CFFunc args ret -> mkCFFunc' (map goSub args) (goSub ret)
      CFRecord r -> CFRecord (goSub r)
      CFRow fs mTail ->
        let fs' = map (\(Tuple k v) -> Tuple k (goSub v)) fs
        in case map goSub mTail of
          Just (CFRow more deep) -> CFRow (fs' <> more) deep
          other -> CFRow fs' other
      CFForAll vs b ->
        let sub' = foldl (\acc v -> Map.delete v acc) sub vs
        in
          if Map.size sub' == 0 then CFForAll vs b
          else
            let avoided = cfAvoidCapture vs (Array.fromFoldable (Map.values sub')) b sub'
            in CFForAll avoided.vars (substCF visited avoided.sub b)
      CFTypeLam vs b ->
        let sub' = foldl (\acc v -> Map.delete v acc) sub vs
        in
          if Map.size sub' == 0 then CFTypeLam vs b
          else
            let avoided = cfAvoidCapture vs (Array.fromFoldable (Map.values sub')) b sub'
            in CFTypeLam avoided.vars (substCF visited avoided.sub b)
      CFConstrainedType cs b ->
        CFConstrainedType (map (\(Tuple q as) -> Tuple q (map goSub as)) cs) (goSub b)
      other -> other

  expandFromTy :: Array String -> Array Ty -> CoreFnType
  expandFromTy fqn rawTyArgs =
    if not hasNt then CFAdt fqn (map go rawTyArgs)
    else case lookupNt fqn of
      Nothing -> CFAdt fqn (map go rawTyArgs)
      Just _ -> expandCF [] fqn (map goNtArg rawTyArgs)

  go :: Ty -> CoreFnType
  go t = case t of
    TMeta n ->
      if hasSub then
        case Map.lookup n subst of
          Just t' -> go t'
          Nothing -> case Map.lookup n metaNames of
            Just name -> CFTypeVar name
            Nothing -> CFAny
      else
        case Map.lookup n metaNames of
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
    _ -> case mMemo of
      Nothing -> goCompound t
      Just memo -> ptrMemoApply memo goCompound t

  flattenTApp :: Ty -> Array Ty -> Tuple Ty (Array Ty)
  flattenTApp c extra = case c of
    TMeta n | hasSub -> case Map.lookup n subst of
      Just c' -> flattenTApp c' extra
      Nothing -> Tuple c extra
    TApp inner more -> flattenTApp inner (more <> extra)
    TAdt fqn prev -> Tuple (TAdt fqn (prev <> extra)) []
    _ -> Tuple c extra

  goCompound :: Ty -> CoreFnType
  goCompound = case _ of
    TArray e -> CFArray (go e)
    TAdt [ "Prim", "Symbol", s ] [] -> CFTypeLevelString s
    TAdt fqn args -> expandFromTy fqn args
    TApp c args ->
      case flattenTApp c args of
        Tuple (TAdt [ "Prim", "Array" ] [ e ]) [] -> CFArray (go e)
        Tuple (TAdt [ "Prim", "Function" ] [ a, b ]) [] -> mkCFFunc' [ go a ] (go b)
        Tuple (TAdt [ "Prim", "Record" ] [ r ]) [] -> CFRecord (go r)
        Tuple (TAdt fqn allArgs) [] -> expandFromTy fqn allArgs
        Tuple head' allArgs -> applyExtraCF [] (goNtArg head') (map goNtArg allArgs)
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
      let
        fs' = map (\(Tuple k v) -> Tuple k (go v)) fields
      in
        case mTail of
          Nothing -> CFRow fs' Nothing
          Just tl ->
            let
              tailWasSubst = case tl of
                TMeta n -> hasSub && Map.member n subst
                _ -> false
              tl' = go tl
            in
              case tl' of
                CFRow more deep ->
                  let combined = fs' <> more
                  in
                    if tailWasSubst && Array.null combined then
                      case deep of
                        Just dt -> dt
                        Nothing -> CFRow [] Nothing
                    else
                      CFRow combined deep
                other ->
                  if tailWasSubst && Array.null fs' then other
                  else CFRow fs' (Just other)
    TForall vs vis body ->
      if hasSub then
        tyToCoreFnMemoWithSize mSizeMemo Nothing ntByLast emptySubst metaNames (applySubstNonEmpty subst (TForall vs vis body))
      else
        CFForAll vs (go body)
    TConstrained cs body ->
      CFConstrainedType (map (\c -> Tuple c.classFqn (map go c.args)) cs) (go body)
    other -> go other

tyToCoreFnWith :: Map String (Array NewtypeCFInfo) -> Subst -> Map Int String -> Ty -> CoreFnType
tyToCoreFnWith = tyToCoreFnMemo Nothing

-- | Convert a zonked `Ty` into `CoreFnType`, flattening curried `TFunc` into `CFFunc`.
tyToCoreFn :: Subst -> Map Int String -> Ty -> CoreFnType
tyToCoreFn = tyToCoreFnWith Map.empty

constraintToCoreFnMemoWithSize :: Maybe PtrMemo -> Maybe PtrMemo -> Map String (Array NewtypeCFInfo) -> Subst -> Map Int String -> TyConstraint -> Tuple (Array String) (Array CoreFnType)
constraintToCoreFnMemoWithSize mSizeMemo mMemo ntByLast subst metaNames c =
  Tuple c.classFqn (map (tyToCoreFnMemoWithSize mSizeMemo mMemo ntByLast subst metaNames) c.args)

constraintToCoreFnMemo :: Maybe PtrMemo -> Map String (Array NewtypeCFInfo) -> Subst -> Map Int String -> TyConstraint -> Tuple (Array String) (Array CoreFnType)
constraintToCoreFnMemo = constraintToCoreFnMemoWithSize Nothing

constraintToCoreFnWith :: Map String (Array NewtypeCFInfo) -> Subst -> Map Int String -> TyConstraint -> Tuple (Array String) (Array CoreFnType)
constraintToCoreFnWith = constraintToCoreFnMemo Nothing

constraintToCoreFn :: Subst -> Map Int String -> TyConstraint -> Tuple (Array String) (Array CoreFnType)
constraintToCoreFn = constraintToCoreFnWith Map.empty

schemeToCoreFnMemoWithSize :: Maybe PtrMemo -> Maybe PtrMemo -> Map String (Array NewtypeCFInfo) -> Subst -> Map Int String -> Scheme -> CoreFnType
schemeToCoreFnMemoWithSize mSizeMemo mMemo ntByLast subst metaNames scheme =
  let
    tyConv = tyToCoreFnMemoWithSize mSizeMemo mMemo ntByLast subst metaNames
    body0 = tyConv scheme.ty
    body1 =
      if Array.null scheme.constraints then body0
      else CFConstrainedType (map (\c -> Tuple c.classFqn (map tyConv c.args)) scheme.constraints) body0
  in
    if Array.null scheme.vars then body1
    else CFForAll scheme.vars body1

schemeToCoreFnMemo :: Maybe PtrMemo -> Map String (Array NewtypeCFInfo) -> Subst -> Map Int String -> Scheme -> CoreFnType
schemeToCoreFnMemo = schemeToCoreFnMemoWithSize Nothing

schemeToCoreFnWith :: Map String (Array NewtypeCFInfo) -> Subst -> Map Int String -> Scheme -> CoreFnType
schemeToCoreFnWith = schemeToCoreFnMemo Nothing

schemeToCoreFn :: Subst -> Map Int String -> Scheme -> CoreFnType
schemeToCoreFn = schemeToCoreFnWith Map.empty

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
            TForall _ _ _ -> "(" <> go a <> ")"
            TConstrained _ _ -> "(" <> go a <> ")"
            _ -> go a
      in lhs <> " -> " <> go b
    TRecord r -> case r of
      TRow _ _ -> "{" <> showRow r <> "}"
      _ -> "Record " <> goAtom r
    r@(TRow _ _) -> "(" <> showRow r <> ")"
    TForall vs vis body ->
      let
        fmtVar i v = if Array.elem i vis then "@" <> v else v
      in
        "forall " <> intercalate " " (Array.mapWithIndex fmtVar vs) <> ". " <> go body
    TConstrained cs body -> intercalate " => " (map (showConstraint subst) cs) <> " => " <> go body
  goAtom t = case t of
    TFunc _ _ -> "(" <> go t <> ")"
    TForall _ _ _ -> "(" <> go t <> ")"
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
      TForall _ _ _ -> "(" <> showTy subst t <> ")"
      TConstrained _ _ -> "(" <> showTy subst t <> ")"
      TAdt _ args | not (Array.null args) -> "(" <> showTy subst t <> ")"
      TApp _ _ -> "(" <> showTy subst t <> ")"
      TArray _ -> "(" <> showTy subst t <> ")"
      _ -> showTy subst t
  in
    clsName
      <> (if Array.null c.args then "" else " " <> intercalate " " (map showArg c.args))
