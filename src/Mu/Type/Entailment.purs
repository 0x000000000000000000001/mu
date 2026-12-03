module Mu.Type.Entailment
  ( GivenDict
  , solveConstraint
  , expandGivens
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Mu.CoreFn.Types (CoreFnType(..), Expr(..), Meta(..), Qualified(..), SourceSpan, emptyAnn, typedAnn)
import Mu.Module.Interface (ClassInfo, InstanceInfo)
import Mu.Type.Types (TyConstraint, Subst, Ty(..), applySubst, emptySubst, schemeToCoreFn, showConstraint, substRigid, substRigidConstraint, tyToCoreFn)

type GivenDict =
  { constraint :: TyConstraint
  , expr :: Expr
  }

-- | Normalize a `Ty` using `subst` and `metaNames` so generalized metas become
-- | `TRigid` for uniform entailment matching against given dictionaries and instances.
normalizeTy :: Subst -> Map Int String -> Ty -> Ty
normalizeTy subst metaNames = go
  where
  go t = case applySubst subst t of
    TMeta n -> case Map.lookup n metaNames of
      Just name -> TRigid name
      Nothing -> TMeta n
    TRigid v -> TRigid v
    TInt -> TInt
    TNumber -> TNumber
    TString -> TString
    TBoolean -> TBoolean
    TChar -> TChar
    TUnit -> TUnit
    TAny -> TAny
    TArray e -> TArray (go e)
    TAdt fqn args -> TAdt fqn (map go args)
    TApp c args ->
      case go c of
        TAdt fqn prefix ->
          if fqn == [ "Prim", "Array" ] && Array.length args == 1 then
            case Array.head args of
              Just e -> TArray (go e)
              Nothing -> TApp (TAdt fqn prefix) (map go args)
          else
            TAdt fqn (prefix <> map go args)
        c' -> TApp c' (map go args)
    TFunc a b -> TFunc (go a) (go b)
    TRecord r -> TRecord (go r)
    TRow fs tl -> TRow (map (\(Tuple k v) -> Tuple k (go v)) fs) (map go tl)

normalizeConstraint :: Subst -> Map Int String -> TyConstraint -> TyConstraint
normalizeConstraint subst metaNames c =
  c { args = map (normalizeTy subst metaNames) c.args }

-- | Expand a list of given dictionaries by transitively projecting all superclasses:
-- | `App (Accessor "<SuperName><idx>" dictExpr) (Var Prim.undefined)`.
expandGivens
  :: SourceSpan
  -> Map (Array String) ClassInfo
  -> Array GivenDict
  -> Array GivenDict
expandGivens span classMap initial =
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
  expandOne g = case Map.lookup g.constraint.classFqn classMap of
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
              superCfTy = CFAdt instSuper.classFqn (map (tyToCoreFn emptySubst Map.empty) instSuper.args)
              projExpr =
                App
                  (typedAnn span superCfTy (Just IsSyntheticApp))
                  (Accessor (emptyAnn span) fieldName g.expr)
                  (Var (emptyAnn span) (Qualified (Just [ "Prim" ]) "undefined"))
            in
              { constraint: instSuper, expr: projExpr }
          )
          cls.superclasses

-- | Resolve a wanted type-class constraint into a CoreFn dictionary expression.
solveConstraint
  :: SourceSpan
  -> Subst
  -> Map Int String
  -> Map (Array String) ClassInfo
  -> Array GivenDict
  -> Array InstanceInfo
  -> TyConstraint
  -> Either String Expr
solveConstraint span subst metaNames classMap givens instances wantedRaw =
  let
    wanted = normalizeConstraint subst metaNames wantedRaw
    expandedGivens = expandGivens span classMap (map (\g -> g { constraint = normalizeConstraint subst metaNames g.constraint }) givens)
  in
    solveRec 16 span classMap expandedGivens instances wanted

solveRec
  :: Int
  -> SourceSpan
  -> Map (Array String) ClassInfo
  -> Array GivenDict
  -> Array InstanceInfo
  -> TyConstraint
  -> Either String Expr
solveRec depth span classMap givens instances wanted =
  if depth <= 0 then
    Left (spanPrefix span <> "instance resolution depth exceeded for " <> showConstraint emptySubst wanted)
  else
    -- 1. Check given dictionaries (including transitive superclasses)
    case Array.find (\g -> g.constraint == wanted) givens of
      Just g -> Right g.expr
      Nothing ->
        -- 2. Search global/imported instance declarations
        tryInstances instances
  where
  tryInstances insts = case Array.uncons insts of
    Nothing ->
      Left (spanPrefix span <> "no type class instance found for " <> showConstraint emptySubst wanted)
    Just { head: inst, tail: rest } ->
      if inst.classFqn == wanted.classFqn && Array.length inst.args == Array.length wanted.args then
        case matchConstraintArgs (Set.fromFoldable inst.typeVars) inst.args wanted.args of
          Nothing -> tryInstances rest
          Just varMap ->
            let
              subConstraints = map (substRigidConstraint varMap) inst.constraints
            in
              case traverseEither (solveRec (depth - 1) span classMap givens instances) subConstraints of
                Left _ -> tryInstances rest
                Right subDictExprs ->
                  Right (buildInstanceExpr span inst varMap subDictExprs)
      else
        tryInstances rest

-- | Build `App (... (TypeApp... (Var instName) tArgs...) subDict0 ...) subDictK`.
buildInstanceExpr :: SourceSpan -> InstanceInfo -> Map String Ty -> Array Expr -> Expr
buildInstanceExpr span inst varMap subDictExprs =
  let
    instHeadTy = TAdt inst.classFqn inst.args
    instScheme =
      { vars: inst.typeVars
      , constraints: inst.constraints
      , ty: instHeadTy
      }
    baseTy = schemeToCoreFn emptySubst Map.empty instScheme
    baseVar = Var (typedAnn span baseTy Nothing) (Qualified (Just inst.modName) inst.name)

    -- Apply TypeApps for each universally quantified variable of the instance
    afterTypeApps =
      foldl
        (\st v ->
          let
            argTy = case Map.lookup v varMap of
              Just t -> t
              Nothing -> TAny
            cfArg = tyToCoreFn emptySubst Map.empty argTy
            subMap' = Map.insert v argTy st.subMap
            remVars = Array.drop (st.idx + 1) inst.typeVars
            stepScheme =
              { vars: remVars
              , constraints: map (substRigidConstraint subMap') inst.constraints
              , ty: substRigid subMap' instHeadTy
              }
            stepCfTy = schemeToCoreFn emptySubst Map.empty stepScheme
            wrapped = TypeApp (typedAnn span stepCfTy Nothing) st.expr cfArg
          in
            { idx: st.idx + 1, subMap: subMap', expr: wrapped }
        )
        { idx: 0, subMap: Map.empty, expr: baseVar }
        inst.typeVars

    -- Apply sub-dictionary arguments
    instantiatedHeadCfTy =
      tyToCoreFn emptySubst Map.empty (substRigid varMap instHeadTy)
    instantiatedConstraints =
      map (substRigidConstraint varMap) inst.constraints

    afterDictApps =
      foldl
        (\st subDict ->
          let
            remCs = Array.drop (st.idx + 1) instantiatedConstraints
            stepCfTy =
              if Array.null remCs then instantiatedHeadCfTy
              else
                CFConstrainedType
                  (map (\c -> Tuple c.classFqn (map (tyToCoreFn emptySubst Map.empty) c.args)) remCs)
                  instantiatedHeadCfTy
            applied = App (typedAnn span stepCfTy (Just IsSyntheticApp)) st.expr subDict
          in
            { idx: st.idx + 1, expr: applied }
        )
        { idx: 0, expr: afterTypeApps.expr }
        subDictExprs
  in
    afterDictApps.expr

-- | One-way matching of instance head arguments against wanted concrete/rigid arguments.
-- | Only binds variables present in `instVars`.
matchConstraintArgs :: Set String -> Array Ty -> Array Ty -> Maybe (Map String Ty)
matchConstraintArgs instVars pats actuals =
  foldl
    (\acc (Tuple p a) -> case acc of
      Nothing -> Nothing
      Just m -> matchTy instVars p a m
    )
    (Just Map.empty)
    (Array.zip pats actuals)

matchTy :: Set String -> Ty -> Ty -> Map String Ty -> Maybe (Map String Ty)
matchTy instVars pat actual m = case Tuple pat actual of
  Tuple (TRigid v) rhs | Set.member v instVars ->
    case Map.lookup v m of
      Nothing -> Just (Map.insert v rhs m)
      Just prev -> if prev == rhs then Just m else Nothing
  Tuple (TRigid a) (TRigid b) ->
    if a == b then Just m else Nothing
  Tuple TInt TInt -> Just m
  Tuple TNumber TNumber -> Just m
  Tuple TString TString -> Just m
  Tuple TBoolean TBoolean -> Just m
  Tuple TChar TChar -> Just m
  Tuple TUnit TUnit -> Just m
  Tuple TAny _ -> Just m
  Tuple (TArray p) (TArray a) -> matchTy instVars p a m
  Tuple (TFunc p1 p2) (TFunc a1 a2) ->
    case matchTy instVars p1 a1 m of
      Nothing -> Nothing
      Just m1 -> matchTy instVars p2 a2 m1
  Tuple (TAdt f1 ps) (TAdt f2 as) | f1 == f2 && Array.length ps == Array.length as ->
    foldl
      (\acc (Tuple p a) -> case acc of
        Nothing -> Nothing
        Just m' -> matchTy instVars p a m'
      )
      (Just m)
      (Array.zip ps as)
  Tuple (TApp pc ps) (TApp ac as) | Array.length ps == Array.length as ->
    case matchTy instVars pc ac m of
      Nothing -> Nothing
      Just m1 ->
        foldl
          (\acc (Tuple p a) -> case acc of
            Nothing -> Nothing
            Just m' -> matchTy instVars p a m'
          )
          (Just m1)
          (Array.zip ps as)
  Tuple (TApp (TRigid v) [ p ]) (TArray a) | Set.member v instVars ->
    case matchTy instVars (TRigid v) (TAdt [ "Prim", "Array" ] []) m of
      Nothing -> Nothing
      Just m1 -> matchTy instVars p a m1
  Tuple (TApp (TRigid v) ps) (TAdt fqn as) | Set.member v instVars && Array.length as >= Array.length ps ->
    let
      prefixLen = Array.length as - Array.length ps
      prefix = Array.take prefixLen as
      suffix = Array.drop prefixLen as
    in
      case matchTy instVars (TRigid v) (TAdt fqn prefix) m of
        Nothing -> Nothing
        Just m1 ->
          foldl
            (\acc (Tuple p a) -> case acc of
              Nothing -> Nothing
              Just m' -> matchTy instVars p a m'
            )
            (Just m1)
            (Array.zip ps suffix)
  Tuple (TRecord pr) (TRecord ar) -> matchTy instVars pr ar m
  _ -> Nothing

spanPrefix :: SourceSpan -> String
spanPrefix sp =
  sp.name <> ":" <> show sp.start.line <> ":" <> show sp.start.column <> ": type error: "

traverseEither :: forall e a b. (a -> Either e b) -> Array a -> Either e (Array b)
traverseEither f xs =
  foldl
    (\acc x -> case acc of
      Left err -> Left err
      Right ys -> case f x of
        Left err -> Left err
        Right y -> Right (Array.snoc ys y)
    )
    (Right [])
    xs
