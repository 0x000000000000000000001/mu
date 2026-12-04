module Mu.CoreFn.Usage
  ( annotateUsageDecls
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
import Mu.CoreFn.Types (Ann, Bind(..), Binder(..), BindingUsage, CaseAlternative(..), Expr(..), Literal(..), Qualified(..), UsageInfo, VariableUse)
import Mu.Pure (ChunkBuf, emptyBuf, finishBuf, pushBuf)

-- | Faithful port of `Language.PureScript.CoreFn.Usage.Analysis`:
-- | 1. Assign unique lexical `bindingId`s to local `Abs`, `Let`, `VarBinder`, and `NamedBinder`
-- |    bindings, and tag local `Var` occurrences with their resolved `bindingId`.
-- | 2. Compute per-binding `maxUses` and `hasEscapingUseContext` bottom-up.
-- | 3. Compute backward may-liveness to prove `lastLocalUse` for non-captured/bounded bindings.
annotateUsageDecls :: Array Bind -> Array Bind
annotateUsageDecls decls =
  let
    numbered = numberTopBinds 0 decls
    counted = map countTopBind numbered.binds
    blocked = collectBlockedDecls counted
  in
    map (lastTopBind blocked) counted

type Scope = Map String Int

type UseEntry =
  { count :: Maybe Int
  , escaping :: Boolean
  }

type Uses = Map Int UseEntry

type Live = Set Int

emptyUsageInfo :: UsageInfo
emptyUsageInfo =
  { bindingUsage: Nothing
  , variableUse: Nothing
  }

clearAnnUsage :: Ann -> Ann
clearAnnUsage ann = ann { usage = Nothing }

updateUsage :: (UsageInfo -> UsageInfo) -> Ann -> Ann
updateUsage f ann =
  let
    cur = case ann.usage of
      Nothing -> emptyUsageInfo
      Just u -> u
  in
    ann { usage = Just (f cur) }

getBindingId :: Ann -> Maybe Int
getBindingId ann = case ann.usage of
  Just u -> case u.bindingUsage of
    Just bu -> Just bu.bindingId
    Nothing -> Nothing
  Nothing -> Nothing

getOccurrenceId :: Ann -> Maybe Int
getOccurrenceId ann = case ann.usage of
  Just u -> case u.variableUse of
    Just vu -> Just vu.bindingId
    Nothing -> Nothing
  Nothing -> Nothing

freshBinding :: Int -> Ann -> { next :: Int, ann :: Ann, bid :: Int }
freshBinding next ann =
  let
    bu :: BindingUsage
    bu = { bindingId: next, maxUses: Nothing, hasEscapingUseContext: Nothing }
    ann' = updateUsage (\u -> u { bindingUsage = Just bu }) (clearAnnUsage ann)
  in
    { next: next + 1, ann: ann', bid: next }

--------------------------------------------------------------------------------
-- Pass 1: Lexical numbering
--------------------------------------------------------------------------------

numberTopBinds :: Int -> Array Bind -> { next :: Int, binds :: Array Bind }
numberTopBinds next0 binds =
  let
    r =
      foldl
        (\acc b ->
          let rb = numberTopBind acc.next b
          in { next: rb.next, binds: pushBuf acc.binds rb.bind }
        )
        { next: next0, binds: emptyBuf }
        binds
  in
    { next: r.next, binds: finishBuf r.binds }

numberTopBind :: Int -> Bind -> { next :: Int, bind :: Bind }
numberTopBind next = case _ of
  NonRec ann ident expr ->
    let r = numberExpr next Map.empty expr
    in { next: r.next, bind: NonRec (clearAnnUsage ann) ident r.expr }
  Rec bs ->
    let
      r =
        foldl
          (\acc b ->
            let re = numberExpr acc.next Map.empty b.expr
            in { next: re.next, bs: pushBuf acc.bs (b { ann = clearAnnUsage b.ann, expr = re.expr }) }
          )
          { next, bs: emptyBuf }
          bs
    in
      { next: r.next, bind: Rec (finishBuf r.bs) }

numberExpr :: Int -> Scope -> Expr -> { next :: Int, expr :: Expr }
numberExpr next scope = case _ of
  Literal ann lit ->
    let r = numberLit next scope lit
    in { next: r.next, expr: Literal (clearAnnUsage ann) r.lit }
  Constructor ann tn cn fields ->
    { next, expr: Constructor (clearAnnUsage ann) tn cn fields }
  Accessor ann field e ->
    let r = numberExpr next scope e
    in { next: r.next, expr: Accessor (clearAnnUsage ann) field r.expr }
  ObjectUpdate ann e copy updates ->
    let
      re = numberExpr next scope e
      ru =
        foldl
          (\acc (Tuple k v) ->
            let rv = numberExpr acc.next scope v
            in { next: rv.next, out: pushBuf acc.out (Tuple k rv.expr) }
          )
          { next: re.next, out: emptyBuf }
          updates
    in
      { next: ru.next, expr: ObjectUpdate (clearAnnUsage ann) re.expr copy (finishBuf ru.out) }
  Abs ann arg body ->
    let
      fb = freshBinding next ann
      scope' = Map.insert arg fb.bid scope
      rb = numberExpr fb.next scope' body
    in
      { next: rb.next, expr: Abs fb.ann arg rb.expr }
  App ann f x ->
    let
      rf = numberExpr next scope f
      rx = numberExpr rf.next scope x
    in
      { next: rx.next, expr: App (clearAnnUsage ann) rf.expr rx.expr }
  Var ann q@(Qualified mMod ident) ->
    let ann0 = clearAnnUsage ann
    in
      case mMod of
        Just _ -> { next, expr: Var ann0 q }
        Nothing ->
          case Map.lookup ident scope of
            Nothing -> { next, expr: Var ann0 q }
            Just bid ->
              let
                vu :: VariableUse
                vu = { bindingId: bid, lastLocalUse: false }
                ann' = updateUsage (\u -> u { variableUse = Just vu }) ann0
              in
                { next, expr: Var ann' q }
  Case ann scrs alts ->
    let
      rs =
        foldl
          (\acc e ->
            let re = numberExpr acc.next scope e
            in { next: re.next, out: pushBuf acc.out re.expr }
          )
          { next, out: emptyBuf }
          scrs
      ra =
        foldl
          (\acc a ->
            let r = numberAlt acc.next scope a
            in { next: r.next, out: pushBuf acc.out r.alt }
          )
          { next: rs.next, out: emptyBuf }
          alts
    in
      { next: ra.next, expr: Case (clearAnnUsage ann) (finishBuf rs.out) (finishBuf ra.out) }
  Let ann binds body ->
    let
      rb = numberLocalBinds next scope binds
      rbody = numberExpr rb.next rb.scope body
    in
      { next: rbody.next, expr: Let (clearAnnUsage ann) rb.binds rbody.expr }
  TypeApp ann e ty ->
    let r = numberExpr next scope e
    in { next: r.next, expr: TypeApp (clearAnnUsage ann) r.expr ty }

numberLit :: Int -> Scope -> Literal Expr -> { next :: Int, lit :: Literal Expr }
numberLit next scope = case _ of
  ArrayLiteral xs ->
    let
      r =
        foldl
          (\acc e ->
            let re = numberExpr acc.next scope e
            in { next: re.next, out: pushBuf acc.out re.expr }
          )
          { next, out: emptyBuf }
          xs
    in
      { next: r.next, lit: ArrayLiteral (finishBuf r.out) }
  ObjectLiteral fs ->
    let
      r =
        foldl
          (\acc (Tuple k v) ->
            let rv = numberExpr acc.next scope v
            in { next: rv.next, out: pushBuf acc.out (Tuple k rv.expr) }
          )
          { next, out: emptyBuf }
          fs
    in
      { next: r.next, lit: ObjectLiteral (finishBuf r.out) }
  other -> { next, lit: other }

numberLocalBinds :: Int -> Scope -> Array Bind -> { next :: Int, scope :: Scope, binds :: Array Bind }
numberLocalBinds next0 scope0 binds =
  let
    res =
      foldl
        (\acc b -> case b of
          NonRec ann ident expr ->
            let
              re = numberExpr acc.next acc.scope expr
              fb = freshBinding re.next ann
              scope' = Map.insert ident fb.bid acc.scope
            in
              { next: fb.next
              , scope: scope'
              , binds: pushBuf acc.binds (NonRec fb.ann ident re.expr)
              }
          Rec bs ->
            let
              headed =
                foldl
                  (\h x ->
                    let fb = freshBinding h.next x.ann
                    in
                      { next: fb.next
                      , scope: Map.insert x.ident fb.bid h.scope
                      , items: pushBuf h.items (x { ann = fb.ann })
                      }
                  )
                  { next: acc.next, scope: acc.scope, items: emptyBuf }
                  bs
              bodied =
                foldl
                  (\h x ->
                    let re = numberExpr h.next headed.scope x.expr
                    in { next: re.next, items: pushBuf h.items (x { expr = re.expr }) }
                  )
                  { next: headed.next, items: emptyBuf }
                  (finishBuf headed.items)
            in
              { next: bodied.next
              , scope: headed.scope
              , binds: pushBuf acc.binds (Rec (finishBuf bodied.items))
              }
        )
        { next: next0, scope: scope0, binds: emptyBuf }
        binds
  in
    { next: res.next, scope: res.scope, binds: finishBuf res.binds }

numberAlt :: Int -> Scope -> CaseAlternative -> { next :: Int, alt :: CaseAlternative }
numberAlt next scope (CaseAlternative binders result) =
  let
    rb = numberBinders next scope binders
  in
    case result of
      Right e ->
        let re = numberExpr rb.next rb.scope e
        in { next: re.next, alt: CaseAlternative rb.binders (Right re.expr) }
      Left guards ->
        let
          rg =
            foldl
              (\acc (Tuple g e) ->
                let
                  rg1 = numberExpr acc.next rb.scope g
                  re1 = numberExpr rg1.next rb.scope e
                in
                  { next: re1.next, out: pushBuf acc.out (Tuple rg1.expr re1.expr) }
              )
              { next: rb.next, out: emptyBuf }
              guards
        in
          { next: rg.next, alt: CaseAlternative rb.binders (Left (finishBuf rg.out)) }

numberBinders :: Int -> Scope -> Array Binder -> { next :: Int, scope :: Scope, binders :: Array Binder }
numberBinders next0 scope0 bs =
  let
    res =
      foldl
        (\acc b ->
          let r = numberBinder acc.next acc.scope b
          in { next: r.next, scope: r.scope, binders: pushBuf acc.binders r.binder }
        )
        { next: next0, scope: scope0, binders: emptyBuf }
        bs
  in
    { next: res.next, scope: res.scope, binders: finishBuf res.binders }

numberBinder :: Int -> Scope -> Binder -> { next :: Int, scope :: Scope, binder :: Binder }
numberBinder next scope = case _ of
  NullBinder ann ->
    { next, scope, binder: NullBinder (clearAnnUsage ann) }
  VarBinder ann ident ->
    let
      fb = freshBinding next ann
      scope' = Map.insert ident fb.bid scope
    in
      { next: fb.next, scope: scope', binder: VarBinder fb.ann ident }
  NamedBinder ann ident inner ->
    let
      fb = freshBinding next ann
      scope1 = Map.insert ident fb.bid scope
      ri = numberBinder fb.next scope1 inner
    in
      { next: ri.next, scope: ri.scope, binder: NamedBinder fb.ann ident ri.binder }
  ConstructorBinder ann tn cn bs ->
    let rb = numberBinders next scope bs
    in { next: rb.next, scope: rb.scope, binder: ConstructorBinder (clearAnnUsage ann) tn cn rb.binders }
  LiteralBinder ann lit ->
    let ann0 = clearAnnUsage ann
    in
      case lit of
        ArrayLiteral bs ->
          let rb = numberBinders next scope bs
          in { next: rb.next, scope: rb.scope, binder: LiteralBinder ann0 (ArrayLiteral rb.binders) }
        ObjectLiteral fs ->
          let
            r =
              foldl
                (\acc (Tuple k b) ->
                  let rb = numberBinder acc.next acc.scope b
                  in { next: rb.next, scope: rb.scope, out: pushBuf acc.out (Tuple k rb.binder) }
                )
                { next, scope, out: emptyBuf }
                fs
          in
            { next: r.next, scope: r.scope, binder: LiteralBinder ann0 (ObjectLiteral (finishBuf r.out)) }
        other ->
          { next, scope, binder: LiteralBinder ann0 other }

--------------------------------------------------------------------------------
-- Pass 2: Usage bounds & escaping context
--------------------------------------------------------------------------------

addCounts :: Maybe Int -> Maybe Int -> Maybe Int
addCounts ma mb = case ma, mb of
  Just a, Just b ->
    let s = a + b
    in if s >= 0 && s <= 1000000000 then Just s else Nothing
  _, _ -> Nothing

maxCounts :: Maybe Int -> Maybe Int -> Maybe Int
maxCounts ma mb = case ma, mb of
  Just a, Just b -> Just (if a >= b then a else b)
  _, _ -> Nothing

mergeUsesWith :: (Maybe Int -> Maybe Int -> Maybe Int) -> Uses -> Uses -> Uses
mergeUsesWith combine a b =
  if Map.size a == 0 then b
  else if Map.size b == 0 then a
  else if Map.size a <= Map.size b then
    foldl
      (\m (Tuple k va) ->
        case Map.lookup k m of
          Nothing -> Map.insert k va m
          Just vb -> Map.insert k { count: combine va.count vb.count, escaping: va.escaping || vb.escaping } m
      )
      b
      (Map.toUnfoldable a :: Array (Tuple Int UseEntry))
  else
    foldl
      (\m (Tuple k vb) ->
        case Map.lookup k m of
          Nothing -> Map.insert k vb m
          Just va -> Map.insert k { count: combine va.count vb.count, escaping: va.escaping || vb.escaping } m
      )
      a
      (Map.toUnfoldable b :: Array (Tuple Int UseEntry))

mapUses :: (UseEntry -> UseEntry) -> Uses -> Uses
mapUses f m =
  foldl (\acc (Tuple k v) -> Map.insert k (f v) acc) Map.empty (Map.toUnfoldable m :: Array (Tuple Int UseEntry))

mergeUsesAdd :: Uses -> Uses -> Uses
mergeUsesAdd = mergeUsesWith addCounts

mergeUsesMax :: Uses -> Uses -> Uses
mergeUsesMax = mergeUsesWith maxCounts

setBound :: Uses -> Ann -> Ann
setBound uses ann = case ann.usage of
  Just u -> case u.bindingUsage of
    Just bu ->
      let
        entry = case Map.lookup bu.bindingId uses of
          Nothing -> { count: Just 0, escaping: false }
          Just e -> e
        bu' = bu { maxUses = entry.count, hasEscapingUseContext = Just entry.escaping }
      in
        ann { usage = Just (u { bindingUsage = Just bu' }) }
    Nothing -> ann
  Nothing -> ann

withoutKey :: Maybe Int -> Uses -> Uses
withoutKey mKey uses = case mKey of
  Nothing -> uses
  Just k -> Map.delete k uses

withoutKeys :: Array Int -> Uses -> Uses
withoutKeys ks uses = foldl (\m k -> Map.delete k m) uses ks

countTopBind :: Bind -> Bind
countTopBind = case _ of
  NonRec ann ident expr ->
    let r = countExpr true expr
    in NonRec ann ident r.expr
  Rec bs ->
    Rec (map (\b -> b { expr = (countExpr true b.expr).expr }) bs)

countExpr :: Boolean -> Expr -> { expr :: Expr, uses :: Uses }
countExpr escaping = case _ of
  Literal ann lit ->
    case lit of
      ArrayLiteral xs ->
        let
          r =
            foldl
              (\acc e ->
                let re = countExpr escaping e
                in { out: pushBuf acc.out re.expr, uses: mergeUsesAdd acc.uses re.uses }
              )
              { out: emptyBuf, uses: Map.empty }
              xs
        in
          { expr: Literal ann (ArrayLiteral (finishBuf r.out)), uses: r.uses }
      ObjectLiteral fs ->
        let
          r =
            foldl
              (\acc (Tuple k v) ->
                let rv = countExpr escaping v
                in { out: pushBuf acc.out (Tuple k rv.expr), uses: mergeUsesAdd acc.uses rv.uses }
              )
              { out: emptyBuf, uses: Map.empty }
              fs
        in
          { expr: Literal ann (ObjectLiteral (finishBuf r.out)), uses: r.uses }
      other ->
        { expr: Literal ann other, uses: Map.empty }
  e@(Constructor _ _ _ _) ->
    { expr: e, uses: Map.empty }
  Accessor ann field e ->
    let r = countExpr escaping e
    in { expr: Accessor ann field r.expr, uses: r.uses }
  ObjectUpdate ann e copy updates ->
    let
      re = countExpr escaping e
      ru =
        foldl
          (\acc (Tuple k v) ->
            let rv = countExpr escaping v
            in { out: pushBuf acc.out (Tuple k rv.expr), uses: mergeUsesAdd acc.uses rv.uses }
          )
          { out: emptyBuf, uses: re.uses }
          updates
    in
      { expr: ObjectUpdate ann re.expr copy (finishBuf ru.out), uses: ru.uses }
  Abs ann arg body ->
    let
      rb = countExpr true body
      freeUses = withoutKey (getBindingId ann) rb.uses
      captured = mapUses (\v -> { count: Nothing, escaping: escaping || v.escaping }) freeUses
    in
      { expr: Abs (setBound rb.uses ann) arg rb.expr, uses: captured }
  App ann f x ->
    let
      rf = countExpr true f
      rx = countExpr true x
    in
      { expr: App ann rf.expr rx.expr, uses: mergeUsesAdd rf.uses rx.uses }
  e@(Var ann _) ->
    case getOccurrenceId ann of
      Nothing -> { expr: e, uses: Map.empty }
      Just bid -> { expr: e, uses: Map.insert bid { count: Just 1, escaping } Map.empty }
  Case ann scrs alts ->
    let
      rs =
        foldl
          (\acc e ->
            let re = countExpr false e
            in { out: pushBuf acc.out re.expr, uses: mergeUsesAdd acc.uses re.uses }
          )
          { out: emptyBuf, uses: Map.empty }
          scrs
      hasAnyGuards =
        Array.any
          (\(CaseAlternative _ rhs) -> case rhs of
            Left _ -> true
            Right _ -> false
          )
          alts
      mergeAlts = if hasAnyGuards then mergeUsesAdd else mergeUsesMax
      ra =
        foldl
          (\acc a ->
            let r = countAlt escaping a
            in { out: pushBuf acc.out r.alt, uses: mergeAlts acc.uses r.uses }
          )
          { out: emptyBuf, uses: Map.empty }
          alts
    in
      { expr: Case ann (finishBuf rs.out) (finishBuf ra.out), uses: mergeUsesAdd rs.uses ra.uses }
  Let ann binds body ->
    let
      rbody = countExpr escaping body
      rb = countLocalBinds binds rbody.uses
    in
      { expr: Let ann rb.binds rbody.expr, uses: rb.uses }
  TypeApp ann e ty ->
    let r = countExpr escaping e
    in { expr: TypeApp ann r.expr ty, uses: r.uses }

countLocalBinds :: Array Bind -> Uses -> { binds :: Array Bind, uses :: Uses }
countLocalBinds binds bodyUses =
  let
    n = Array.length binds
    go i uses revAcc =
      if i < 0 then { binds: Array.reverse (finishBuf revAcc), uses }
      else case Array.index binds i of
        Nothing -> go (i - 1) uses revAcc
        Just b ->
          let r = countLocalBind b uses
          in go (i - 1) r.uses (pushBuf revAcc r.bind)
  in
    go (n - 1) bodyUses emptyBuf

countLocalBind :: Bind -> Uses -> { bind :: Bind, uses :: Uses }
countLocalBind bind nextUses = case bind of
  NonRec ann ident expr ->
    let
      mBid = getBindingId ann
      escaping = case mBid of
        Nothing -> true
        Just k -> case Map.lookup k nextUses of
          Nothing -> false
          Just e -> e.escaping
      re = countExpr escaping expr
      remUses = withoutKey mBid nextUses
    in
      { bind: NonRec (setBound nextUses ann) ident re.expr
      , uses: mergeUsesAdd re.uses remUses
      }
  Rec bs ->
    let
      res =
        foldl
          (\acc b ->
            let re = countExpr true b.expr
            in { items: pushBuf acc.items (b { expr = re.expr }), uses: mergeUsesAdd acc.uses re.uses }
          )
          { items: emptyBuf, uses: Map.empty }
          bs
      repeated = mapUses (\v -> { count: Nothing, escaping: v.escaping }) res.uses
      total = mergeUsesAdd nextUses repeated
      keys = Array.mapMaybe (\b -> getBindingId b.ann) bs
      annotated = map (\b -> b { ann = setBound total b.ann }) (finishBuf res.items)
    in
      { bind: Rec annotated, uses: withoutKeys keys total }

countAlt :: Boolean -> CaseAlternative -> { alt :: CaseAlternative, uses :: Uses }
countAlt escaping (CaseAlternative binders result) =
  let
    res = case result of
      Right e ->
        let re = countExpr escaping e
        in { rhs: Right re.expr, uses: re.uses }
      Left guards ->
        let
          rg =
            foldl
              (\acc (Tuple g e) ->
                let
                  rg1 = countExpr false g
                  re1 = countExpr escaping e
                in
                  { out: pushBuf acc.out (Tuple rg1.expr re1.expr)
                  , uses: mergeUsesAdd acc.uses (mergeUsesAdd rg1.uses re1.uses)
                  }
              )
              { out: emptyBuf, uses: Map.empty }
              guards
        in
          { rhs: Left (finishBuf rg.out), uses: rg.uses }
    ids = collectBindersIds binders
    binders' = map (mapBinderAnn (setBound res.uses)) binders
  in
    { alt: CaseAlternative binders' res.rhs, uses: withoutKeys ids res.uses }

mapBinderAnn :: (Ann -> Ann) -> Binder -> Binder
mapBinderAnn f = case _ of
  NullBinder ann -> NullBinder (f ann)
  VarBinder ann ident -> VarBinder (f ann) ident
  NamedBinder ann ident inner -> NamedBinder (f ann) ident (mapBinderAnn f inner)
  ConstructorBinder ann tn cn bs -> ConstructorBinder (f ann) tn cn (map (mapBinderAnn f) bs)
  LiteralBinder ann lit ->
    LiteralBinder (f ann) case lit of
      ArrayLiteral bs -> ArrayLiteral (map (mapBinderAnn f) bs)
      ObjectLiteral fs -> ObjectLiteral (map (\(Tuple k b) -> Tuple k (mapBinderAnn f b)) fs)
      other -> other

collectBindersIds :: Array Binder -> Array Int
collectBindersIds bs = finishBuf (foldl collectBinderIds emptyBuf bs)

collectBinderIds :: ChunkBuf Int -> Binder -> ChunkBuf Int
collectBinderIds acc = case _ of
  NullBinder _ -> acc
  VarBinder ann _ -> pushMaybeBid ann acc
  NamedBinder ann _ inner -> collectBinderIds (pushMaybeBid ann acc) inner
  ConstructorBinder _ _ _ bs -> foldl collectBinderIds acc bs
  LiteralBinder _ lit -> case lit of
    ArrayLiteral bs -> foldl collectBinderIds acc bs
    ObjectLiteral fs -> foldl (\a (Tuple _ b) -> collectBinderIds a b) acc fs
    _ -> acc

pushMaybeBid :: Ann -> ChunkBuf Int -> ChunkBuf Int
pushMaybeBid ann acc = case getBindingId ann of
  Nothing -> acc
  Just bid -> pushBuf acc bid

--------------------------------------------------------------------------------
-- Collect blocked bindingIds (those with maxUses == Nothing)
--------------------------------------------------------------------------------

collectBlockedDecls :: Array Bind -> Live
collectBlockedDecls = foldl collectBlockedBind Set.empty

checkAnnBlocked :: Ann -> Live -> Live
checkAnnBlocked ann s = case ann.usage of
  Just u -> case u.bindingUsage of
    Just bu -> case bu.maxUses of
      Nothing -> Set.insert bu.bindingId s
      Just _ -> s
    Nothing -> s
  Nothing -> s

collectBlockedBind :: Live -> Bind -> Live
collectBlockedBind s = case _ of
  NonRec ann _ e -> collectBlockedExpr (checkAnnBlocked ann s) e
  Rec bs -> foldl (\acc b -> collectBlockedExpr (checkAnnBlocked b.ann acc) b.expr) s bs

collectBlockedExpr :: Live -> Expr -> Live
collectBlockedExpr s0 = case _ of
  Literal ann lit ->
    let s1 = checkAnnBlocked ann s0
    in case lit of
      ArrayLiteral xs -> foldl collectBlockedExpr s1 xs
      ObjectLiteral fs -> foldl (\a (Tuple _ v) -> collectBlockedExpr a v) s1 fs
      _ -> s1
  Constructor ann _ _ _ -> checkAnnBlocked ann s0
  Accessor ann _ e -> collectBlockedExpr (checkAnnBlocked ann s0) e
  ObjectUpdate ann e _ updates ->
    let s1 = collectBlockedExpr (checkAnnBlocked ann s0) e
    in foldl (\a (Tuple _ v) -> collectBlockedExpr a v) s1 updates
  Abs ann _ body -> collectBlockedExpr (checkAnnBlocked ann s0) body
  App ann f x -> collectBlockedExpr (collectBlockedExpr (checkAnnBlocked ann s0) f) x
  Var ann _ -> checkAnnBlocked ann s0
  Case ann scrs alts ->
    let s1 = foldl collectBlockedExpr (checkAnnBlocked ann s0) scrs
    in foldl collectBlockedAlt s1 alts
  Let ann binds body ->
    let s1 = foldl collectBlockedBind (checkAnnBlocked ann s0) binds
    in collectBlockedExpr s1 body
  TypeApp ann e _ -> collectBlockedExpr (checkAnnBlocked ann s0) e

collectBlockedAlt :: Live -> CaseAlternative -> Live
collectBlockedAlt s0 (CaseAlternative binders rhs) =
  let s1 = foldl collectBlockedBinder s0 binders
  in case rhs of
    Right e -> collectBlockedExpr s1 e
    Left guards -> foldl (\a (Tuple g e) -> collectBlockedExpr (collectBlockedExpr a g) e) s1 guards

collectBlockedBinder :: Live -> Binder -> Live
collectBlockedBinder s0 = case _ of
  NullBinder ann -> checkAnnBlocked ann s0
  VarBinder ann _ -> checkAnnBlocked ann s0
  NamedBinder ann _ inner -> collectBlockedBinder (checkAnnBlocked ann s0) inner
  ConstructorBinder ann _ _ bs -> foldl collectBlockedBinder (checkAnnBlocked ann s0) bs
  LiteralBinder ann lit ->
    let s1 = checkAnnBlocked ann s0
    in case lit of
      ArrayLiteral bs -> foldl collectBlockedBinder s1 bs
      ObjectLiteral fs -> foldl (\a (Tuple _ b) -> collectBlockedBinder a b) s1 fs
      _ -> s1

--------------------------------------------------------------------------------
-- Pass 3: Backward may-liveness for `lastLocalUse`
--------------------------------------------------------------------------------

lastTopBind :: Live -> Bind -> Bind
lastTopBind blocked = case _ of
  NonRec ann ident expr ->
    NonRec ann ident (lastExpr blocked Set.empty expr).expr
  Rec bs ->
    Rec (map (\b -> b { expr = (lastExpr blocked Set.empty b.expr).expr }) bs)

lastExpr :: Live -> Live -> Expr -> { expr :: Expr, live :: Live }
lastExpr blocked after = case _ of
  Literal ann lit ->
    case lit of
      ArrayLiteral xs ->
        let r = lastExprs blocked after xs
        in { expr: Literal ann (ArrayLiteral r.exprs), live: r.live }
      ObjectLiteral fs ->
        let
          r = lastFieldExprs blocked after fs
        in
          { expr: Literal ann (ObjectLiteral r.fields), live: r.live }
      other ->
        { expr: Literal ann other, live: after }
  e@(Constructor _ _ _ _) -> { expr: e, live: after }
  Accessor ann field e ->
    let r = lastExpr blocked after e
    in { expr: Accessor ann field r.expr, live: r.live }
  ObjectUpdate ann e copy updates ->
    let
      ru = lastFieldExprs blocked after updates
      re = lastExpr blocked ru.live e
    in
      { expr: ObjectUpdate ann re.expr copy ru.fields, live: re.live }
  Abs ann arg body ->
    let
      rb = lastExpr blocked Set.empty body
      free = case getBindingId ann of
        Nothing -> rb.live
        Just bid -> Set.delete bid rb.live
    in
      { expr: Abs ann arg rb.expr, live: Set.union after free }
  App ann f x ->
    let
      rx = lastExpr blocked after x
      rf = lastExpr blocked rx.live f
    in
      { expr: App ann rf.expr rx.expr, live: rf.live }
  e@(Var ann q) ->
    case ann.usage of
      Just u -> case u.variableUse of
        Just vu ->
          let
            bid = vu.bindingId
            proven = not (Set.member bid after) && not (Set.member bid blocked)
            vu' = vu { lastLocalUse = proven }
            ann' = ann { usage = Just (u { variableUse = Just vu' }) }
          in
            { expr: Var ann' q, live: Set.insert bid after }
        Nothing -> { expr: e, live: after }
      Nothing -> { expr: e, live: after }
  Case ann scrs alts ->
    let
      ra = lastAlts blocked after alts
      rs = lastExprs blocked ra.live scrs
    in
      { expr: Case ann rs.exprs ra.alts, live: rs.live }
  Let ann binds body ->
    let
      rbody = lastExpr blocked after body
      rb = lastLocalBinds blocked rbody.live binds
    in
      { expr: Let ann rb.binds rbody.expr, live: rb.live }
  TypeApp ann e ty ->
    let r = lastExpr blocked after e
    in { expr: TypeApp ann r.expr ty, live: r.live }

lastExprs :: Live -> Live -> Array Expr -> { exprs :: Array Expr, live :: Live }
lastExprs blocked after0 xs =
  let
    n = Array.length xs
    go i live revAcc =
      if i < 0 then { exprs: Array.reverse (finishBuf revAcc), live }
      else case Array.index xs i of
        Nothing -> go (i - 1) live revAcc
        Just e ->
          let r = lastExpr blocked live e
          in go (i - 1) r.live (pushBuf revAcc r.expr)
  in
    go (n - 1) after0 emptyBuf

lastFieldExprs :: Live -> Live -> Array (Tuple String Expr) -> { fields :: Array (Tuple String Expr), live :: Live }
lastFieldExprs blocked after0 fs =
  let
    n = Array.length fs
    go i live revAcc =
      if i < 0 then { fields: Array.reverse (finishBuf revAcc), live }
      else case Array.index fs i of
        Nothing -> go (i - 1) live revAcc
        Just (Tuple k e) ->
          let r = lastExpr blocked live e
          in go (i - 1) r.live (pushBuf revAcc (Tuple k r.expr))
  in
    go (n - 1) after0 emptyBuf

lastAlts :: Live -> Live -> Array CaseAlternative -> { alts :: Array CaseAlternative, live :: Live }
lastAlts blocked after alts =
  let
    n = Array.length alts
    go i fallback revAcc =
      if i < 0 then { alts: Array.reverse (finishBuf revAcc), live: fallback }
      else case Array.index alts i of
        Nothing -> go (i - 1) fallback revAcc
        Just (CaseAlternative binders result) ->
          let
            rRes = case result of
              Right e ->
                let re = lastExpr blocked after e
                in { rhs: Right re.expr, live: re.live }
              Left guards ->
                let
                  gn = Array.length guards
                  goG gi nextG revG =
                    if gi < 0 then { rhs: Left (Array.reverse (finishBuf revG)), live: nextG }
                    else case Array.index guards gi of
                      Nothing -> goG (gi - 1) nextG revG
                      Just (Tuple g e) ->
                        let
                          re = lastExpr blocked after e
                          rg = lastExpr blocked (Set.union re.live nextG) g
                        in
                          goG (gi - 1) rg.live (pushBuf revG (Tuple rg.expr re.expr))
                in
                  goG (gn - 1) fallback emptyBuf
            ids = collectBindersIds binders
            beforePat = foldl (\s bid -> Set.delete bid s) rRes.live ids
          in
            go (i - 1) (Set.union fallback beforePat) (pushBuf revAcc (CaseAlternative binders rRes.rhs))
  in
    go (n - 1) after emptyBuf

lastLocalBinds :: Live -> Live -> Array Bind -> { binds :: Array Bind, live :: Live }
lastLocalBinds blocked after0 binds =
  let
    n = Array.length binds
    go i live revAcc =
      if i < 0 then { binds: Array.reverse (finishBuf revAcc), live }
      else case Array.index binds i of
        Nothing -> go (i - 1) live revAcc
        Just (NonRec ann ident expr) ->
          let
            beforeBinding = case getBindingId ann of
              Nothing -> live
              Just bid -> Set.delete bid live
            re = lastExpr blocked beforeBinding expr
          in
            go (i - 1) re.live (pushBuf revAcc (NonRec ann ident re.expr))
        Just (Rec bs) ->
          let
            ids = Array.mapMaybe (\b -> getBindingId b.ann) bs
            grp = Set.fromFoldable ids
            rExprs = lastExprs (Set.union blocked grp) (Set.union live grp) (map (\b -> b.expr) bs)
            bs' = Array.zipWith (\b e -> b { expr = e }) bs rExprs.exprs
            before = foldl (\s bid -> Set.delete bid s) rExprs.live ids
          in
            go (i - 1) before (pushBuf revAcc (Rec bs'))
  in
    go (n - 1) after0 emptyBuf
