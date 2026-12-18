module Mu.CoreFn.Optimize
  ( optimizeCoreFnDecls
  , optimizeCoreFnDeclsWith
  , optimizeCoreFnDeclsWithOpts
  ) where

import Prelude

import Data.Array as Array
import Data.Char as Char
import Data.Either (Either(..))
import Data.Foldable (foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.String.CodeUnits as SCU
import Data.Tuple (Tuple(..))
import Mu.CoreFn.Types (Ann, Bind(..), Binder(..), CaseAlternative(..), ConstructorType(..), CoreFnType(..), Expr(..), Literal(..), Meta(..), ModuleName, Qualified(..), emptySpan)
import Mu.CoreFn.Usage (annotateUsageDecls)
import Mu.Pure (MuPerfOps, PtrMemo, StrInterner, internStr, ptrMemoApply, purePerfOps)
import Mu.Pure as Pure

-- | CoreFn optimization pass matching PureScript's CoreFn.Optimizer + CoreFn.CSE:
-- | 1. Eliminate `Data.Function.apply` ($) and `Data.Function.applyFlipped` (#).
-- | 2. Inline single-use / dead `$dict_N` bindings emitted by DictCache so only
-- |    genuinely shared dicts remain top-level before CSE.
-- | 3. Float `IsSyntheticApp` dictionary applications to their minimal enclosing
-- |    binding scope (top-level or directly under the dict-binding `Abs`),
-- |    deduplicating repeated applications and reinlining single-use non-plural ones.
optimizeCoreFnDecls :: ModuleName -> Array Bind -> Array Bind
optimizeCoreFnDecls = optimizeCoreFnDeclsWith purePerfOps

optimizeCoreFnDeclsWith :: MuPerfOps -> ModuleName -> Array Bind -> Array Bind
optimizeCoreFnDeclsWith = optimizeCoreFnDeclsWithOpts false

optimizeCoreFnDeclsWithOpts :: Boolean -> MuPerfOps -> ModuleName -> Array Bind -> Array Bind
optimizeCoreFnDeclsWithOpts skipUsage perf modName decls =
  let
    applied = map optBindApply decls
    inlined = inlineSingleUseDicts modName applied
    csed = optimizeCSE perf modName inlined
  in
    if skipUsage then csed else annotateUsageDecls csed

--------------------------------------------------------------------------------
-- 1. Data.Function.apply / applyFlipped elimination
--------------------------------------------------------------------------------

optBindApply :: Bind -> Bind
optBindApply = case _ of
  NonRec ann ident expr -> NonRec ann ident (optExprApply expr)
  Rec binds -> Rec (map (\b -> b { expr = optExprApply b.expr }) binds)

optExprApply :: Expr -> Expr
optExprApply = case _ of
  Var ann q -> Var ann q
  Constructor ann tn cn fields -> Constructor ann tn cn fields
  Literal ann lit -> Literal ann (optLitApply lit)
  Accessor ann field e -> Accessor ann field (optExprApply e)
  ObjectUpdate ann e copy fields ->
    ObjectUpdate ann (optExprApply e) copy (map (\(Tuple k v) -> Tuple k (optExprApply v)) fields)
  Abs ann arg body -> Abs ann arg (optExprApply body)
  TypeApp ann e ty -> TypeApp ann (optExprApply e) ty
  Case ann scrs alts -> Case ann (map optExprApply scrs) (map optAltApply alts)
  Let ann binds body -> Let ann (map optBindApply binds) (optExprApply body)
  App ann fn arg ->
    let
      fn' = optExprApply fn
      arg' = optExprApply arg
    in
      case fn' of
        App _ innerFn x ->
          case stripTypeApps innerFn of
            Var _ (Qualified (Just [ "Data", "Function" ]) "apply") ->
              App ann x arg'
            Var _ (Qualified (Just [ "Data", "Function" ]) "applyFlipped") ->
              App ann arg' x
            _ -> App ann fn' arg'
        _ -> App ann fn' arg'

optLitApply :: Literal Expr -> Literal Expr
optLitApply = case _ of
  ArrayLiteral xs -> ArrayLiteral (map optExprApply xs)
  ObjectLiteral fs -> ObjectLiteral (map (\(Tuple k v) -> Tuple k (optExprApply v)) fs)
  other -> other

optAltApply :: CaseAlternative -> CaseAlternative
optAltApply (CaseAlternative binders rhs) =
  CaseAlternative binders case rhs of
    Right body -> Right (optExprApply body)
    Left guards -> Left (map (\(Tuple g b) -> Tuple (optExprApply g) (optExprApply b)) guards)

stripTypeApps :: Expr -> Expr
stripTypeApps = case _ of
  TypeApp _ e _ -> stripTypeApps e
  other -> other

--------------------------------------------------------------------------------
-- 2. Inline single-use / dead `$dict_N` top-level bindings before CSE
--------------------------------------------------------------------------------

isDictIdent :: String -> Boolean
isDictIdent s = SCU.length s >= 6 && SCU.take 6 s == "$dict_"

inlineSingleUseDicts :: ModuleName -> Array Bind -> Array Bind
inlineSingleUseDicts modName decls =
  let
    dictDefs :: Map String Expr
    dictDefs =
      foldl
        (\acc b -> case b of
          NonRec _ ident expr | isDictIdent ident -> Map.insert ident expr acc
          _ -> acc
        )
        Map.empty
        decls
  in
    if Map.size dictDefs == 0 then
      decls
    else
      let
        counts :: Map String Int
        counts = foldl (countDictBind modName dictDefs) Map.empty decls

        -- Inline every `$dict_` used at most once (0 = dead, 1 = single-use).
        -- Since a single-use binding has totalUses == 1 across the entire module,
        -- inlining it never duplicates any AST node and lets CSE decide whether
        -- the enclosing synthetic app actually crosses an Abs or is plural.
        inlineMap :: Map String Expr
        inlineMap =
          foldl
            (\acc (Tuple ident expr) ->
              let
                c = case Map.lookup ident counts of
                  Just n -> n
                  Nothing -> 0
              in
                if c <= 1 then Map.insert ident expr acc else acc
            )
            Map.empty
            (Map.toUnfoldable dictDefs :: Array (Tuple String Expr))
      in
        if Map.size inlineMap == 0 then
          decls
        else
          let
            kept =
              Array.filter
                (\b -> case b of
                  NonRec _ ident _ -> not (Map.member ident inlineMap)
                  Rec _ -> true
                )
                decls
          in
            map (replaceLocalsBind modName inlineMap) kept

countDictBind :: ModuleName -> Map String Expr -> Map String Int -> Bind -> Map String Int
countDictBind modName dictDefs acc = case _ of
  NonRec _ _ e -> countDictExpr modName dictDefs acc e
  Rec bs -> foldl (\m b -> countDictExpr modName dictDefs m b.expr) acc bs

countDictExpr :: ModuleName -> Map String Expr -> Map String Int -> Expr -> Map String Int
countDictExpr modName dictDefs = go
  where
  go acc = case _ of
    Var _ (Qualified mbMod ident)
      | isSelf mbMod && Map.member ident dictDefs ->
          let
            prev = case Map.lookup ident acc of
              Just n -> n
              Nothing -> 0
          in
            Map.insert ident (prev + 1) acc
    Var _ _ -> acc
    Constructor _ _ _ _ -> acc
    Literal _ (ArrayLiteral xs) -> foldl go acc xs
    Literal _ (ObjectLiteral fs) -> foldl (\m (Tuple _ v) -> go m v) acc fs
    Literal _ _ -> acc
    Accessor _ _ e -> go acc e
    ObjectUpdate _ e _ fs -> foldl (\m (Tuple _ v) -> go m v) (go acc e) fs
    Abs _ _ body -> go acc body
    App _ fn arg -> go (go acc fn) arg
    TypeApp _ e _ -> go acc e
    Case _ scrs alts ->
      let
        a1 = foldl go acc scrs
      in
        foldl goAlt a1 alts
    Let _ bs body ->
      let
        a1 = foldl (countDictBind modName dictDefs) acc bs
      in
        go a1 body

  isSelf = case _ of
    Nothing -> true
    Just mn -> mn == modName

  goAlt acc (CaseAlternative _ rhs) = case rhs of
    Right body -> go acc body
    Left gs -> foldl (\m (Tuple g b) -> go (go m g) b) acc gs

--------------------------------------------------------------------------------
-- 3. CoreFn CSE (synthetic dictionary application floating)
--------------------------------------------------------------------------------

type BoundInfo =
  { depth :: Int
  , isRec :: Boolean
  }

type CSEEnv =
  { modName :: ModuleName
  , perf :: MuPerfOps
  , tyMemo :: PtrMemo
  , tyIntern :: StrInterner
  , exprMemo :: PtrMemo
  , exprIntern :: StrInterner
  , depth :: Int
  , deepestTopLevel :: Int
  , topBound :: Map String BoundInfo
  , localBound :: Map String BoundInfo
  }

type FloatEntry =
  { ident :: String
  , plurality :: Map String Boolean
  , expr :: Expr
  }

data FloatList
  = FLNil
  | FLCons FloatEntry FloatList

data BindList
  = BLNil
  | BLCons Bind BindList
  | BLAppend BindList BindList

type CSEState =
  { nextId :: Int
  , seen :: Map Int (Map String String)
  , newBindings :: Map Int FloatList
  , toBeReinlined :: Map String Expr
  }

type CSESummary =
  { scopesUsed :: Set Int
  , noFloatWithin :: Maybe Int
  , plurality :: Map String Boolean
  }

type CSERes a =
  { val :: a
  , summary :: CSESummary
  , state :: CSEState
  }

emptySummary :: CSESummary
emptySummary =
  { scopesUsed: Set.empty
  , noFloatWithin: Nothing
  , plurality: Map.empty
  }

mergeSummary :: CSESummary -> CSESummary -> CSESummary
mergeSummary a b =
  { scopesUsed:
      if Set.isEmpty a.scopesUsed then b.scopesUsed
      else if Set.isEmpty b.scopesUsed then a.scopesUsed
      else Set.union a.scopesUsed b.scopesUsed
  , noFloatWithin:
      case a.noFloatWithin, b.noFloatWithin of
        Nothing, y -> y
        x, Nothing -> x
        Just x, Just y -> Just (if x <= y then x else y)
  , plurality: mergePlurality a.plurality b.plurality
  }

-- | Smaller-into-larger union setting colliding keys to `true` (plural).
mergePlurality :: Map String Boolean -> Map String Boolean -> Map String Boolean
mergePlurality a b
  | Map.size a == 0 = b
  | Map.size b == 0 = a
  | Map.size a <= Map.size b =
      foldl
        (\acc (Tuple k v) ->
          case Map.lookup k acc of
            Just true -> acc
            Just false -> Map.insert k true acc
            Nothing -> Map.insert k v acc
        )
        b
        (Map.toUnfoldable a :: Array (Tuple String Boolean))
  | otherwise =
      foldl
        (\acc (Tuple k v) ->
          case Map.lookup k acc of
            Just true -> acc
            Just false -> Map.insert k true acc
            Nothing -> Map.insert k v acc
        )
        a
        (Map.toUnfoldable b :: Array (Tuple String Boolean))

markAllPlural :: Map String Boolean -> Map String Boolean
markAllPlural m
  | Map.size m == 0 = m
  | otherwise =
      let
        pairs = Map.toUnfoldable m :: Array (Tuple String Boolean)
      in
        if Array.all (\(Tuple _ v) -> v) pairs then m
        else
          foldl
            (\acc (Tuple k v) -> if v then acc else Map.insert k true acc)
            m
            pairs

-- | Every deeper scope `> d` already removed itself on exit, so removing `d`
-- | leaves strictly `{ x | x < d }` in O(log |S|) with zero allocation on miss.
filterSummaryToDepth :: Int -> CSESummary -> CSESummary
filterSummaryToDepth d s =
  let
    hasD = Set.member d s.scopesUsed
    dropNoFloat = case s.noFloatWithin of
      Just x -> x >= d
      Nothing -> false
  in
    if not hasD && not dropNoFloat then s
    else
      { scopesUsed: if hasD then Set.delete d s.scopesUsed else s.scopesUsed
      , noFloatWithin: if dropNoFloat then Nothing else s.noFloatWithin
      , plurality: s.plurality
      }

maxScopeUsed :: Set Int -> Int
maxScopeUsed s =
  if Set.isEmpty s then 0
  else foldl (\acc x -> if x > acc then x else acc) 0 s

addBoundIdents :: Boolean -> Array String -> BoundInfo -> CSEEnv -> CSEEnv
addBoundIdents isTopLevel idents info env =
  if isTopLevel then
    env { topBound = foldl (\m k -> Map.insert k info m) env.topBound idents }
  else
    env { localBound = foldl (\m k -> Map.insert k info m) env.localBound idents }

enterScope :: Boolean -> CSEEnv -> CSEEnv
enterScope isTopLevel env =
  let
    d' = env.depth + 1
  in
    if isTopLevel then
      env { depth = d', deepestTopLevel = d' }
    else
      env { depth = d' }

extractExprAnn :: Expr -> Ann
extractExprAnn = case _ of
  Var ann _ -> ann
  Literal ann _ -> ann
  Constructor ann _ _ _ -> ann
  Accessor ann _ _ -> ann
  ObjectUpdate ann _ _ _ -> ann
  Abs ann _ _ -> ann
  App ann _ _ -> ann
  TypeApp ann _ _ -> ann
  Case ann _ _ -> ann
  Let ann _ _ -> ann

generatedAnn :: Expr -> Ann
generatedAnn e =
  let
    ann = extractExprAnn e
  in
    { sourceSpan: emptySpan
    , typ: ann.typ
    , meta: Nothing
    , usage: Nothing
    }

isFunctionLikeType :: Maybe CoreFnType -> Boolean
isFunctionLikeType = case _ of
  Just (CFFunc _ _) -> true
  Just (CFConstrainedType _ _) -> true
  Just (CFForAll _ body) -> isFunctionLikeType (Just body)
  _ -> false

-- | Float only value/dictionary-producing synthetic applications (e.g.
-- | parameterized instance constructors like `eqArray eqInt`), not
-- | partially-applied polymorphic functions (`composeFlipped semigroupoidFn`,
-- | `foldl foldableArray`, `bind bindAff`, ...). Hoisting function-typed
-- | dictionary applications creates thousands of module-local `$cse_*`
-- | wrappers that break call saturation in `--dev` and explode Release
-- | monomorphization/PBO work.
shouldFloatExpr :: Expr -> Boolean
shouldFloatExpr = case _ of
  App ann fn _
    | ann.meta == Just IsSyntheticApp
    , not (isFunctionLikeType ann.typ) ->
        isSimpleExpr fn
  _ -> false

hasSyntheticAppExpr :: Expr -> Boolean
hasSyntheticAppExpr = case _ of
  Var _ _ -> false
  Constructor _ _ _ _ -> false
  Literal _ lit -> case lit of
    ArrayLiteral xs -> Array.any hasSyntheticAppExpr xs
    ObjectLiteral fs -> Array.any (\(Tuple _ e) -> hasSyntheticAppExpr e) fs
    _ -> false
  Accessor _ _ e -> hasSyntheticAppExpr e
  ObjectUpdate _ e _ fs -> hasSyntheticAppExpr e || Array.any (\(Tuple _ v) -> hasSyntheticAppExpr v) fs
  Abs _ _ body -> hasSyntheticAppExpr body
  App ann fn arg ->
    ann.meta == Just IsSyntheticApp || hasSyntheticAppExpr fn || hasSyntheticAppExpr arg
  TypeApp _ e _ -> hasSyntheticAppExpr e
  Case _ scrs alts ->
    Array.any hasSyntheticAppExpr scrs || Array.any hasSyntheticAppAlt alts
  Let _ binds body ->
    Array.any hasSyntheticAppBind binds || hasSyntheticAppExpr body

hasSyntheticAppAlt :: CaseAlternative -> Boolean
hasSyntheticAppAlt (CaseAlternative _ rhs) = case rhs of
  Right e -> hasSyntheticAppExpr e
  Left gs -> Array.any (\(Tuple g e) -> hasSyntheticAppExpr g || hasSyntheticAppExpr e) gs

hasSyntheticAppBind :: Bind -> Boolean
hasSyntheticAppBind = case _ of
  NonRec _ _ e -> hasSyntheticAppExpr e
  Rec bs -> Array.any (\b -> hasSyntheticAppExpr b.expr) bs

isSimpleExpr :: Expr -> Boolean
isSimpleExpr = case _ of
  Var _ _ -> true
  Accessor _ _ e -> isSimpleExpr e
  TypeApp _ e _ -> isSimpleExpr e
  App ann fn _ | ann.meta == Just IsSyntheticApp -> isSimpleExpr fn
  _ -> false

optimizeCSE :: MuPerfOps -> ModuleName -> Array Bind -> Array Bind
optimizeCSE perf modName decls =
  let
    initEnv :: CSEEnv
    initEnv =
      { modName
      , perf
      , tyMemo: perf.newPtrMemo 64
      , tyIntern: perf.newStrInterner 256
      , exprMemo: perf.newPtrMemo 128
      , exprIntern: perf.newStrInterner 256
      , depth: 0
      , deepestTopLevel: 0
      , topBound: Map.empty
      , localBound: Map.empty
      }
    initState :: CSEState
    initState =
      { nextId: 0
      , seen: Map.empty
      , newBindings: Map.empty
      , toBeReinlined: Map.empty
      }
    res0 = handleTopBinds initEnv decls 0 (Array.length decls) initState
    res1 = popScopeBinds initEnv res0
    allBinds = flattenBindList (BLAppend res1.val.floated res1.val.rest)
  in
    if Map.size res1.state.toBeReinlined == 0 then
      allBinds
    else
      map (replaceLocalsBind modName res1.state.toBeReinlined) allBinds

handleTopBinds :: CSEEnv -> Array Bind -> Int -> Int -> CSEState -> CSERes BindList
handleTopBinds env decls idx len st
  | idx >= len = { val: BLNil, summary: emptySummary, state: st }
  | otherwise =
      case Array.index decls idx of
        Nothing -> { val: BLNil, summary: emptySummary, state: st }
        Just (NonRec ann ident expr) ->
          let
            rExpr =
              if hasSyntheticAppExpr expr then handleExpr env expr st
              else { val: expr, summary: emptySummary, state: st }
            innerEnv = addBoundIdents true [ ident ] { depth: env.depth + 1, isRec: false } (enterScope true env)
            rInnerRaw = handleTopBinds innerEnv decls (idx + 1) len rExpr.state
            rInnerPopped = popScopeBinds innerEnv rInnerRaw
            innerSummary = filterSummaryToDepth innerEnv.depth rInnerPopped.summary
          in
            { val: BLCons (NonRec ann ident rExpr.val) (BLAppend rInnerPopped.val.floated rInnerPopped.val.rest)
            , summary: mergeSummary rExpr.summary innerSummary
            , state: rInnerPopped.state
            }
        Just (Rec binds) ->
          let
            recEnv0 = enterScope true env
            d = recEnv0.depth
            idents = map (\b -> b.ident) binds
            recEnvRec = addBoundIdents true idents { depth: d, isRec: true } recEnv0
            rRec =
              if Array.any (\b -> hasSyntheticAppExpr b.expr) binds then handleRecBindExprs recEnvRec binds st
              else { val: binds, summary: emptySummary, state: st }
            recEnvNonRec = addBoundIdents true idents { depth: d, isRec: false } recEnv0
            rInnerRaw = handleTopBinds recEnvNonRec decls (idx + 1) len rRec.state
            rInnerPopped = popScopeBinds recEnvNonRec rInnerRaw
            combinedSummary = filterSummaryToDepth d (mergeSummary rRec.summary rInnerPopped.summary)
          in
            { val: BLCons (Rec rRec.val) (BLAppend rInnerPopped.val.floated rInnerPopped.val.rest)
            , summary: combinedSummary
            , state: rInnerPopped.state
            }

handleLetBinds :: CSEEnv -> Array Bind -> Int -> Int -> Expr -> CSEState -> CSERes { binds :: BindList, body :: Expr }
handleLetBinds env decls idx len body st
  | idx >= len =
      let
        rBody = handleExpr env body st
      in
        { val: { binds: BLNil, body: rBody.val }
        , summary: rBody.summary
        , state: rBody.state
        }
  | otherwise =
      case Array.index decls idx of
        Nothing ->
          let
            rBody = handleExpr env body st
          in
            { val: { binds: BLNil, body: rBody.val }
            , summary: rBody.summary
            , state: rBody.state
            }
        Just (NonRec ann ident expr) ->
          let
            rExpr = handleExpr env expr st
            innerEnv = addBoundIdents false [ ident ] { depth: env.depth + 1, isRec: false } (enterScope false env)
            rInnerRaw = handleLetBinds innerEnv decls (idx + 1) len body rExpr.state
            rInnerPopped = popScopeBinds innerEnv rInnerRaw
            innerSummary = filterSummaryToDepth innerEnv.depth rInnerPopped.summary
          in
            { val:
                { binds: BLCons (NonRec ann ident rExpr.val) (BLAppend rInnerPopped.val.floated rInnerPopped.val.rest.binds)
                , body: rInnerPopped.val.rest.body
                }
            , summary: mergeSummary rExpr.summary innerSummary
            , state: rInnerPopped.state
            }
        Just (Rec binds) ->
          let
            recEnv0 = enterScope false env
            d = recEnv0.depth
            idents = map (\b -> b.ident) binds
            recEnvRec = addBoundIdents false idents { depth: d, isRec: true } recEnv0
            rRec = handleRecBindExprs recEnvRec binds st
            recEnvNonRec = addBoundIdents false idents { depth: d, isRec: false } recEnv0
            rInnerRaw = handleLetBinds recEnvNonRec decls (idx + 1) len body rRec.state
            rInnerPopped = popScopeBinds recEnvNonRec rInnerRaw
            combinedSummary = filterSummaryToDepth d (mergeSummary rRec.summary rInnerPopped.summary)
          in
            { val:
                { binds: BLCons (Rec rRec.val) (BLAppend rInnerPopped.val.floated rInnerPopped.val.rest.binds)
                , body: rInnerPopped.val.rest.body
                }
            , summary: combinedSummary
            , state: rInnerPopped.state
            }

handleRecBindExprs
  :: CSEEnv
  -> Array { ann :: Ann, ident :: String, expr :: Expr }
  -> CSEState
  -> CSERes (Array { ann :: Ann, ident :: String, expr :: Expr })
handleRecBindExprs env binds st0 =
  go 0 (Array.length binds) Pure.emptyBuf emptySummary st0
  where
  go i len acc sum st
    | i >= len = { val: Pure.finishBuf acc, summary: sum, state: st }
    | otherwise =
        case Array.index binds i of
          Nothing -> { val: Pure.finishBuf acc, summary: sum, state: st }
          Just b ->
            let
              r = handleExpr env b.expr st
            in
              go (i + 1) len (Pure.pushBuf acc (b { expr = r.val })) (mergeSummary sum r.summary) r.state

popScopeBinds :: forall a. CSEEnv -> CSERes a -> CSERes { floated :: BindList, rest :: a }
popScopeBinds env res =
  let
    d = env.depth
    st1 = if Map.member d res.state.seen then res.state { seen = Map.delete d res.state.seen } else res.state
  in
    case Map.lookup d st1.newBindings of
      Nothing ->
        { val: { floated: BLNil, rest: res.val }
        , summary: res.summary
        , state: st1
        }
      Just fl ->
        let
          st2 = st1 { newBindings = Map.delete d st1.newBindings }
          stepped = processFloats fl BLNil res.summary.plurality st2.toBeReinlined
        in
          { val: { floated: stepped.binds, rest: res.val }
          , summary: res.summary { plurality = stepped.plurality }
          , state: st2 { toBeReinlined = stepped.reinline }
          }
  where
  processFloats
    :: FloatList
    -> BindList
    -> Map String Boolean
    -> Map String Expr
    -> { binds :: BindList, plurality :: Map String Boolean, reinline :: Map String Expr }
  processFloats fl binds plur reinline = case fl of
    FLNil -> { binds, plurality: plur, reinline }
    FLCons entry rest ->
      let
        isPlural = case Map.lookup entry.ident plur of
          Just true -> true
          _ -> false
        plur' = mergePlurality plur entry.plurality
      in
        if isPlural then
          processFloats rest (BLCons (NonRec (generatedAnn entry.expr) entry.ident entry.expr) binds) plur' reinline
        else
          processFloats rest binds plur' (Map.insert entry.ident entry.expr reinline)

handleAndWrapExpr :: CSEEnv -> Expr -> CSEState -> CSERes Expr
handleAndWrapExpr env expr st =
  let
    r0 = handleExpr env expr st
    r1 = popScopeBinds env r0
    wrapped = case r1.val.floated of
      BLNil -> r1.val.rest
      _ ->
        let
          bs = flattenBindList r1.val.floated
        in
          case r1.val.rest of
            Let ann bs' body' -> Let ann (bs <> bs') body'
            other -> Let (generatedAnn other) bs other
  in
    { val: wrapped, summary: r1.summary, state: r1.state }

handleExpr :: CSEEnv -> Expr -> CSEState -> CSERes Expr
handleExpr env expr st =
  let
    r = handleExprInner env expr st
  in
    if shouldFloatExpr r.val then
      floatExpr env r
    else
      r

handleExprInner :: CSEEnv -> Expr -> CSEState -> CSERes Expr
handleExprInner env expr st = case expr of
  Var ann qname ->
    { val: Var ann qname
    , summary: summarizeVar env qname
    , state: st
    }
  Constructor ann tn cn fs ->
    { val: Constructor ann tn cn fs
    , summary: emptySummary
    , state: st
    }
  Literal ann lit ->
    let
      r = handleLiteral env lit st
    in
      { val: Literal ann r.val, summary: r.summary, state: r.state }
  Accessor ann field e ->
    let
      r = handleExpr env e st
    in
      { val: Accessor ann field r.val, summary: r.summary, state: r.state }
  ObjectUpdate ann e copy fields ->
    let
      rE = handleExpr env e st
      rFs = handleFieldExprs env fields rE.state
    in
      { val: ObjectUpdate ann rE.val copy rFs.val
      , summary: mergeSummary rE.summary rFs.summary
      , state: rFs.state
      }
  Abs ann arg body ->
    let
      innerEnv = addBoundIdents false [ arg ] { depth: env.depth + 1, isRec: false } (enterScope false env)
      rBody = handleAndWrapExpr innerEnv body st
      s0 = filterSummaryToDepth innerEnv.depth rBody.summary
      s1 = s0 { plurality = markAllPlural s0.plurality }
    in
      { val: Abs ann arg rBody.val
      , summary: s1
      , state: rBody.state
      }
  App ann fn arg ->
    let
      rFn = handleExpr env fn st
      rArg = handleExpr env arg rFn.state
    in
      { val: App ann rFn.val rArg.val
      , summary: mergeSummary rFn.summary rArg.summary
      , state: rArg.state
      }
  TypeApp ann e ty ->
    let
      r = handleExpr env e st
    in
      { val: TypeApp ann r.val ty, summary: r.summary, state: r.state }
  Case ann scrs alts ->
    let
      rScrs = handleExprArray env scrs st
      rAlts = handleCaseAlts env alts rScrs.state
    in
      { val: Case ann rScrs.val rAlts.val
      , summary: mergeSummary rScrs.summary rAlts.summary
      , state: rAlts.state
      }
  Let ann binds body ->
    let
      r = handleLetBinds env binds 0 (Array.length binds) body st
    in
      { val: Let ann (flattenBindList r.val.binds) r.val.body
      , summary: r.summary
      , state: r.state
      }

handleLiteral :: CSEEnv -> Literal Expr -> CSEState -> CSERes (Literal Expr)
handleLiteral env lit st = case lit of
  ArrayLiteral xs ->
    let
      r = handleExprArray env xs st
    in
      { val: ArrayLiteral r.val, summary: r.summary, state: r.state }
  ObjectLiteral fs ->
    let
      r = handleFieldExprs env fs st
    in
      { val: ObjectLiteral r.val, summary: r.summary, state: r.state }
  other ->
    { val: other, summary: emptySummary, state: st }

handleExprArray :: CSEEnv -> Array Expr -> CSEState -> CSERes (Array Expr)
handleExprArray env xs st0 = go 0 (Array.length xs) Pure.emptyBuf emptySummary st0
  where
  go i len acc sum st
    | i >= len = { val: Pure.finishBuf acc, summary: sum, state: st }
    | otherwise = case Array.index xs i of
        Nothing -> { val: Pure.finishBuf acc, summary: sum, state: st }
        Just e ->
          let
            r = handleExpr env e st
          in
            go (i + 1) len (Pure.pushBuf acc r.val) (mergeSummary sum r.summary) r.state

handleFieldExprs :: CSEEnv -> Array (Tuple String Expr) -> CSEState -> CSERes (Array (Tuple String Expr))
handleFieldExprs env fs st0 = go 0 (Array.length fs) Pure.emptyBuf emptySummary st0
  where
  go i len acc sum st
    | i >= len = { val: Pure.finishBuf acc, summary: sum, state: st }
    | otherwise = case Array.index fs i of
        Nothing -> { val: Pure.finishBuf acc, summary: sum, state: st }
        Just (Tuple k e) ->
          let
            r = handleExpr env e st
          in
            go (i + 1) len (Pure.pushBuf acc (Tuple k r.val)) (mergeSummary sum r.summary) r.state

handleCaseAlts :: CSEEnv -> Array CaseAlternative -> CSEState -> CSERes (Array CaseAlternative)
handleCaseAlts env alts st0 = go 0 (Array.length alts) Pure.emptyBuf emptySummary st0
  where
  go i len acc sum st
    | i >= len = { val: Pure.finishBuf acc, summary: sum, state: st }
    | otherwise = case Array.index alts i of
        Nothing -> { val: Pure.finishBuf acc, summary: sum, state: st }
        Just (CaseAlternative binders rhs) ->
          let
            idents = collectBinderIdents binders
            innerEnv = addBoundIdents false idents { depth: env.depth + 1, isRec: false } (enterScope false env)
          in
            case rhs of
              Right body ->
                let
                  rb = handleAndWrapExpr innerEnv body st
                  sFiltered = filterSummaryToDepth innerEnv.depth rb.summary
                in
                  go (i + 1) len (Pure.pushBuf acc (CaseAlternative binders (Right rb.val))) (mergeSummary sum sFiltered) rb.state
              Left guards ->
                let
                  rg = handleGuards innerEnv guards st
                  sFiltered = filterSummaryToDepth innerEnv.depth rg.summary
                in
                  go (i + 1) len (Pure.pushBuf acc (CaseAlternative binders (Left rg.val))) (mergeSummary sum sFiltered) rg.state

handleGuards :: CSEEnv -> Array (Tuple Expr Expr) -> CSEState -> CSERes (Array (Tuple Expr Expr))
handleGuards env guards st0 = go 0 (Array.length guards) Pure.emptyBuf emptySummary st0
  where
  go i len acc sum st
    | i >= len = { val: Pure.finishBuf acc, summary: sum, state: st }
    | otherwise = case Array.index guards i of
        Nothing -> { val: Pure.finishBuf acc, summary: sum, state: st }
        Just (Tuple g b) ->
          let
            rG = handleAndWrapExpr env g st
            rB = handleAndWrapExpr env b rG.state
          in
            go (i + 1) len (Pure.pushBuf acc (Tuple rG.val rB.val)) (mergeSummary sum (mergeSummary rG.summary rB.summary)) rB.state

collectBinderIdents :: Array Binder -> Array String
collectBinderIdents binders = foldl go [] binders
  where
  go acc = case _ of
    NullBinder _ -> acc
    VarBinder _ v -> Array.snoc acc v
    NamedBinder _ v inner -> go (Array.snoc acc v) inner
    ConstructorBinder _ _ _ args -> foldl go acc args
    LiteralBinder _ (ArrayLiteral xs) -> foldl go acc xs
    LiteralBinder _ (ObjectLiteral fs) -> foldl (\a (Tuple _ b) -> go a b) acc fs
    LiteralBinder _ _ -> acc

summarizeVar :: CSEEnv -> Qualified String -> CSESummary
summarizeVar env (Qualified mbMod ident) =
  let
    info = case mbMod of
      Nothing ->
        case Map.lookup ident env.localBound of
          Just b -> b
          Nothing ->
            case Map.lookup ident env.topBound of
              Just b -> b
              Nothing -> { depth: 0, isRec: false }
      Just mn | mn == env.modName ->
        case Map.lookup ident env.topBound of
          Just b -> b
          Nothing -> { depth: 0, isRec: false }
      Just _ ->
        { depth: 0, isRec: false }
  in
    if info.depth == 0 then emptySummary
    else
      { scopesUsed: Set.singleton info.depth
      , noFloatWithin: if info.isRec then Just info.depth else Nothing
      , plurality: Map.empty
      }

floatExpr :: CSEEnv -> CSERes Expr -> CSERes Expr
floatExpr env res = case res.summary.noFloatWithin of
  Just _ -> res
  Nothing ->
    let
      deepest = maxScopeUsed res.summary.scopesUsed
      key = exprCseKey env.perf env.tyMemo env.tyIntern env.exprMemo env.exprIntern res.val
      scopeMap = case Map.lookup deepest res.state.seen of
        Just m -> m
        Nothing -> Map.empty
      lookupRes = case Map.lookup key scopeMap of
        Just existingIdent ->
          { isNew: false, ident: existingIdent, st: res.state }
        Nothing ->
          let
            ident = "$cse_" <> show res.state.nextId
            scopeMap' = Map.insert key ident scopeMap
            st' = res.state
              { nextId = res.state.nextId + 1
              , seen = Map.insert deepest scopeMap' res.state.seen
              }
          in
            { isNew: true, ident, st: st' }
      stFinal =
        if lookupRes.isNew then
          let
            prev = case Map.lookup deepest lookupRes.st.newBindings of
              Just fl -> fl
              Nothing -> FLNil
            entry =
              { ident: lookupRes.ident
              , plurality: res.summary.plurality
              , expr: res.val
              }
          in
            lookupRes.st { newBindings = Map.insert deepest (FLCons entry prev) lookupRes.st.newBindings }
        else
          lookupRes.st
      qname =
        if deepest > env.deepestTopLevel then
          Qualified Nothing lookupRes.ident
        else
          Qualified (Just env.modName) lookupRes.ident
      summary' =
        res.summary { plurality = Map.insert lookupRes.ident false Map.empty }
    in
      { val: Var (generatedAnn res.val) qname
      , summary: summary'
      , state: stFinal
      }

--------------------------------------------------------------------------------
-- Reinlining pass for non-plural floated identifiers / single-use `$dict_`s
--------------------------------------------------------------------------------

replaceLocalsBind :: ModuleName -> Map String Expr -> Bind -> Bind
replaceLocalsBind modName repl = case _ of
  NonRec ann ident expr -> NonRec ann ident (replaceLocalsExpr modName repl expr)
  Rec binds -> Rec (map (\b -> b { expr = replaceLocalsExpr modName repl b.expr }) binds)

replaceLocalsExpr :: ModuleName -> Map String Expr -> Expr -> Expr
replaceLocalsExpr modName repl = go
  where
  go e = case e of
    Var _ (Qualified mbMod ident)
      | isLocalOrSelf mbMod ->
          case Map.lookup ident repl of
            Just target -> go target
            Nothing -> e
    Var _ _ -> e
    Constructor _ _ _ _ -> e
    Literal ann lit -> Literal ann (goLit lit)
    Accessor ann f inner -> Accessor ann f (go inner)
    ObjectUpdate ann inner copy fs ->
      ObjectUpdate ann (go inner) copy (map (\(Tuple k v) -> Tuple k (go v)) fs)
    Abs ann arg body -> Abs ann arg (go body)
    App ann fn arg -> App ann (go fn) (go arg)
    TypeApp ann inner ty -> TypeApp ann (go inner) ty
    Case ann scrs alts -> Case ann (map go scrs) (map goAlt alts)
    Let ann binds body -> Let ann (map (replaceLocalsBind modName repl) binds) (go body)

  isLocalOrSelf = case _ of
    Nothing -> true
    Just mn -> mn == modName

  goLit = case _ of
    ArrayLiteral xs -> ArrayLiteral (map go xs)
    ObjectLiteral fs -> ObjectLiteral (map (\(Tuple k v) -> Tuple k (go v)) fs)
    other -> other

  goAlt (CaseAlternative binders rhs) =
    CaseAlternative binders case rhs of
      Right body -> Right (go body)
      Left guards -> Left (map (\(Tuple g b) -> Tuple (go g) (go b)) guards)

--------------------------------------------------------------------------------
-- Structural CSE key with O(1) pointer-memoized CoreFnType interning
--------------------------------------------------------------------------------

tyCseKey :: MuPerfOps -> PtrMemo -> StrInterner -> CoreFnType -> String
tyCseKey perf memo tyIntern = go
  where
  go ty = case ty of
    CFInt -> "I"
    CFNumber -> "N"
    CFString -> "S"
    CFBoolean -> "B"
    CFChar -> "C"
    CFUnit -> "U"
    CFAny -> "?"
    CFTypeLevelString s -> "\"" <> show (SCU.length s) <> ":" <> s
    CFTypeVar v -> "'" <> v
    _ -> ptrMemoApply memo goCompound ty

  goCompound = case _ of
    CFArray t -> internStr tyIntern ("[" <> go t <> "]")
    CFAdt fqn args -> internStr tyIntern ("D(" <> perf.joinStrings "." fqn <> ":" <> perf.joinStrings "," (map go args) <> ")")
    CFTypeApp c args -> internStr tyIntern ("T(" <> go c <> ":" <> perf.joinStrings "," (map go args) <> ")")
    CFFunc args ret -> internStr tyIntern ("F(" <> perf.joinStrings "," (map go args) <> "->" <> go ret <> ")")
    CFRow fs tail ->
      let
        fKeys = map (\(Tuple k t) -> k <> ":" <> go t) fs
        tStr = case tail of
          Nothing -> ""
          Just t -> "|" <> go t
      in
        internStr tyIntern ("R(" <> perf.joinStrings "," fKeys <> tStr <> ")")
    CFRecord r -> internStr tyIntern ("{" <> go r <> "}")
    CFForAll vs b -> internStr tyIntern ("Q(" <> perf.joinStrings "," vs <> "." <> go b <> ")")
    CFTypeLam vs b -> internStr tyIntern ("L(" <> perf.joinStrings "," vs <> "." <> go b <> ")")
    CFConstrainedType cs b ->
      let
        cKeys = map (\(Tuple fqn args) -> perf.joinStrings "." fqn <> ":" <> perf.joinStrings "," (map go args)) cs
      in
        internStr tyIntern ("C(" <> perf.joinStrings ";" cKeys <> "=>" <> go b <> ")")
    other -> go other

annCseKey :: MuPerfOps -> PtrMemo -> StrInterner -> Ann -> String
annCseKey perf memo tyIntern ann =
  let
    t = case ann.typ of
      Nothing -> "_"
      Just ty -> tyCseKey perf memo tyIntern ty
    m = case ann.meta of
      Nothing -> "_"
      Just meta -> metaKey perf meta
  in
    t <> "|" <> m

metaKey :: MuPerfOps -> Meta -> String
metaKey perf = case _ of
  IsConstructor ProductType fs -> "CP:" <> perf.joinStrings "," fs
  IsConstructor SumType fs -> "CS:" <> perf.joinStrings "," fs
  IsNewtype -> "N"
  IsTypeClassConstructor -> "C"
  IsForeign -> "F"
  IsWhere -> "W"
  IsSyntheticApp -> "A"

qnameKey :: Qualified String -> String
qnameKey (Qualified mbMod ident) = case mbMod of
  Nothing -> ident
  Just mn -> Pure.joinStrings "." mn <> "." <> ident

exprCseKey :: MuPerfOps -> PtrMemo -> StrInterner -> PtrMemo -> StrInterner -> Expr -> String
exprCseKey perf tyMemo tyIntern exprMemo exprIntern = go
  where
  go e = ptrMemoApply exprMemo goExpr e

  goExpr = case _ of
    Var ann q -> internStr exprIntern ("V(" <> annCseKey perf tyMemo tyIntern ann <> ";" <> qnameKey q <> ")")
    Constructor ann tn cn fs -> internStr exprIntern ("K(" <> annCseKey perf tyMemo tyIntern ann <> ";" <> tn <> ";" <> cn <> ";" <> perf.joinStrings "," fs <> ")")
    Accessor ann f e -> internStr exprIntern ("G(" <> annCseKey perf tyMemo tyIntern ann <> ";" <> f <> ";" <> go e <> ")")
    TypeApp ann e ty -> internStr exprIntern ("Y(" <> annCseKey perf tyMemo tyIntern ann <> ";" <> go e <> ";" <> tyCseKey perf tyMemo tyIntern ty <> ")")
    App ann fn arg -> internStr exprIntern ("A(" <> annCseKey perf tyMemo tyIntern ann <> ";" <> go fn <> ";" <> go arg <> ")")
    Abs ann arg body -> internStr exprIntern ("L(" <> annCseKey perf tyMemo tyIntern ann <> ";" <> arg <> ";" <> go body <> ")")
    ObjectUpdate ann e copy fs ->
      internStr exprIntern
        ("U(" <> annCseKey perf tyMemo tyIntern ann <> ";" <> go e <> ";"
          <> (case copy of
                Nothing -> "_"
                Just cs -> perf.joinStrings "," cs)
          <> ";" <> perf.joinStrings "," (map (\(Tuple k v) -> k <> "=" <> go v) fs) <> ")")
    Literal ann lit -> internStr exprIntern ("X(" <> annCseKey perf tyMemo tyIntern ann <> ";" <> goLit lit <> ")")
    Case ann scrs alts ->
      internStr exprIntern
        ("C(" <> annCseKey perf tyMemo tyIntern ann <> ";" <> perf.joinStrings "," (map go scrs)
          <> ";" <> perf.joinStrings ";" (map goAlt alts) <> ")")
    Let ann binds body ->
      internStr exprIntern ("E(" <> annCseKey perf tyMemo tyIntern ann <> ";" <> perf.joinStrings ";" (map goBind binds) <> ";" <> go body <> ")")

  goLit = case _ of
    IntLiteral i -> "i" <> show i
    NumberLiteral n -> if n == 0.0 && (1.0 / n) < 0.0 then "n-0.0" else "n" <> show n
    StringLiteral s -> "s" <> show (SCU.length s) <> ":" <> s
    CharLiteral c -> "c" <> show (Char.toCharCode c)
    BooleanLiteral b -> if b then "bt" else "bf"
    ArrayLiteral xs -> "a[" <> perf.joinStrings "," (map go xs) <> "]"
    ObjectLiteral fs -> "o{" <> perf.joinStrings "," (map (\(Tuple k v) -> k <> "=" <> go v) fs) <> "}"

  goBind = case _ of
    NonRec ann ident e -> "NR(" <> annCseKey perf tyMemo tyIntern ann <> ";" <> ident <> ";" <> go e <> ")"
    Rec bs -> "RC(" <> perf.joinStrings ";" (map (\b -> annCseKey perf tyMemo tyIntern b.ann <> ":" <> b.ident <> "=" <> go b.expr) bs) <> ")"

  goAlt (CaseAlternative binders rhs) =
    perf.joinStrings "," (map (binderCseKey perf) binders) <> "->" <> case rhs of
      Right b -> go b
      Left gs -> perf.joinStrings "|" (map (\(Tuple g b) -> go g <> "=>" <> go b) gs)

binderCseKey :: MuPerfOps -> Binder -> String
binderCseKey perf = case _ of
  NullBinder _ -> "_"
  VarBinder _ v -> "v" <> v
  NamedBinder _ v b -> v <> "@" <> binderCseKey perf b
  ConstructorBinder _ tn cn args -> "k" <> qnameKey tn <> ":" <> qnameKey cn <> "(" <> perf.joinStrings "," (map (binderCseKey perf) args) <> ")"
  LiteralBinder _ lit -> case lit of
    IntLiteral i -> "i" <> show i
    NumberLiteral n -> if n == 0.0 && (1.0 / n) < 0.0 then "n-0.0" else "n" <> show n
    StringLiteral s -> "s" <> show (SCU.length s) <> ":" <> s
    CharLiteral c -> "c" <> show (Char.toCharCode c)
    BooleanLiteral b -> if b then "bt" else "bf"
    ArrayLiteral xs -> "a[" <> perf.joinStrings "," (map (binderCseKey perf) xs) <> "]"
    ObjectLiteral fs -> "o{" <> perf.joinStrings "," (map (\(Tuple k v) -> k <> "=" <> binderCseKey perf v) fs) <> "}"

--------------------------------------------------------------------------------
-- O(N) BindList flattening via 64-element batching
--------------------------------------------------------------------------------

flattenBindList :: BindList -> Array Bind
flattenBindList root =
  let
    res = go [ root ] [] []
  in
    Array.concat (if Array.length res.curr > 0 then Array.snoc res.chunks res.curr else res.chunks)
  where
  go stack chunks curr =
    case Array.unsnoc stack of
      Nothing -> { chunks, curr }
      Just { init: rest, last: item } ->
        case item of
          BLNil -> go rest chunks curr
          BLCons b tl ->
            let
              curr' = Array.snoc curr b
              rest' = case tl of
                BLNil -> rest
                _ -> Array.snoc rest tl
            in
              if Array.length curr' >= 64 then
                go rest' (Array.snoc chunks curr') []
              else
                go rest' chunks curr'
          BLAppend l r ->
            let
              s1 = case r of
                BLNil -> rest
                _ -> Array.snoc rest r
              s2 = case l of
                BLNil -> s1
                _ -> Array.snoc s1 l
            in
              go s2 chunks curr
