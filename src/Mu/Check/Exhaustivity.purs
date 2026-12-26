module Mu.Check.Exhaustivity
  ( CtorEnv
  , CtorSig
  , ExhaustivityResult
  , buildCtorEnv
  , checkModuleExhaustivity
  , checkModuleExhaustivityWithPar
  , exprHasPartialCase
  , checkExprPartialWithIfaces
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
import Mu.CoreFn.Types (Ann, Bind(..), Binder(..), CaseAlternative(..), ConstructorType(..), CoreFnType(..), DataDecl, Expr(..), Literal(..), ModuleName, Qualified(..), SourceSpan)
import Mu.Diagnostic (Diagnostic, mkErrorAt, mkWarningAt)
import Mu.Module.Interface (CtorInfo, ModuleInterface)
import Mu.Pure (ChunkBuf, emptyBuf, finishBuf, pushBuf)
import Mu.Pure as Pure

type ExhaustivityResult =
  { errors :: Array Diagnostic
  , warnings :: Array Diagnostic
  }

type CtorSig =
  { key :: String
  , display :: String
  , arity :: Int
  }

-- | Map from canonical type key `"Mod.TypeName"` -> complete list of its constructors.
type CtorEnv = Map String (Array CtorSig)

type CtorCache = Map String (Maybe (Array CtorSig))

data Pat
  = PWild
  | PCtor String String String (Array Pat) -- typeKey, ctorKey, display, args
  | PBool Boolean
  | PLit String String -- litKey, display
  | PArr (Array Pat)
  | PRec (Array (Tuple String Pat))

type CheckCtx =
  { modKey :: String
  , filePath :: String
  , localEnv :: CtorEnv
  , ifaces :: Map String ModuleInterface
  , prebuilt :: Maybe CtorEnv
  , onlyPartial :: Boolean
  }

type CheckSt =
  { errors :: ChunkBuf Diagnostic
  , warnings :: ChunkBuf Diagnostic
  , hasError :: Boolean
  , ctorCache :: CtorCache
  }

emptyCheckSt :: CheckSt
emptyCheckSt =
  { errors: emptyBuf
  , warnings: emptyBuf
  , hasError: false
  , ctorCache: Map.empty
  }

-- | Maranget pattern-matching exhaustivity & redundancy checker on typed CoreFn declarations.
-- | Resolves imported ADT constructor signatures lazily on demand (memoized per module)
-- | without pre-scanning the AST or indexing unused imported modules.
checkModuleExhaustivity
  :: ModuleName
  -> String
  -> Array ModuleName
  -> Array DataDecl
  -> Map String CtorInfo
  -> Map String ModuleInterface
  -> Array Bind
  -> ExhaustivityResult
checkModuleExhaustivity = checkModuleExhaustivityWithPar map

chunkBinds :: Int -> Array Bind -> Array (Array Bind)
chunkBinds chunkSize xs =
  let
    n = Array.length xs
    go i acc =
      if i >= n then finishBuf acc
      else
        let end = if i + chunkSize > n then n else i + chunkSize
        in go end (pushBuf acc (Array.slice i end xs))
  in
    go 0 emptyBuf

checkModuleExhaustivityWithPar
  :: (forall a b. (a -> b) -> Array a -> Array b)
  -> ModuleName
  -> String
  -> Array ModuleName
  -> Array DataDecl
  -> Map String CtorInfo
  -> Map String ModuleInterface
  -> Array Bind
  -> ExhaustivityResult
checkModuleExhaustivityWithPar parMapFn modName filePath _importedMods localDataDecls localCtors ifaces decls =
  let
    modKey = modKeyFast modName
    localEnv = buildLocalCtorEnv modKey localDataDecls localCtors
    ctx =
      { modKey
      , filePath
      , localEnv
      , ifaces
      , prebuilt: Nothing
      , onlyPartial: false
      }
    nDecls = Array.length decls
  in
    if nDecls < 64 then
      let stFinal = foldl (checkBind ctx false) emptyCheckSt decls
      in { errors: finishBuf stFinal.errors, warnings: finishBuf stFinal.warnings }
    else
      let
        chunkSize =
          let c = (nDecls + 7) / 8
          in if c < 8 then 8 else c
        chunks = chunkBinds chunkSize decls
        results =
          parMapFn
            (\chunk ->
              let stC = foldl (checkBind ctx false) emptyCheckSt chunk
              in { errors: finishBuf stC.errors, warnings: finishBuf stC.warnings }
            )
            chunks
      in
        { errors: Array.concatMap (\r -> r.errors) results
        , warnings: Array.concatMap (\r -> r.warnings) results
        }

exprHasPartialCase :: CtorEnv -> Expr -> Boolean
exprHasPartialCase ctorEnv expr =
  let
    ctx =
      { modKey: ""
      , filePath: ""
      , localEnv: Map.empty
      , ifaces: Map.empty
      , prebuilt: Just ctorEnv
      , onlyPartial: true
      }
    stFinal = checkExpr ctx false emptyCheckSt expr
  in
    stFinal.hasError

checkExprPartialWithIfaces
  :: ModuleName
  -> Array DataDecl
  -> Map String CtorInfo
  -> Map String ModuleInterface
  -> Expr
  -> Boolean
checkExprPartialWithIfaces modName localDataDecls localCtors ifaces expr =
  let
    modKey = modKeyFast modName
    localEnv = buildLocalCtorEnv modKey localDataDecls localCtors
    ctx =
      { modKey
      , filePath: ""
      , localEnv
      , ifaces
      , prebuilt: Nothing
      , onlyPartial: true
      }
    stFinal = checkExpr ctx false emptyCheckSt expr
  in
    stFinal.hasError

modKeyFast :: ModuleName -> String
modKeyFast = case _ of
  [ a ] -> a
  [ a, b ] -> a <> "." <> b
  [ a, b, c ] -> a <> "." <> b <> "." <> c
  xs -> Pure.joinStrings "." xs

buildLocalCtorEnv :: String -> Array DataDecl -> Map String CtorInfo -> CtorEnv
buildLocalCtorEnv modKey localDataDecls localCtors =
  let
    env0 =
      foldl
        (\acc ci ->
          if ci.isNewtype || ci.ctorType == ProductType then
            let
              tk = qualKey modKey ci.typeName
              ck = qualKey modKey ci.ctorName
              disp = qualIdent ci.ctorName
            in
              Map.insert tk [ { key: ck, display: disp, arity: Array.length ci.fieldNames } ] acc
          else
            acc
        )
        Map.empty
        (Array.fromFoldable (Map.values localCtors))
  in
    foldl
      (\acc d ->
        let
          tk = if modKey == "" then d.name else modKey <> "." <> d.name
          sigs =
            map
              (\c ->
                { key: if modKey == "" then c.name else modKey <> "." <> c.name
                , display: c.name
                , arity: Array.length c.fields
                }
              )
              d.constructors
        in
          Map.insert tk sigs acc
      )
      env0
      localDataDecls

-- | Legacy eager builder kept exported for callers/tests.
buildCtorEnv :: ModuleName -> Array DataDecl -> Map String CtorInfo -> Array ModuleInterface -> CtorEnv
buildCtorEnv modName localDataDecls localCtors relevantIfaces =
  let
    modKey = modKeyFast modName
    env0 =
      foldl
        (\acc iface ->
          let imKey = modKeyFast iface.moduleName
          in
            foldl
              (\a ci ->
                if ci.isNewtype || ci.ctorType == ProductType then
                  let
                    tk = qualKey imKey ci.typeName
                    ck = qualKey imKey ci.ctorName
                    disp = qualIdent ci.ctorName
                  in
                    Map.insert tk [ { key: ck, display: disp, arity: Array.length ci.fieldNames } ] a
                else
                  a
              )
              acc
              (Array.fromFoldable (Map.values iface.ctors))
        )
        Map.empty
        relevantIfaces

    env1 =
      foldl
        (\acc iface ->
          let
            imKey = modKeyFast iface.moduleName
            byType =
              foldl
                (\m ci ->
                  let
                    tk = qualKey imKey ci.typeName
                    ck = qualKey imKey ci.ctorName
                    disp = qualIdent ci.ctorName
                    sig = { key: ck, display: disp, arity: Array.length ci.fieldNames }
                  in
                    case Map.lookup tk m of
                      Nothing -> Map.insert tk [ sig ] m
                      Just existing ->
                        if Array.any (\s -> s.key == ck) existing then m
                        else Map.insert tk (Array.snoc existing sig) m
                )
                Map.empty
                (Array.fromFoldable (Map.values iface.ctors))
          in
            foldl
              (\a (Tuple localTn ctorNames) ->
                case Map.lookup localTn iface.types of
                  Nothing -> a
                  Just fqn ->
                    let
                      tk = modKeyFast fqn
                      ownerMod = Array.slice 0 (Array.length fqn - 1) fqn
                      ownerKey = modKeyFast ownerMod
                    in
                      if Array.null ctorNames then
                        Map.insert tk [] a
                      else
                        let
                          sigs =
                            Array.mapMaybe
                              (\cn ->
                                case Map.lookup cn iface.ctors of
                                  Just ci ->
                                    Just
                                      { key: qualKey ownerKey ci.ctorName
                                      , display: cn
                                      , arity: Array.length ci.fieldNames
                                      }
                                  Nothing ->
                                    case Map.lookup tk byType of
                                      Just xs -> Array.find (\s -> s.display == cn) xs
                                      Nothing -> Nothing
                              )
                              ctorNames
                        in
                          if Array.length sigs == Array.length ctorNames then
                            Map.insert tk sigs a
                          else
                            a
              )
              acc
              (Map.toUnfoldable iface.typeCtors :: Array (Tuple String (Array String)))
        )
        env0
        relevantIfaces
    localEnv = buildLocalCtorEnv modKey localDataDecls localCtors
  in
    Map.union localEnv env1

-- | Resolve a single canonical type key `"Mod.Sub.TypeName"` lazily from `localEnv` / `ifaces`
-- | with memoization in `ctorCache`.
ensureCtorKey :: CheckCtx -> CtorCache -> String -> CtorCache
ensureCtorKey ctx cache tk =
  case ctx.prebuilt of
    Just _ -> cache
    Nothing ->
      if Map.member tk ctx.localEnv || Map.member tk cache then
        cache
      else
        Map.insert tk (resolveCtorSigs ctx tk) cache

findMapArr :: forall a b. (a -> Maybe b) -> Array a -> Maybe b
findMapArr f xs = go 0
  where
  n = Array.length xs
  go i =
    if i >= n then Nothing
    else case Array.index xs i of
      Nothing -> Nothing
      Just x -> case f x of
        Just y -> Just y
        Nothing -> go (i + 1)

lastDotIndex :: String -> Maybe Int
lastDotIndex s = go (SCU.length s - 1)
  where
  go i =
    if i < 0 then Nothing
    else case SCU.charAt i s of
      Just '.' -> Just i
      _ -> go (i - 1)

resolveCtorSigs :: CheckCtx -> String -> Maybe (Array CtorSig)
resolveCtorSigs ctx tk =
  case lastDotIndex tk of
    Nothing -> Nothing
    Just dotIdx ->
      let
        ownerKey = SCU.take dotIdx tk
        typeName = SCU.drop (dotIdx + 1) tk
      in
        if ownerKey == ctx.modKey then
          Nothing
        else
          case Map.lookup ownerKey ctx.ifaces of
            Just iface ->
              case resolveInOwnerIface tk ownerKey typeName iface of
                Just sigs -> Just sigs
                Nothing -> resolveInAnyIface tk ctx.ifaces
            Nothing ->
              resolveInAnyIface tk ctx.ifaces

resolveInOwnerIface :: String -> String -> String -> ModuleInterface -> Maybe (Array CtorSig)
resolveInOwnerIface tk ownerKey typeName iface =
  case Map.lookup typeName iface.typeCtors of
    Just ctorNames ->
      if Array.null ctorNames then
        Just []
      else
        let
          sigs =
            Array.mapMaybe
              (\cn ->
                case Map.lookup cn iface.ctors of
                  Just ci ->
                    Just
                      { key: qualKey ownerKey ci.ctorName
                      , display: cn
                      , arity: Array.length ci.fieldNames
                      }
                  Nothing ->
                    findCtorByTypeAndName ownerKey tk cn iface.ctors
              )
              ctorNames
        in
          if Array.length sigs == Array.length ctorNames then Just sigs
          else findProductCtor ownerKey tk iface.ctors
    Nothing ->
      findProductCtor ownerKey tk iface.ctors

findCtorByTypeAndName :: String -> String -> String -> Map String CtorInfo -> Maybe CtorSig
findCtorByTypeAndName imKey tk cn ctors =
  findMapArr
    (\ci ->
      if qualKey imKey ci.typeName == tk && qualIdent ci.ctorName == cn then
        Just { key: qualKey imKey ci.ctorName, display: cn, arity: Array.length ci.fieldNames }
      else Nothing
    )
    (Array.fromFoldable (Map.values ctors))

findProductCtor :: String -> String -> Map String CtorInfo -> Maybe (Array CtorSig)
findProductCtor imKey tk ctors =
  findMapArr
    (\ci ->
      if (ci.isNewtype || ci.ctorType == ProductType) && qualKey imKey ci.typeName == tk then
        Just [ { key: qualKey imKey ci.ctorName, display: qualIdent ci.ctorName, arity: Array.length ci.fieldNames } ]
      else Nothing
    )
    (Array.fromFoldable (Map.values ctors))

resolveInAnyIface :: String -> Map String ModuleInterface -> Maybe (Array CtorSig)
resolveInAnyIface tk ifaces =
  findMapArr checkIface (Array.fromFoldable (Map.values ifaces))
  where
  checkIface iface =
    let
      imKey = modKeyFast iface.moduleName
      fromTypeCtors =
        findMapArr
          (\(Tuple localTn ctorNames) ->
            case Map.lookup localTn iface.types of
              Just fqn | modKeyFast fqn == tk ->
                let ownerKey = modKeyFast (Array.slice 0 (Array.length fqn - 1) fqn)
                in
                  if Array.null ctorNames then Just []
                  else
                    let
                      sigs =
                        Array.mapMaybe
                          (\cn ->
                            case Map.lookup cn iface.ctors of
                              Just ci ->
                                Just
                                  { key: qualKey ownerKey ci.ctorName
                                  , display: cn
                                  , arity: Array.length ci.fieldNames
                                  }
                              Nothing ->
                                findCtorByTypeAndName imKey tk cn iface.ctors
                          )
                          ctorNames
                    in
                      if Array.length sigs == Array.length ctorNames then Just sigs
                      else Nothing
              _ -> Nothing
          )
          (Map.toUnfoldable iface.typeCtors :: Array (Tuple String (Array String)))
    in
      case fromTypeCtors of
        Just sigs -> Just sigs
        Nothing -> findProductCtor imKey tk iface.ctors

type LookupSigs = String -> Maybe (Array CtorSig)

makeLookup :: CheckCtx -> CtorCache -> LookupSigs
makeLookup ctx cache = case ctx.prebuilt of
  Just env -> \tk -> Map.lookup tk env
  Nothing -> \tk ->
    case Map.lookup tk ctx.localEnv of
      Just sigs -> Just sigs
      Nothing -> case Map.lookup tk cache of
        Just m -> m
        Nothing -> Nothing

ensurePatCtors :: CheckCtx -> CtorCache -> Pat -> CtorCache
ensurePatCtors ctx cache = case _ of
  PCtor tk _ _ args ->
    foldl (ensurePatCtors ctx) (ensureCtorKey ctx cache tk) args
  PArr elems -> foldl (ensurePatCtors ctx) cache elems
  PRec fs -> foldl (\c (Tuple _ p) -> ensurePatCtors ctx c p) cache fs
  _ -> cache

ensureRowCtors :: CheckCtx -> CtorCache -> Array Pat -> CtorCache
ensureRowCtors ctx = foldl (ensurePatCtors ctx)

ensureScrCtors :: CheckCtx -> CtorCache -> Array (Maybe CoreFnType) -> CtorCache
ensureScrCtors ctx =
  foldl
    (\c mTy -> case mTy of
      Just (CFAdt fqn _) -> ensureCtorKey ctx c (modKeyFast fqn)
      _ -> c
    )

qualKey :: String -> Qualified String -> String
qualKey fallbackMod (Qualified mMod ident) = case mMod of
  Nothing -> if fallbackMod == "" then ident else fallbackMod <> "." <> ident
  Just mn -> modKeyFast mn <> "." <> ident

qualIdent :: Qualified String -> String
qualIdent (Qualified _ ident) = ident

hasPartialInType :: Maybe CoreFnType -> Boolean
hasPartialInType = case _ of
  Nothing -> false
  Just ty -> tyHasPartial ty

tyHasPartial :: CoreFnType -> Boolean
tyHasPartial = case _ of
  CFForAll _ body -> tyHasPartial body
  CFConstrainedType cs body ->
    Array.any (\(Tuple fqn _) -> isPartialFqn fqn) cs || tyHasPartial body
  CFFunc args ret ->
    Array.any isPartialArgTy args || tyHasPartial ret
  CFAdt fqn _ -> isPartialFqn fqn
  _ -> false

isPartialArgTy :: CoreFnType -> Boolean
isPartialArgTy = case _ of
  CFAdt fqn _ -> isPartialFqn fqn
  CFConstrainedType cs _ -> Array.any (\(Tuple fqn _) -> isPartialFqn fqn) cs
  _ -> false

isPartialFqn :: Array String -> Boolean
isPartialFqn fqn =
  fqn == [ "Prim", "Partial" ] || fqn == [ "Partial", "Partial" ]

isUnsafePartialExpr :: Expr -> Boolean
isUnsafePartialExpr = case _ of
  Var _ (Qualified (Just [ "Partial", "Unsafe" ]) "unsafePartial") -> true
  Var _ (Qualified (Just [ "Partial", "Unsafe" ]) "unsafePartialBecause") -> true
  TypeApp _ e _ -> isUnsafePartialExpr e
  _ -> false

checkBind :: CheckCtx -> Boolean -> CheckSt -> Bind -> CheckSt
checkBind ctx hasPartial st = case _ of
  NonRec ann _ expr ->
    if ctx.onlyPartial && st.hasError then st
    else
      let p = hasPartial || hasPartialInType ann.typ
      in checkExpr ctx p st expr
  Rec bs ->
    foldl
      (\a b ->
        if ctx.onlyPartial && a.hasError then a
        else
          let p = hasPartial || hasPartialInType b.ann.typ
          in checkExpr ctx p a b.expr
      )
      st
      bs

checkExpr :: CheckCtx -> Boolean -> CheckSt -> Expr -> CheckSt
checkExpr ctx hasPartial st =
  if ctx.onlyPartial && (hasPartial || st.hasError) then
    \_ -> st
  else
    case _ of
      Literal _ lit -> case lit of
        ArrayLiteral xs -> foldl (checkExpr ctx hasPartial) st xs
        ObjectLiteral fs -> foldl (\a (Tuple _ v) -> checkExpr ctx hasPartial a v) st fs
        _ -> st
      Constructor _ _ _ _ -> st
      Var _ _ -> st
      Accessor _ _ e -> checkExpr ctx hasPartial st e
      ObjectUpdate _ e _ updates ->
        let a1 = checkExpr ctx hasPartial st e
        in foldl (\a (Tuple _ v) -> checkExpr ctx hasPartial a v) a1 updates
      Abs ann _ body ->
        let p = hasPartial || hasPartialInType ann.typ
        in checkExpr ctx p st body
      App _ fn arg ->
        case fn of
          Var _ (Qualified (Just [ "Partial", "Unsafe" ]) "unsafePartial") ->
            checkExpr ctx true st arg
          Var _ (Qualified (Just [ "Partial", "Unsafe" ]) "unsafePartialBecause") ->
            checkExpr ctx true st arg
          TypeApp _ inner _ | isUnsafePartialExpr inner ->
            checkExpr ctx true st arg
          App _ inner _ | isUnsafePartialExpr inner ->
            let a1 = checkExpr ctx hasPartial st fn
            in checkExpr ctx true a1 arg
          _ ->
            let a1 = checkExpr ctx hasPartial st fn
            in checkExpr ctx hasPartial a1 arg
      TypeApp _ e _ -> checkExpr ctx hasPartial st e
      Let _ binds body ->
        case unwrapPgFailChain ctx st.ctorCache binds body of
          Just unwrapped ->
            let
              st0 = st { ctorCache = unwrapped.cache }
              a1 = foldl (checkExpr ctx hasPartial) st0 unwrapped.scrs
              a2 = checkCaseRows ctx hasPartial unwrapped.caseAnn unwrapped.scrs unwrapped.rows a1
            in
              foldl (\a r -> checkAltBodies ctx hasPartial a r.alt) a2 unwrapped.rows
          Nothing ->
            let a1 = foldl (checkBind ctx hasPartial) st binds
            in checkExpr ctx hasPartial a1 body
      Case ann scrs alts ->
        let
          a1 = foldl (checkExpr ctx hasPartial) st scrs
          rows = map (\alt -> { alt, unconditional: altIsUnconditional alt }) alts
          a2 = checkCaseRows ctx hasPartial ann scrs rows a1
        in
          foldl (checkAltBodies ctx hasPartial) a2 alts

isPgFailName :: String -> Boolean
isPgFailName n = SCU.take 8 n == "$pgfail_"

isSyntheticFallthroughName :: String -> Boolean
isSyntheticFallthroughName n = SCU.take 8 n == "$pgfail_" || SCU.take 8 n == "$pgnext_"

isPgFailCall :: Maybe String -> Expr -> Boolean
isPgFailCall mTarget = case _ of
  App _ fn _ -> isPgFailVar mTarget fn
  _ -> false
  where
  isPgFailVar mt = case _ of
    Var _ (Qualified Nothing name) -> case mt of
      Just t -> name == t
      Nothing -> isSyntheticFallthroughName name
    TypeApp _ e _ -> isPgFailVar mt e
    _ -> false

isSyntheticPgFailFallback :: CaseAlternative -> Boolean
isSyntheticPgFailFallback (CaseAlternative binders rhs) =
  case rhs of
    Right e ->
      Array.all isWildBinder binders && isPgFailCall Nothing e
    Left _ -> false
  where
  isWildBinder = case _ of
    NullBinder _ -> true
    VarBinder _ _ -> true
    _ -> false

unwrapPgFailChain
  :: CheckCtx
  -> CtorCache
  -> Array Bind
  -> Expr
  -> Maybe { caseAnn :: Ann, scrs :: Array Expr, rows :: Array { alt :: CaseAlternative, unconditional :: Boolean }, cache :: CtorCache }
unwrapPgFailChain ctx cache0 binds body = case binds, body of
  [ NonRec _ failName (Abs _ _ failBody) ], Case caseAnn scrs outerAlts | isPgFailName failName ->
    case Array.unsnoc outerAlts of
      Just { init: outerInit, last: lastAlt } | isFallthroughTo failName lastAlt ->
        let
          Tuple outerRows cache1 =
            foldl
              (\(Tuple acc c) alt ->
                if not (altIsUnconditional alt) then
                  Tuple (pushBuf acc { alt, unconditional: false }) c
                else
                  let Tuple reaches c' = altCanReachPgFail ctx c failName alt
                  in Tuple (pushBuf acc { alt, unconditional: not reaches }) c'
              )
              (Tuple emptyBuf cache0)
              outerInit
          mTail = extractTailRows cache1 failBody
        in
          map (\tr -> { caseAnn, scrs, rows: finishBuf outerRows <> tr.rows, cache: tr.cache }) mTail
      _ -> Nothing
  _, _ -> Nothing
  where
  isFallthroughTo target (CaseAlternative binders rhs) = case rhs of
    Right e -> isPgFailCall (Just target) e && Array.all isWild binders
    Left _ -> false

  isWild = case _ of
    NullBinder _ -> true
    VarBinder _ _ -> true
    _ -> false

  extractTailRows c = case _ of
    Case _ _ alts ->
      Just { rows: map (\alt -> { alt, unconditional: altIsUnconditional alt }) alts, cache: c }
    Let _ innerBinds innerBody ->
      map (\u -> { rows: u.rows, cache: u.cache }) (unwrapPgFailChain ctx c innerBinds innerBody)
    _ -> Nothing

altCanReachPgFail :: CheckCtx -> CtorCache -> String -> CaseAlternative -> Tuple Boolean CtorCache
altCanReachPgFail ctx cache0 failName (CaseAlternative _ rhs) = case rhs of
  Right e -> exprCanReachPgFail ctx cache0 failName e
  Left gs ->
    foldl
      (\(Tuple hit c) (Tuple g e) ->
        if hit then Tuple true c
        else
          let Tuple h1 c1 = exprCanReachPgFail ctx c failName g
          in if h1 then Tuple true c1 else exprCanReachPgFail ctx c1 failName e
      )
      (Tuple false cache0)
      gs

exprCanReachPgFail :: CheckCtx -> CtorCache -> String -> Expr -> Tuple Boolean CtorCache
exprCanReachPgFail ctx cache0 failName = go cache0
  where
  goAny c xs =
    foldl
      (\(Tuple hit c1) e -> if hit then Tuple true c1 else go c1 e)
      (Tuple false c)
      xs

  go c = case _ of
    Var _ (Qualified Nothing n) -> Tuple (n == failName) c
    TypeApp _ e _ -> go c e
    Accessor _ _ e -> go c e
    Abs _ _ b -> go c b
    App _ f x ->
      let Tuple h1 c1 = go c f
      in if h1 then Tuple true c1 else go c1 x
    ObjectUpdate _ e _ upds ->
      let Tuple h1 c1 = go c e
      in if h1 then Tuple true c1
      else foldl (\(Tuple h c2) (Tuple _ v) -> if h then Tuple true c2 else go c2 v) (Tuple false c1) upds
    Literal _ lit -> case lit of
      ArrayLiteral xs -> goAny c xs
      ObjectLiteral fs ->
        foldl (\(Tuple h c2) (Tuple _ v) -> if h then Tuple true c2 else go c2 v) (Tuple false c) fs
      _ -> Tuple false c
    Let _ bs b ->
      let
        Tuple h1 c1 = foldl (\(Tuple h c2) bd -> if h then Tuple true c2 else goBind c2 bd) (Tuple false c) bs
      in if h1 then Tuple true c1 else go c1 b
    Case _ scrs alts ->
      let Tuple h1 c1 = goAny c scrs
      in if h1 then Tuple true c1
      else case alts of
        [ CaseAlternative bs (Right body), CaseAlternative _ (Right fall) ] | isPgFailCall (Just failName) fall ->
          let
            patRow = map (simplifyBinder ctx.modKey) bs
            c2 = ensureRowCtors ctx c1 patRow
            lookupSig = makeLookup ctx c2
            wildRow = map (\_ -> PWild) bs
            irrefutable = not (isUseful lookupSig 128 [ patRow ] wildRow)
          in
            if irrefutable then go c2 body else Tuple true c2
        _ ->
          foldl
            (\(Tuple h c2) alt -> if h then Tuple true c2 else altCanReachPgFail ctx c2 failName alt)
            (Tuple false c1)
            alts
    _ -> Tuple false c

  goBind c = case _ of
    NonRec _ _ e -> go c e
    Rec bs ->
      foldl (\(Tuple h c2) b -> if h then Tuple true c2 else go c2 b.expr) (Tuple false c) bs

checkAltBodies :: CheckCtx -> Boolean -> CheckSt -> CaseAlternative -> CheckSt
checkAltBodies ctx hasPartial st (CaseAlternative _ rhs) =
  if ctx.onlyPartial && st.hasError then st
  else case rhs of
    Right e -> checkExpr ctx hasPartial st e
    Left guards ->
      foldl (\a (Tuple g e) -> checkExpr ctx hasPartial (checkExpr ctx hasPartial a g) e) st guards

isAlwaysTrueGuard :: Expr -> Boolean
isAlwaysTrueGuard = case _ of
  Literal _ (BooleanLiteral true) -> true
  Var _ (Qualified (Just [ "Data", "Boolean" ]) "otherwise") -> true
  Var _ (Qualified (Just [ "Prelude" ]) "otherwise") -> true
  TypeApp _ e _ -> isAlwaysTrueGuard e
  _ -> false

altIsUnconditional :: CaseAlternative -> Boolean
altIsUnconditional (CaseAlternative _ rhs) = case rhs of
  Right _ -> true
  Left guards -> Array.any (\(Tuple g _) -> isAlwaysTrueGuard g) guards

altSpan :: SourceSpan -> CaseAlternative -> SourceSpan
altSpan fallback (CaseAlternative binders _) =
  case Array.head binders of
    Just b ->
      let sp = binderSpan b
      in if sp.start.line > 0 then sp else fallback
    Nothing -> fallback

binderSpan :: Binder -> SourceSpan
binderSpan = case _ of
  NullBinder ann -> ann.sourceSpan
  VarBinder ann _ -> ann.sourceSpan
  LiteralBinder ann _ -> ann.sourceSpan
  ConstructorBinder ann _ _ _ -> ann.sourceSpan
  NamedBinder ann _ _ -> ann.sourceSpan

exprType :: Expr -> Maybe CoreFnType
exprType = case _ of
  Var ann _ -> ann.typ
  Literal ann _ -> ann.typ
  Constructor ann _ _ _ -> ann.typ
  Accessor ann _ _ -> ann.typ
  ObjectUpdate ann _ _ _ -> ann.typ
  Abs ann _ _ -> ann.typ
  App ann _ _ -> ann.typ
  TypeApp ann _ _ -> ann.typ
  Case ann _ _ -> ann.typ
  Let ann _ _ -> ann.typ

isWildPat :: Pat -> Boolean
isWildPat = case _ of
  PWild -> true
  _ -> false

col0HeadKey :: Pat -> Maybe String
col0HeadKey = case _ of
  PCtor _ ck _ _ -> Just ("c:" <> ck)
  PLit lk _ -> Just ("l:" <> lk)
  PBool true -> Just "b:t"
  PBool false -> Just "b:f"
  _ -> Nothing

checkCaseRows
  :: CheckCtx
  -> Boolean
  -> Ann
  -> Array Expr
  -> Array { alt :: CaseAlternative, unconditional :: Boolean }
  -> CheckSt
  -> CheckSt
checkCaseRows ctx hasPartial caseAnn scrs rows st0 =
  let
    nCols = Array.length scrs

    step s item =
      let
        alt@(CaseAlternative binders _) = item.alt
        row = map (simplifyBinder ctx.modKey) binders
        validLen = Array.length row == nCols

        runExactUseful cur r =
          let
            mat = finishBuf cur.matBuf
            c' = foldl (ensureRowCtors ctx) (ensureRowCtors ctx cur.cache r) mat
            ls = makeLookup ctx c'
          in
            Tuple (not (isUseful ls 512 mat r)) c'

        Tuple redundant c1 =
          if ctx.onlyPartial || not validLen || isSyntheticPgFailFallback alt then
            Tuple false s.cache
          else if s.rowCount == 0 then
            Tuple false s.cache
          else if s.coveredAll then
            Tuple true s.cache
          else
            -- O(1) disjoint head-constructor/literal/bool fast path (sound for any nCols >= 1!)
            case (case Array.head row of
              Just p0 -> col0HeadKey p0
              Nothing -> Nothing) of
              Just hk | not s.hasCol0Wild && not (Set.member hk s.seenCol0Heads) ->
                Tuple false s.cache
              _ ->
                -- O(1) flat single-column fast path for PWild or repeated flat ctor/bool
                if nCols == 1 && s.flatSingle then
                  case Array.head row of
                    Just (PCtor _ ck _ args) | Array.all isWildPat args && Set.member ck s.flatCtors ->
                      Tuple true s.cache
                    Just (PBool b) | (if b then s.hasBoolT else s.hasBoolF) ->
                      Tuple true s.cache
                    Just PWild ->
                      case s.flatCtorType of
                        Just tk ->
                          let
                            c' = ensureCtorKey ctx s.cache tk
                            ls = makeLookup ctx c'
                          in
                            case ls tk of
                              Just sigs -> Tuple (s.flatCtorCount >= Array.length sigs) c'
                              Nothing -> Tuple false c'
                        Nothing ->
                          if s.hasBoolT && s.hasBoolF then Tuple true s.cache
                          else Tuple false s.cache
                    _ ->
                      runExactUseful s row
                else
                  runExactUseful s row

        warns1 =
          if redundant then
            pushBuf s.warnings
              (mkWarningAt "RedundantPattern" ctx.modKey ctx.filePath (altSpan caseAnn.sourceSpan alt)
                "A case branch is redundant and can never be reached.")
          else
            s.warnings
      in
        if item.unconditional && validLen then
          let
            allW = Array.all isWildPat row
            col0 = Array.head row
            hasW0 = s.hasCol0Wild || case col0 of
              Just PWild -> true
              _ -> false
            heads1 = case (case col0 of
              Just p0 -> col0HeadKey p0
              Nothing -> Nothing) of
              Just hk -> if Set.member hk s.seenCol0Heads then s.seenCol0Heads else Set.insert hk s.seenCol0Heads
              Nothing -> s.seenCol0Heads
            flatUpdate =
              if nCols == 1 && s.flatSingle then
                case col0 of
                  Just (PCtor tk ck _ args) | Array.all isWildPat args ->
                    case s.flatCtorType of
                      Nothing ->
                        if s.hasBoolT || s.hasBoolF then
                          { flatSingle: false, flatCtorType: Nothing, flatCtors: s.flatCtors, flatCtorCount: s.flatCtorCount, hasBoolT: s.hasBoolT, hasBoolF: s.hasBoolF }
                        else
                          { flatSingle: true, flatCtorType: Just tk, flatCtors: Set.singleton ck, flatCtorCount: 1, hasBoolT: false, hasBoolF: false }
                      Just tk0 | tk0 == tk ->
                        if Set.member ck s.flatCtors then
                          { flatSingle: true, flatCtorType: s.flatCtorType, flatCtors: s.flatCtors, flatCtorCount: s.flatCtorCount, hasBoolT: false, hasBoolF: false }
                        else
                          { flatSingle: true, flatCtorType: s.flatCtorType, flatCtors: Set.insert ck s.flatCtors, flatCtorCount: s.flatCtorCount + 1, hasBoolT: false, hasBoolF: false }
                      _ ->
                        { flatSingle: false, flatCtorType: Nothing, flatCtors: s.flatCtors, flatCtorCount: s.flatCtorCount, hasBoolT: s.hasBoolT, hasBoolF: s.hasBoolF }
                  Just (PBool b) ->
                    case s.flatCtorType of
                      Nothing ->
                        { flatSingle: true, flatCtorType: Nothing, flatCtors: s.flatCtors, flatCtorCount: s.flatCtorCount, hasBoolT: s.hasBoolT || b, hasBoolF: s.hasBoolF || not b }
                      Just _ ->
                        { flatSingle: false, flatCtorType: Nothing, flatCtors: s.flatCtors, flatCtorCount: s.flatCtorCount, hasBoolT: s.hasBoolT, hasBoolF: s.hasBoolF }
                  Just PWild ->
                    { flatSingle: true, flatCtorType: s.flatCtorType, flatCtors: s.flatCtors, flatCtorCount: s.flatCtorCount, hasBoolT: s.hasBoolT, hasBoolF: s.hasBoolF }
                  _ ->
                    { flatSingle: false, flatCtorType: Nothing, flatCtors: s.flatCtors, flatCtorCount: s.flatCtorCount, hasBoolT: s.hasBoolT, hasBoolF: s.hasBoolF }
              else
                { flatSingle: false, flatCtorType: Nothing, flatCtors: s.flatCtors, flatCtorCount: s.flatCtorCount, hasBoolT: s.hasBoolT, hasBoolF: s.hasBoolF }
          in
            { matBuf: pushBuf s.matBuf row
            , rowCount: s.rowCount + 1
            , coveredAll: s.coveredAll || allW
            , hasCol0Wild: hasW0
            , seenCol0Heads: heads1
            , flatSingle: flatUpdate.flatSingle
            , flatCtorType: flatUpdate.flatCtorType
            , flatCtors: flatUpdate.flatCtors
            , flatCtorCount: flatUpdate.flatCtorCount
            , hasBoolT: flatUpdate.hasBoolT
            , hasBoolF: flatUpdate.hasBoolF
            , warnings: warns1
            , cache: c1
            }
        else
          s { warnings = warns1, cache = c1 }

    initScan =
      { matBuf: emptyBuf
      , rowCount: 0
      , coveredAll: false
      , hasCol0Wild: false
      , seenCol0Heads: Set.empty
      , flatSingle: nCols == 1
      , flatCtorType: Nothing
      , flatCtors: Set.empty
      , flatCtorCount: 0
      , hasBoolT: false
      , hasBoolF: false
      , warnings: st0.warnings
      , cache: st0.ctorCache
      }

    scanned = foldl step initScan rows
    st1 = st0 { warnings = scanned.warnings, ctorCache = scanned.cache }
  in
    if hasPartial || nCols == 0 || scanned.coveredAll then
      st1
    else
      -- O(1) flat single-column exhaustivity fast path
      let
        Tuple fastExhaustive cFast =
          if nCols == 1 && scanned.flatSingle then
            if scanned.hasBoolT && scanned.hasBoolF then
              Tuple true scanned.cache
            else case scanned.flatCtorType of
              Just tk ->
                let
                  c' = ensureCtorKey ctx scanned.cache tk
                  ls = makeLookup ctx c'
                in
                  case ls tk of
                    Just sigs -> Tuple (scanned.flatCtorCount >= Array.length sigs) c'
                    Nothing -> Tuple false c'
              Nothing -> Tuple false scanned.cache
          else
            Tuple false scanned.cache
      in
        if fastExhaustive then
          st1 { ctorCache = cFast }
        else
          let
            mat = finishBuf scanned.matBuf
            scrTys = map exprType scrs
            c2 = ensureScrCtors ctx (foldl (ensureRowCtors ctx) cFast mat) scrTys
            ls = makeLookup ctx c2
            st2 = st1 { ctorCache = c2 }
          in
            case findMissing ls 512 mat scrTys of
              Nothing -> st2
              Just witness ->
                if ctx.onlyPartial then
                  st2 { hasError = true }
                else
                  let
                    patStr = Pure.joinStrings " " (map formatPat witness)
                    msg =
                      "A case expression could not be determined to cover all inputs.\n"
                        <> "The following additional cases are required to cover all inputs:\n\n  "
                        <> patStr
                        <> "\n\nAlternatively, add a Partial constraint to the type of the enclosing value."
                    err = mkErrorAt "PartialCase" ctx.modKey ctx.filePath caseAnn.sourceSpan msg
                  in
                    st2 { errors = pushBuf st2.errors err, hasError = true }

simplifyBinder :: String -> Binder -> Pat
simplifyBinder modKey = case _ of
  NullBinder _ -> PWild
  VarBinder _ _ -> PWild
  NamedBinder _ _ inner -> simplifyBinder modKey inner
  ConstructorBinder _ typeName ctorName bs ->
    PCtor (qualKey modKey typeName) (qualKey modKey ctorName) (qualIdent ctorName) (map (simplifyBinder modKey) bs)
  LiteralBinder _ lit -> case lit of
    BooleanLiteral b -> PBool b
    IntLiteral n -> PLit ("int:" <> show n) (show n)
    NumberLiteral x -> PLit ("num:" <> show x) (show x)
    CharLiteral c -> PLit ("char:" <> show (Char.toCharCode c)) ("'" <> show (Char.toCharCode c) <> "'")
    StringLiteral s -> PLit ("str:" <> s) ("\"" <> Pure.escapeJsonString s <> "\"")
    ArrayLiteral bs -> PArr (map (simplifyBinder modKey) bs)
    ObjectLiteral fs -> PRec (map (\(Tuple k b) -> Tuple k (simplifyBinder modKey b)) fs)

--------------------------------------------------------------------------------
-- Maranget usefulness (`isUseful`) & counterexample synthesis (`findMissing`)
--------------------------------------------------------------------------------

type Matrix = Array (Array Pat)

data ColKind
  = CKNone
  | CKBool
  | CKCtor String (Array CtorSig)
  | CKRec (Array String)
  | CKOpen

classifyCol :: LookupSigs -> Matrix -> Maybe CoreFnType -> ColKind
classifyCol lookupSig matrix mScrTy =
  let
    firstHeads = Array.mapMaybe Array.head matrix
    fromRows =
      foldl
        (\cur p -> case cur of
          CKNone -> case p of
            PWild -> CKNone
            PBool _ -> CKBool
            PCtor tk _ _ _ ->
              case lookupSig tk of
                Just sigs -> CKCtor tk sigs
                Nothing -> CKOpen
            PRec fs -> CKRec (map (\(Tuple k _) -> k) fs)
            PLit _ _ -> CKOpen
            PArr _ -> CKOpen
          CKRec ks -> case p of
            PRec fs -> CKRec (mergeKeys ks (map (\(Tuple k _) -> k) fs))
            _ -> cur
          _ -> cur
        )
        CKNone
        firstHeads
  in
    case fromRows of
      CKNone ->
        case mScrTy of
          Just CFBoolean -> CKBool
          Just (CFAdt fqn _) ->
            let tk = modKeyFast fqn
            in case lookupSig tk of
              Just sigs -> CKCtor tk sigs
              Nothing -> CKOpen
          _ -> CKNone
      other -> other

mergeKeys :: Array String -> Array String -> Array String
mergeKeys a b =
  foldl (\acc k -> if Array.elem k acc then acc else Array.snoc acc k) a b

-- | Is pattern vector `q` useful (i.e. matches at least one value not matched by `matrix`)?
isUseful :: LookupSigs -> Int -> Matrix -> Array Pat -> Boolean
isUseful lookupSig fuel matrix q =
  if fuel <= 0 then true
  else if Array.null matrix then true
  else
    case Array.uncons q of
      Nothing -> false
      Just { head: q0, tail: qRest } ->
        case q0 of
          PBool b ->
            isUseful lookupSig (fuel - 1) (specializeBool b matrix) qRest
          PCtor _ ck _ args ->
            isUseful lookupSig (fuel - 1) (specializeCtor ck (Array.length args) matrix) (args <> qRest)
          PLit lk _ ->
            isUseful lookupSig (fuel - 1) (specializeLit lk matrix) qRest
          PArr elems ->
            isUseful lookupSig (fuel - 1) (specializeArr (Array.length elems) matrix) (elems <> qRest)
          PRec fs ->
            let
              keys = collectRecKeys matrix (map (\(Tuple k _) -> k) fs)
              rowFields = extractRecRow keys fs
            in
              isUseful lookupSig (fuel - 1) (specializeRec keys matrix) (rowFields <> qRest)
          PWild ->
            case classifyCol lookupSig matrix Nothing of
              CKBool ->
                if hasBool true matrix && hasBool false matrix then
                  isUseful lookupSig (fuel - 1) (specializeBool true matrix) qRest
                    || isUseful lookupSig (fuel - 1) (specializeBool false matrix) qRest
                else
                  isUseful lookupSig (fuel - 1) (defaultMatrix matrix) qRest
              CKCtor _ sigs ->
                if Array.null sigs then
                  false
                else if allCtorsPresent sigs matrix then
                  Array.any
                    (\sig ->
                      let wildArgs = Array.replicate sig.arity PWild
                      in isUseful lookupSig (fuel - 1) (specializeCtor sig.key sig.arity matrix) (wildArgs <> qRest)
                    )
                    sigs
                else
                  isUseful lookupSig (fuel - 1) (defaultMatrix matrix) qRest
              CKRec keys ->
                let wildFields = Array.replicate (Array.length keys) PWild
                in isUseful lookupSig (fuel - 1) (specializeRec keys matrix) (wildFields <> qRest)
              _ ->
                isUseful lookupSig (fuel - 1) (defaultMatrix matrix) qRest

-- | Synthesize a counterexample pattern vector not matched by `matrix`, or `Nothing` if exhaustive.
findMissing :: LookupSigs -> Int -> Matrix -> Array (Maybe CoreFnType) -> Maybe (Array Pat)
findMissing lookupSig fuel matrix scrTys =
  if fuel <= 0 then Nothing
  else
    let n = Array.length scrTys
    in
      if n == 0 then
        if Array.null matrix then Just [] else Nothing
      else if Array.null matrix then
        if anyUninhabited lookupSig scrTys then Nothing
        else Just (Array.replicate n PWild)
      else
        let
          mTy0 = case Array.head scrTys of
            Just m -> m
            Nothing -> Nothing
          restTys = Array.drop 1 scrTys
        in
          case classifyCol lookupSig matrix mTy0 of
            CKBool ->
              if hasBool true matrix && hasBool false matrix then
                case findMissing lookupSig (fuel - 1) (specializeBool true matrix) restTys of
                  Just rest -> Just (Array.cons (PBool true) rest)
                  Nothing ->
                    case findMissing lookupSig (fuel - 1) (specializeBool false matrix) restTys of
                      Just rest -> Just (Array.cons (PBool false) rest)
                      Nothing -> Nothing
              else
                case findMissing lookupSig (fuel - 1) (defaultMatrix matrix) restTys of
                  Nothing -> Nothing
                  Just rest ->
                    let missingB = if not (hasBool true matrix) then true else false
                    in Just (Array.cons (PBool missingB) rest)

            CKCtor tk sigs ->
              if Array.null sigs then
                Nothing
              else if allCtorsPresent sigs matrix then
                findFirstMissingCtor lookupSig (fuel - 1) tk matrix restTys sigs 0
              else
                case findMissing lookupSig (fuel - 1) (defaultMatrix matrix) restTys of
                  Nothing -> Nothing
                  Just rest ->
                    let
                      present = presentCtorKeys matrix
                      missingSig = Array.find (\s -> not (Set.member s.key present)) sigs
                    in
                      case missingSig of
                        Just s ->
                          Just (Array.cons (PCtor tk s.key s.display (Array.replicate s.arity PWild)) rest)
                        Nothing ->
                          Just (Array.cons PWild rest)

            CKRec keys ->
              let
                subTys = Array.replicate (Array.length keys) Nothing <> restTys
              in
                case findMissing lookupSig (fuel - 1) (specializeRec keys matrix) subTys of
                  Nothing -> Nothing
                  Just res ->
                    let
                      kLen = Array.length keys
                      fieldPats = Array.zipWith Tuple keys (Array.take kLen res)
                      tailPats = Array.drop kLen res
                    in
                      Just (Array.cons (PRec fieldPats) tailPats)

            _ ->
              case findMissing lookupSig (fuel - 1) (defaultMatrix matrix) restTys of
                Nothing -> Nothing
                Just rest -> Just (Array.cons PWild rest)

findFirstMissingCtor
  :: LookupSigs
  -> Int
  -> String
  -> Matrix
  -> Array (Maybe CoreFnType)
  -> Array CtorSig
  -> Int
  -> Maybe (Array Pat)
findFirstMissingCtor lookupSig fuel tk matrix restTys sigs idx =
  case Array.index sigs idx of
    Nothing -> Nothing
    Just sig ->
      let
        subTys = Array.replicate sig.arity Nothing <> restTys
      in
        case findMissing lookupSig fuel (specializeCtor sig.key sig.arity matrix) subTys of
          Just res ->
            let
              ctorArgs = Array.take sig.arity res
              tailPats = Array.drop sig.arity res
            in
              Just (Array.cons (PCtor tk sig.key sig.display ctorArgs) tailPats)
          Nothing ->
            findFirstMissingCtor lookupSig fuel tk matrix restTys sigs (idx + 1)

anyUninhabited :: LookupSigs -> Array (Maybe CoreFnType) -> Boolean
anyUninhabited lookupSig =
  Array.any
    (\mTy -> case mTy of
      Just (CFAdt fqn _) ->
        case lookupSig (modKeyFast fqn) of
          Just sigs -> Array.null sigs
          Nothing -> false
      _ -> false
    )

hasBool :: Boolean -> Matrix -> Boolean
hasBool b =
  Array.any
    (\row -> case Array.head row of
      Just (PBool b') -> b == b'
      _ -> false
    )

presentCtorKeys :: Matrix -> Set String
presentCtorKeys =
  foldl
    (\s row -> case Array.head row of
      Just (PCtor _ ck _ _) -> Set.insert ck s
      _ -> s
    )
    Set.empty

allCtorsPresent :: Array CtorSig -> Matrix -> Boolean
allCtorsPresent sigs matrix =
  let present = presentCtorKeys matrix
  in Array.all (\s -> Set.member s.key present) sigs

collectRecKeys :: Matrix -> Array String -> Array String
collectRecKeys matrix initKeys =
  foldl
    (\acc row -> case Array.head row of
      Just (PRec fs) -> mergeKeys acc (map (\(Tuple k _) -> k) fs)
      _ -> acc
    )
    initKeys
    matrix

extractRecRow :: Array String -> Array (Tuple String Pat) -> Array Pat
extractRecRow keys fs =
  map
    (\k -> case Array.find (\(Tuple fk _) -> fk == k) fs of
      Just (Tuple _ p) -> p
      Nothing -> PWild
    )
    keys

specializeBool :: Boolean -> Matrix -> Matrix
specializeBool b =
  Array.mapMaybe
    (\row -> case Array.uncons row of
      Nothing -> Nothing
      Just { head: p0, tail } -> case p0 of
        PBool b' | b == b' -> Just tail
        PWild -> Just tail
        _ -> Nothing
    )

specializeCtor :: String -> Int -> Matrix -> Matrix
specializeCtor ck arity =
  Array.mapMaybe
    (\row -> case Array.uncons row of
      Nothing -> Nothing
      Just { head: p0, tail } -> case p0 of
        PCtor _ ck' _ args | ck == ck' ->
          if Array.length args == arity then Just (args <> tail)
          else Just (Array.replicate arity PWild <> tail)
        PWild -> Just (Array.replicate arity PWild <> tail)
        _ -> Nothing
    )

specializeLit :: String -> Matrix -> Matrix
specializeLit lk =
  Array.mapMaybe
    (\row -> case Array.uncons row of
      Nothing -> Nothing
      Just { head: p0, tail } -> case p0 of
        PLit lk' _ | lk == lk' -> Just tail
        PWild -> Just tail
        _ -> Nothing
    )

specializeArr :: Int -> Matrix -> Matrix
specializeArr len =
  Array.mapMaybe
    (\row -> case Array.uncons row of
      Nothing -> Nothing
      Just { head: p0, tail } -> case p0 of
        PArr elems | Array.length elems == len -> Just (elems <> tail)
        PWild -> Just (Array.replicate len PWild <> tail)
        _ -> Nothing
    )

specializeRec :: Array String -> Matrix -> Matrix
specializeRec keys =
  Array.mapMaybe
    (\row -> case Array.uncons row of
      Nothing -> Nothing
      Just { head: p0, tail } -> case p0 of
        PRec fs -> Just (extractRecRow keys fs <> tail)
        PWild -> Just (Array.replicate (Array.length keys) PWild <> tail)
        _ -> Nothing
    )

defaultMatrix :: Matrix -> Matrix
defaultMatrix =
  Array.mapMaybe
    (\row -> case Array.uncons row of
      Nothing -> Nothing
      Just { head: p0, tail } -> case p0 of
        PWild -> Just tail
        _ -> Nothing
    )

formatPat :: Pat -> String
formatPat = case _ of
  PWild -> "_"
  PBool true -> "true"
  PBool false -> "false"
  PLit _ disp -> disp
  PCtor _ _ disp args ->
    if Array.null args then disp
    else "(" <> disp <> " " <> Pure.joinStrings " " (map formatPat args) <> ")"
  PArr elems ->
    "[" <> Pure.joinStrings ", " (map formatPat elems) <> "]"
  PRec fs ->
    "{ " <> Pure.joinStrings ", " (map (\(Tuple k p) -> k <> ": " <> formatPat p) fs) <> " }"
