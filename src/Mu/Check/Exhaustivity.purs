module Mu.Check.Exhaustivity
  ( CtorEnv
  , CtorSig
  , ExhaustivityResult
  , buildCtorEnv
  , checkModuleExhaustivity
  , exprHasPartialCase
  ) where

import Prelude

import Data.Array as Array
import Data.Char as Char
import Data.Either (Either(..))
import Data.Foldable (foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set as Set
import Data.String.CodeUnits as SCU
import Data.Tuple (Tuple(..))
import Mu.CoreFn.Types (Ann, Bind(..), Binder(..), CaseAlternative(..), ConstructorType(..), CoreFnType(..), DataDecl, Expr(..), Literal(..), ModuleName, Qualified(..), SourceSpan)
import Mu.Diagnostic (Diagnostic, mkErrorAt, mkWarningAt)
import Mu.Pure as Pure
import Mu.Module.Interface (CtorInfo, ModuleInterface)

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

data Pat
  = PWild
  | PCtor String String String (Array Pat) -- typeKey, ctorKey, display, args
  | PBool Boolean
  | PLit String String -- litKey, display
  | PArr (Array Pat)
  | PRec (Array (Tuple String Pat))

-- | Maranget pattern-matching exhaustivity & redundancy checker on typed CoreFn declarations.
checkModuleExhaustivity
  :: ModuleName
  -> String
  -> Array ModuleName
  -> Array DataDecl
  -> Map String CtorInfo
  -> Map String ModuleInterface
  -> Array Bind
  -> ExhaustivityResult
checkModuleExhaustivity modName filePath importedMods localDataDecls localCtors ifaces decls =
  let
    scan = scanDeclsForCases decls
  in
    if not scan.hasCase then
      { errors: [], warnings: [] }
    else
      let
        modKey = modKeyFast modName
        neededMods =
          foldl (\s mn -> let k = modKeyFast mn in if Set.member k s then s else Set.insert k s) scan.ctorMods importedMods
        relevantIfaces =
          Array.mapMaybe (\mk -> Map.lookup mk ifaces) (Array.fromFoldable neededMods)
        ctorEnv = buildCtorEnv modName localDataDecls localCtors relevantIfaces
        ctx = { modKey, filePath, ctorEnv }
      in
        foldl (checkBind ctx false) { errors: [], warnings: [] } decls

exprHasPartialCase :: CtorEnv -> Expr -> Boolean
exprHasPartialCase ctorEnv expr =
  let
    ctx = { modKey: "", filePath: "", ctorEnv }
    res = checkExpr ctx false { errors: [], warnings: [] } expr
  in
    not (Array.null res.errors)

modKeyFast :: ModuleName -> String
modKeyFast = case _ of
  [ a ] -> a
  [ a, b ] -> a <> "." <> b
  [ a, b, c ] -> a <> "." <> b <> "." <> c
  xs -> Pure.joinStrings "." xs

scanDeclsForCases :: Array Bind -> { hasCase :: Boolean, ctorMods :: Set.Set String }
scanDeclsForCases = foldl scanBind { hasCase: false, ctorMods: Set.empty }
  where
  scanBind acc = case _ of
    NonRec _ _ e -> scanExpr acc e
    Rec bs -> foldl (\a b -> scanExpr a b.expr) acc bs

  scanExpr acc = case _ of
    Case _ scs alts ->
      let
        acc1 = foldl scanExpr (acc { hasCase = true }) scs
      in
        foldl scanAlt acc1 alts
    Abs _ _ b -> scanExpr acc b
    App _ f x -> scanExpr (scanExpr acc f) x
    TypeApp _ e _ -> scanExpr acc e
    Accessor _ _ e -> scanExpr acc e
    ObjectUpdate _ e _ upds ->
      foldl (\a (Tuple _ v) -> scanExpr a v) (scanExpr acc e) upds
    Let _ bs b -> scanExpr (foldl scanBind acc bs) b
    Literal _ lit -> case lit of
      ArrayLiteral xs -> foldl scanExpr acc xs
      ObjectLiteral kvs -> foldl (\a (Tuple _ v) -> scanExpr a v) acc kvs
      _ -> acc
    _ -> acc

  scanAlt acc (CaseAlternative bs res) =
    let
      acc1 = foldl scanBinder acc bs
    in
      case res of
        Right e -> scanExpr acc1 e
        Left gs -> foldl (\a (Tuple g e) -> scanExpr (scanExpr a g) e) acc1 gs

  scanBinder acc = case _ of
    ConstructorBinder _ (Qualified mTn _) (Qualified mCn _) bs ->
      let
        addMod s = case _ of
          Just mn ->
            let k = modKeyFast mn
            in if Set.member k s then s else Set.insert k s
          Nothing -> s
        s2 = addMod (addMod acc.ctorMods mTn) mCn
      in
        foldl scanBinder (acc { ctorMods = s2 }) bs
    NamedBinder _ _ b -> scanBinder acc b
    LiteralBinder _ lit -> case lit of
      ArrayLiteral xs -> foldl scanBinder acc xs
      ObjectLiteral kvs -> foldl (\a (Tuple _ v) -> scanBinder a v) acc kvs
      _ -> acc
    _ -> acc

type CheckCtx =
  { modKey :: String
  , filePath :: String
  , ctorEnv :: CtorEnv
  }

buildCtorEnv :: ModuleName -> Array DataDecl -> Map String CtorInfo -> Array ModuleInterface -> CtorEnv
buildCtorEnv modName localDataDecls localCtors relevantIfaces =
  let
    modKey = Pure.joinStrings "." modName
    -- 1. Imported module interfaces (authoritative `typeCtors` + `ctors`, plus single-ctor ProductType/newtypes)
    env0 =
      foldl
        (\acc iface ->
          let imKey = Pure.joinStrings "." iface.moduleName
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
            imKey = Pure.joinStrings "." iface.moduleName
            -- Group ctors by their defining type key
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
                      tk = Pure.joinStrings "." fqn
                      ownerMod = Array.slice 0 (Array.length fqn - 1) fqn
                      ownerKey = Pure.joinStrings "." ownerMod
                    in
                      -- Only insert full signature when all listed constructors are known (or 0-ctor Void)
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

    -- 2. Local newtypes / ProductType ctors (newtypes are omitted from coreDataDecls)
    env2 =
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
        env1
        (Array.fromFoldable (Map.values localCtors))

    -- 3. Local dataDecls override/populate current module ADTs (including 0-ctor Void)
    env3 =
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
        env2
        localDataDecls
  in
    env3

qualKey :: String -> Qualified String -> String
qualKey fallbackMod (Qualified mMod ident) = case mMod of
  Nothing -> if fallbackMod == "" then ident else fallbackMod <> "." <> ident
  Just mn -> Pure.joinStrings "." mn <> "." <> ident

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
  TypeApp _ e _ -> isUnsafePartialExpr e
  Var _ (Qualified (Just [ "Partial", "Unsafe" ]) "unsafePartial") -> true
  Var _ (Qualified (Just [ "Partial", "Unsafe" ]) "unsafePartialBecause") -> true
  _ -> false

checkBind :: CheckCtx -> Boolean -> ExhaustivityResult -> Bind -> ExhaustivityResult
checkBind ctx hasPartial acc = case _ of
  NonRec ann _ expr ->
    let p = hasPartial || hasPartialInType ann.typ
    in checkExpr ctx p acc expr
  Rec bs ->
    foldl
      (\a b ->
        let p = hasPartial || hasPartialInType b.ann.typ
        in checkExpr ctx p a b.expr
      )
      acc
      bs

checkExpr :: CheckCtx -> Boolean -> ExhaustivityResult -> Expr -> ExhaustivityResult
checkExpr ctx hasPartial acc = case _ of
  Literal _ lit -> case lit of
    ArrayLiteral xs -> foldl (checkExpr ctx hasPartial) acc xs
    ObjectLiteral fs -> foldl (\a (Tuple _ v) -> checkExpr ctx hasPartial a v) acc fs
    _ -> acc
  Constructor _ _ _ _ -> acc
  Var _ _ -> acc
  Accessor _ _ e -> checkExpr ctx hasPartial acc e
  ObjectUpdate _ e _ updates ->
    let a1 = checkExpr ctx hasPartial acc e
    in foldl (\a (Tuple _ v) -> checkExpr ctx hasPartial a v) a1 updates
  Abs ann _ body ->
    let p = hasPartial || hasPartialInType ann.typ
    in checkExpr ctx p acc body
  App _ fn arg ->
    if isUnsafePartialExpr fn then
      checkExpr ctx true acc arg
    else
      -- Also catch 2-arg `unsafePartialBecause "reason" (\_ -> ...)`
      case fn of
        App _ inner _ | isUnsafePartialExpr inner ->
          let a1 = checkExpr ctx hasPartial acc fn
          in checkExpr ctx true a1 arg
        _ ->
          let a1 = checkExpr ctx hasPartial acc fn
          in checkExpr ctx hasPartial a1 arg
  TypeApp _ e _ -> checkExpr ctx hasPartial acc e
  Let _ binds body ->
    case unwrapPgFailChain ctx binds body of
      Just unwrapped ->
        let
          a1 = foldl (checkExpr ctx hasPartial) acc unwrapped.scrs
          a2 = checkCaseRows ctx hasPartial unwrapped.caseAnn unwrapped.scrs unwrapped.rows a1
        in
          foldl (\a r -> checkAltBodies ctx hasPartial a r.alt) a2 unwrapped.rows
      Nothing ->
        let a1 = foldl (checkBind ctx hasPartial) acc binds
        in checkExpr ctx hasPartial a1 body
  Case ann scrs alts ->
    let
      a1 = foldl (checkExpr ctx hasPartial) acc scrs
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

-- | Unwrap a pattern-guard `$pgfail_N` chain produced by `Parser.desugarParsedCase` back into
-- | a single logical `Case` matrix so earlier covered branches aren't falsely reported missing
-- | inside `$pgfail_N`, and irrefutable pattern guards (`BackendAnalysis { args } <- ...`) stay
-- | recognized as unconditional.
unwrapPgFailChain
  :: CheckCtx
  -> Array Bind
  -> Expr
  -> Maybe { caseAnn :: Ann, scrs :: Array Expr, rows :: Array { alt :: CaseAlternative, unconditional :: Boolean } }
unwrapPgFailChain ctx binds body = case binds, body of
  [ NonRec _ failName (Abs _ _ failBody) ], Case caseAnn scrs outerAlts | isPgFailName failName ->
    case Array.unsnoc outerAlts of
      Just { init: outerInit, last: lastAlt } | isFallthroughTo failName lastAlt ->
        let
          outerRows =
            map
              (\alt ->
                { alt
                , unconditional: altIsUnconditional alt && not (altCanReachPgFail ctx failName alt)
                }
              )
              outerInit
          tailRows = extractTailRows failBody
        in
          map (\tr -> { caseAnn, scrs, rows: outerRows <> tr }) tailRows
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

  extractTailRows = case _ of
    Case _ _ alts ->
      Just (map (\alt -> { alt, unconditional: altIsUnconditional alt }) alts)
    Let _ innerBinds innerBody ->
      map (\u -> u.rows) (unwrapPgFailChain ctx innerBinds innerBody)
    _ -> Nothing

altCanReachPgFail :: CheckCtx -> String -> CaseAlternative -> Boolean
altCanReachPgFail ctx failName (CaseAlternative _ rhs) = case rhs of
  Right e -> exprCanReachPgFail ctx failName e
  Left gs -> Array.any (\(Tuple g e) -> exprCanReachPgFail ctx failName g || exprCanReachPgFail ctx failName e) gs

exprCanReachPgFail :: CheckCtx -> String -> Expr -> Boolean
exprCanReachPgFail ctx failName = go
  where
  go = case _ of
    Var _ (Qualified Nothing n) -> n == failName
    TypeApp _ e _ -> go e
    Accessor _ _ e -> go e
    Abs _ _ b -> go b
    App _ f x -> go f || go x
    ObjectUpdate _ e _ upds -> go e || Array.any (\(Tuple _ v) -> go v) upds
    Literal _ lit -> case lit of
      ArrayLiteral xs -> Array.any go xs
      ObjectLiteral fs -> Array.any (\(Tuple _ v) -> go v) fs
      _ -> false
    Let _ bs b ->
      Array.any goBind bs || go b
    Case _ scrs alts ->
      if Array.any go scrs then true
      else case alts of
        [ CaseAlternative bs (Right body), CaseAlternative _ (Right fall) ] | isPgFailCall (Just failName) fall ->
          let
            patRow = map (simplifyBinder ctx.modKey) bs
            wildRow = map (\_ -> PWild) bs
            irrefutable = not (isUseful ctx.ctorEnv 128 [ patRow ] wildRow)
          in
            if irrefutable then go body else true
        _ ->
          Array.any (altCanReachPgFail ctx failName) alts
    _ -> false

  goBind = case _ of
    NonRec _ _ e -> go e
    Rec bs -> Array.any (\b -> go b.expr) bs

checkAltBodies :: CheckCtx -> Boolean -> ExhaustivityResult -> CaseAlternative -> ExhaustivityResult
checkAltBodies ctx hasPartial acc (CaseAlternative _ rhs) = case rhs of
  Right e -> checkExpr ctx hasPartial acc e
  Left guards ->
    foldl (\a (Tuple g e) -> checkExpr ctx hasPartial (checkExpr ctx hasPartial a g) e) acc guards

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

checkCaseRows
  :: CheckCtx
  -> Boolean
  -> Ann
  -> Array Expr
  -> Array { alt :: CaseAlternative, unconditional :: Boolean }
  -> ExhaustivityResult
  -> ExhaustivityResult
checkCaseRows ctx hasPartial caseAnn scrs rows acc0 =
  let
    nCols = Array.length scrs
    scrTys = map exprType scrs

    -- 1. Check each alternative sequentially for redundancy against prior unconditional rows,
    --    and accumulate the unconditional coverage matrix.
    step st item =
      let
        alt@(CaseAlternative binders _) = item.alt
        row = map (simplifyBinder ctx.modKey) binders
        redundant =
          if Array.length row /= nCols || isSyntheticPgFailFallback alt then false
          else not (isUseful ctx.ctorEnv 512 st.matrix row)
        warns1 =
          if redundant then
            Array.snoc st.warnings
              (mkWarningAt "RedundantPattern" ctx.modKey ctx.filePath (altSpan caseAnn.sourceSpan alt)
                "A case branch is redundant and can never be reached.")
          else
            st.warnings
        matrix1 =
          if item.unconditional && Array.length row == nCols then
            Array.snoc st.matrix row
          else
            st.matrix
      in
        { matrix: matrix1, warnings: warns1 }

    scanned = foldl step { matrix: [], warnings: acc0.warnings } rows
    acc1 = acc0 { warnings = scanned.warnings }
  in
    if hasPartial || nCols == 0 then
      acc1
    else
      -- 2. Check exhaustivity: try to synthesize a counterexample not covered by `scanned.matrix`
      case findMissing ctx.ctorEnv 512 scanned.matrix scrTys of
        Nothing -> acc1
        Just witness ->
          let
            patStr = Pure.joinStrings " " (map formatPat witness)
            msg =
              "A case expression could not be determined to cover all inputs.\n"
                <> "The following additional cases are required to cover all inputs:\n\n  "
                <> patStr
                <> "\n\nAlternatively, add a Partial constraint to the type of the enclosing value."
            err = mkErrorAt "PartialCase" ctx.modKey ctx.filePath caseAnn.sourceSpan msg
          in
            acc1 { errors = Array.snoc acc1.errors err }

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

classifyCol :: CtorEnv -> Matrix -> Maybe CoreFnType -> ColKind
classifyCol ctorEnv matrix mScrTy =
  let
    firstHeads = Array.mapMaybe Array.head matrix
    fromRows =
      foldl
        (\cur p -> case cur of
          CKNone -> case p of
            PWild -> CKNone
            PBool _ -> CKBool
            PCtor tk _ _ _ ->
              case Map.lookup tk ctorEnv of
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
            let tk = Pure.joinStrings "." fqn
            in case Map.lookup tk ctorEnv of
              Just sigs -> CKCtor tk sigs
              Nothing -> CKOpen
          _ -> CKNone
      other -> other

mergeKeys :: Array String -> Array String -> Array String
mergeKeys a b =
  foldl (\acc k -> if Array.elem k acc then acc else Array.snoc acc k) a b

-- | Is pattern vector `q` useful (i.e. matches at least one value not matched by `matrix`)?
isUseful :: CtorEnv -> Int -> Matrix -> Array Pat -> Boolean
isUseful ctorEnv fuel matrix q =
  if fuel <= 0 then true
  else if Array.null matrix then true
  else
    case Array.uncons q of
      Nothing -> false
      Just { head: q0, tail: qRest } ->
        case q0 of
          PBool b ->
            isUseful ctorEnv (fuel - 1) (specializeBool b matrix) qRest
          PCtor _ ck _ args ->
            isUseful ctorEnv (fuel - 1) (specializeCtor ck (Array.length args) matrix) (args <> qRest)
          PLit lk _ ->
            isUseful ctorEnv (fuel - 1) (specializeLit lk matrix) qRest
          PArr elems ->
            isUseful ctorEnv (fuel - 1) (specializeArr (Array.length elems) matrix) (elems <> qRest)
          PRec fs ->
            let
              keys = collectRecKeys matrix (map (\(Tuple k _) -> k) fs)
              rowFields = extractRecRow keys fs
            in
              isUseful ctorEnv (fuel - 1) (specializeRec keys matrix) (rowFields <> qRest)
          PWild ->
            case classifyCol ctorEnv matrix Nothing of
              CKBool ->
                if hasBool true matrix && hasBool false matrix then
                  isUseful ctorEnv (fuel - 1) (specializeBool true matrix) qRest
                    || isUseful ctorEnv (fuel - 1) (specializeBool false matrix) qRest
                else
                  isUseful ctorEnv (fuel - 1) (defaultMatrix matrix) qRest
              CKCtor _ sigs ->
                if Array.null sigs then
                  false
                else if allCtorsPresent sigs matrix then
                  Array.any
                    (\sig ->
                      let wildArgs = Array.replicate sig.arity PWild
                      in isUseful ctorEnv (fuel - 1) (specializeCtor sig.key sig.arity matrix) (wildArgs <> qRest)
                    )
                    sigs
                else
                  isUseful ctorEnv (fuel - 1) (defaultMatrix matrix) qRest
              CKRec keys ->
                let wildFields = Array.replicate (Array.length keys) PWild
                in isUseful ctorEnv (fuel - 1) (specializeRec keys matrix) (wildFields <> qRest)
              _ ->
                isUseful ctorEnv (fuel - 1) (defaultMatrix matrix) qRest

-- | Synthesize a counterexample pattern vector not matched by `matrix`, or `Nothing` if exhaustive.
findMissing :: CtorEnv -> Int -> Matrix -> Array (Maybe CoreFnType) -> Maybe (Array Pat)
findMissing ctorEnv fuel matrix scrTys =
  if fuel <= 0 then Nothing
  else
    let n = Array.length scrTys
    in
      if n == 0 then
        if Array.null matrix then Just [] else Nothing
      else if Array.null matrix then
        -- Empty matrix: check if any scrutinee is uninhabited (0-ctor ADT like `Void`)
        if anyUninhabited ctorEnv scrTys then Nothing
        else Just (Array.replicate n PWild)
      else
        let
          mTy0 = case Array.head scrTys of
            Just m -> m
            Nothing -> Nothing
          restTys = Array.drop 1 scrTys
        in
          case classifyCol ctorEnv matrix mTy0 of
            CKBool ->
              if hasBool true matrix && hasBool false matrix then
                case findMissing ctorEnv (fuel - 1) (specializeBool true matrix) restTys of
                  Just rest -> Just (Array.cons (PBool true) rest)
                  Nothing ->
                    case findMissing ctorEnv (fuel - 1) (specializeBool false matrix) restTys of
                      Just rest -> Just (Array.cons (PBool false) rest)
                      Nothing -> Nothing
              else
                case findMissing ctorEnv (fuel - 1) (defaultMatrix matrix) restTys of
                  Nothing -> Nothing
                  Just rest ->
                    let missingB = if not (hasBool true matrix) then true else false
                    in Just (Array.cons (PBool missingB) rest)

            CKCtor tk sigs ->
              if Array.null sigs then
                -- Uninhabited type (e.g. `data Void`): 0 cases required!
                Nothing
              else if allCtorsPresent sigs matrix then
                findFirstMissingCtor ctorEnv (fuel - 1) tk matrix restTys sigs 0
              else
                case findMissing ctorEnv (fuel - 1) (defaultMatrix matrix) restTys of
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
                case findMissing ctorEnv (fuel - 1) (specializeRec keys matrix) subTys of
                  Nothing -> Nothing
                  Just res ->
                    let
                      kLen = Array.length keys
                      fieldPats = Array.zipWith Tuple keys (Array.take kLen res)
                      tailPats = Array.drop kLen res
                    in
                      Just (Array.cons (PRec fieldPats) tailPats)

            _ ->
              case findMissing ctorEnv (fuel - 1) (defaultMatrix matrix) restTys of
                Nothing -> Nothing
                Just rest -> Just (Array.cons PWild rest)

findFirstMissingCtor
  :: CtorEnv
  -> Int
  -> String
  -> Matrix
  -> Array (Maybe CoreFnType)
  -> Array CtorSig
  -> Int
  -> Maybe (Array Pat)
findFirstMissingCtor ctorEnv fuel tk matrix restTys sigs idx =
  case Array.index sigs idx of
    Nothing -> Nothing
    Just sig ->
      let
        subTys = Array.replicate sig.arity Nothing <> restTys
      in
        case findMissing ctorEnv fuel (specializeCtor sig.key sig.arity matrix) subTys of
          Just res ->
            let
              ctorArgs = Array.take sig.arity res
              tailPats = Array.drop sig.arity res
            in
              Just (Array.cons (PCtor tk sig.key sig.display ctorArgs) tailPats)
          Nothing ->
            findFirstMissingCtor ctorEnv fuel tk matrix restTys sigs (idx + 1)

anyUninhabited :: CtorEnv -> Array (Maybe CoreFnType) -> Boolean
anyUninhabited ctorEnv =
  Array.any
    (\mTy -> case mTy of
      Just (CFAdt fqn _) ->
        case Map.lookup (Pure.joinStrings "." fqn) ctorEnv of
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

presentCtorKeys :: Matrix -> Set.Set String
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
