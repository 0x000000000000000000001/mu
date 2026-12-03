module Mu.Check
  ( checkModule
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl, foldr)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Mu.Check.SCC (SCC(..), computeSCCs, freeVarsExpr)
import Mu.CoreFn.Types (Ann, Bind(..), Binder(..), CaseAlternative(..), ConstructorType(..), DataConstructor, DataDecl, Expr(..), Literal(..), Meta(..), Module, ModuleName, Qualified(..), SourceSpan, emptyAnn, typedAnn)
import Mu.Syntax.Ast (CaseBranch, DataCtorDecl, Decl(..), LetBinding, SurfaceBinder(..), SurfaceExpr(..), SurfaceModule, TypeExpr(..))
import Mu.Type.Types (Scheme, Subst, Ty(..), applySubst, freeMetas, monoScheme, schemeToCoreFn, substRigid, tyToCoreFn)
import Mu.Type.Unify (UnifyState, emptyUnifyState, freshMeta, freshName, generalize, instantiate, unify)

-- | Intermediate typed AST carrying internal inference `Ty` and pending `TypeApp`s.
type TAnn =
  { span :: SourceSpan
  , ty :: Ty
  , meta :: Maybe Meta
  }

data TExpr
  = TVar TAnn (Qualified String)
  | TInstVar TAnn (Qualified String) Scheme (Array Ty)
  | TLiteral TAnn (Literal TExpr)
  | TAccessor TAnn String TExpr
  | TAbs TAnn String TExpr
  | TAppExpr TAnn TExpr TExpr
  | TCase TAnn (Array TExpr) (Array TCaseAlt)
  | TLet TAnn (Array TBind) TExpr

data TBind
  = TNonRec TAnn (Maybe Scheme) (Map Int String) String TExpr
  | TRec (Array { ann :: TAnn, scheme :: Maybe Scheme, metaNames :: Map Int String, ident :: String, expr :: TExpr })

data TBinder
  = TNullBinder TAnn
  | TLiteralBinder TAnn (Literal TBinder)
  | TVarBinder TAnn String
  | TConstructorBinder TAnn (Qualified String) (Qualified String) (Array TBinder)
  | TNamedBinder TAnn String TBinder

data TCaseAlt = TCaseAlt (Array TBinder) TExpr

-- | Static module environments.
type TypeSynInfo =
  { vars :: Array String
  , body :: TypeExpr
  }

type CtorInfo =
  { typeName :: Qualified String
  , ctorName :: Qualified String
  , ctorType :: ConstructorType
  , fieldNames :: Array String
  , typeVars :: Array String
  , fieldTypes :: Array Ty
  , resultType :: Ty
  , scheme :: Scheme
  }

type VarBinding =
  { scheme :: Scheme
  , qualified :: Qualified String
  , meta :: Maybe Meta
  }

type CheckCtx =
  { modName :: ModuleName
  , syns :: Map String TypeSynInfo
  , ctors :: Map String CtorInfo
  , env :: Map String VarBinding
  }

type ValueDeclInfo =
  { span :: SourceSpan
  , name :: String
  , params :: Array SurfaceBinder
  , body :: SurfaceExpr
  , whereBinds :: Array LetBinding
  }

-- | Milestone-1 typechecker and `tcorefn` lowerer:
-- | - Type synonyms & ADTs (`dataDecls` + `Constructor` bindings)
-- | - Hindley-Milner inference + row polymorphism + rigid `forall` checking
-- | - Tarjan SCC binding groups (`Rec` / `NonRec`) for top-level & `let`/`where`
-- | - TAST v3 `TypeApp` nodes at every polymorphic instantiation site
checkModule :: String -> SurfaceModule -> Either String Module
checkModule modulePath surf = do
  -- Pass 1: collect type synonyms, ADTs, foreign imports, and explicit type signatures.
  let
    synMap = foldl collectTypeSyn Map.empty surf.decls
    dataDeclsRaw = Array.mapMaybe extractData surf.decls
    foreignDeclsRaw = Array.mapMaybe extractForeign surf.decls
    sigRawMap = foldl collectSig Map.empty surf.decls
    valueDeclsRaw = Array.mapMaybe extractValue surf.decls

  -- Process ADTs -> CoreFn DataDecls, constructor Bind decls, and CtorInfo env
  adtResults <- traverseEither (lowerDataDecl surf.name synMap) dataDeclsRaw
  let
    coreDataDecls :: Array DataDecl
    coreDataDecls = map (\r -> r.dataDecl) adtResults

    ctorBinds :: Array Bind
    ctorBinds = Array.concatMap (\r -> r.ctorBinds) adtResults

    ctorInfos :: Array CtorInfo
    ctorInfos = Array.concatMap (\r -> r.ctorInfos) adtResults

    ctorExports :: Array String
    ctorExports = map (\c -> qualifiedIdent c.ctorName) ctorInfos

    ctorMap :: Map String CtorInfo
    ctorMap = foldl (\m c -> Map.insert (qualifiedIdent c.ctorName) c m) Map.empty ctorInfos

  -- Process foreign imports
  foreignEntries <- traverseEither (lowerForeign surf.name synMap) foreignDeclsRaw

  -- Lower explicit top-level type signatures into Schemes
  sigSchemes <- lowerSigMap surf.name synMap sigRawMap

  -- Build initial environment (foreign imports + constructors; value decls added per SCC)
  let
    envForeign = foldl (insertForeignBinding surf.name) Map.empty foreignEntries
    envWithCtors = foldl insertCtorBinding envForeign ctorInfos
    -- Pre-populate explicitly-signed value decls so forward references across SCCs work
    envInitial =
      foldl
        (\e (Tuple name scheme) ->
          Map.insert name
            { scheme
            , qualified: Qualified (Just surf.name) name
            , meta: Nothing
            }
            e
        )
        envWithCtors
        (Map.toUnfoldable sigSchemes :: Array (Tuple String Scheme))

    baseCtx :: CheckCtx
    baseCtx =
      { modName: surf.name
      , syns: synMap
      , ctors: ctorMap
      , env: envInitial
      }

  -- Pass 2: compute topological SCCs for top-level value declarations
  let
    valMap :: Map String ValueDeclInfo
    valMap = foldl (\m v -> Map.insert v.name v m) Map.empty valueDeclsRaw

    depNodes = map (\v -> { name: v.name, deps: freeVarsValueDecl v }) valueDeclsRaw
    sccs = computeSCCs depNodes

  -- Pass 3: typecheck each SCC, generalize, zonk, and emit `tcorefn` Binds
  Tuple valueBinds _ <- checkTopSCCs baseCtx sigSchemes valMap sccs

  let
    allDecls = ctorBinds <> valueBinds
    exports =
      ctorExports
        <> map (\f -> f.name) foreignEntries
        <> map (\v -> v.name) valueDeclsRaw
    imports =
      [ Tuple (emptyAnn surf.span) [ "Prim" ] ]
        <> map (\imp -> Tuple (emptyAnn imp.span) imp.moduleName) surf.imports

  Right
    { sourceSpan: surf.span
    , moduleName: surf.name
    , modulePath
    , imports
    , exports
    , reExports: []
    , foreigns: map (\f -> Tuple f.ann f.name) foreignEntries
    , decls: allDecls
    , dataDecls: coreDataDecls
    , classDecls: []
    , builtWith: "0.15.17"
    }

-- | Declaration extractors.

collectTypeSyn :: Map String TypeSynInfo -> Decl -> Map String TypeSynInfo
collectTypeSyn acc = case _ of
  DeclTypeSynonym _ name vars body -> Map.insert name { vars, body } acc
  _ -> acc

collectSig :: Map String TypeExpr -> Decl -> Map String TypeExpr
collectSig acc = case _ of
  DeclTypeSig _ name ty -> Map.insert name ty acc
  _ -> acc

extractData :: Decl -> Maybe { span :: SourceSpan, name :: String, vars :: Array String, ctors :: Array DataCtorDecl }
extractData = case _ of
  DeclData span name vars ctors -> Just { span, name, vars, ctors }
  _ -> Nothing

extractForeign :: Decl -> Maybe { span :: SourceSpan, name :: String, ty :: TypeExpr }
extractForeign = case _ of
  DeclForeignImport span name ty -> Just { span, name, ty }
  _ -> Nothing

extractValue :: Decl -> Maybe ValueDeclInfo
extractValue = case _ of
  DeclValue span name params body whereBinds ->
    Just { span, name, params, body, whereBinds }
  _ -> Nothing

-- | Lower `data T a b = C1 ... | C2 ...` into CoreFn DataDecl + Constructor Binds + CtorInfos.
lowerDataDecl
  :: ModuleName
  -> Map String TypeSynInfo
  -> { span :: SourceSpan, name :: String, vars :: Array String, ctors :: Array DataCtorDecl }
  -> Either String { dataDecl :: DataDecl, ctorBinds :: Array Bind, ctorInfos :: Array CtorInfo }
lowerDataDecl modName syns decl = do
  let
    ctorType = if Array.length decl.ctors == 1 then ProductType else SumType
    resTy = TAdt (Array.snoc modName decl.name) (map TRigid decl.vars)
    rigids = Set.fromFoldable decl.vars
  loweredCtors <- traverseEither (lowerOneCtor ctorType resTy rigids) decl.ctors
  let
    dataDecl :: DataDecl
    dataDecl =
      { name: decl.name
      , typeVars: decl.vars
      , constructors: map (\c -> c.coreCtor) loweredCtors
      }
  Right
    { dataDecl
    , ctorBinds: map (\c -> c.bind) loweredCtors
    , ctorInfos: map (\c -> c.info) loweredCtors
    }
  where
  lowerOneCtor
    :: ConstructorType
    -> Ty
    -> Set String
    -> DataCtorDecl
    -> Either String { coreCtor :: DataConstructor, bind :: Bind, info :: CtorInfo }
  lowerOneCtor ctorType resTy rigids ctor = do
    fieldTys <- traverseEither (lowerTypeExpr modName syns Set.empty rigids) ctor.fields
    let
      fieldNames = Array.mapWithIndex (\i _ -> "value" <> show i) fieldTys
      ctorTy = foldr TFunc resTy fieldTys
      scheme = { vars: decl.vars, ty: ctorTy }
      coreTy = schemeToCoreFn Map.empty Map.empty scheme
      coreFields = map (tyToCoreFn Map.empty Map.empty) fieldTys
      ann = typedAnn decl.span coreTy Nothing
      ctorBind = NonRec ann ctor.name (Constructor ann decl.name ctor.name fieldNames)
      info :: CtorInfo
      info =
        { typeName: Qualified (Just modName) decl.name
        , ctorName: Qualified (Just modName) ctor.name
        , ctorType
        , fieldNames
        , typeVars: decl.vars
        , fieldTypes: fieldTys
        , resultType: resTy
        , scheme
        }
      coreCtor :: DataConstructor
      coreCtor =
        { name: ctor.name
        , fields: coreFields
        }
    Right { coreCtor, bind: ctorBind, info }

lowerForeign
  :: ModuleName
  -> Map String TypeSynInfo
  -> { span :: SourceSpan, name :: String, ty :: TypeExpr }
  -> Either String { name :: String, scheme :: Scheme, ann :: Ann }
lowerForeign modName syns decl = do
  scheme <- lowerTypeToScheme modName syns decl.ty
  let coreTy = schemeToCoreFn Map.empty Map.empty scheme
  Right
    { name: decl.name
    , scheme
    , ann: typedAnn decl.span coreTy (Just IsForeign)
    }

lowerSigMap
  :: ModuleName
  -> Map String TypeSynInfo
  -> Map String TypeExpr
  -> Either String (Map String Scheme)
lowerSigMap modName syns sigRaw =
  foldl
    (\acc (Tuple name tyExpr) -> case acc of
      Left err -> Left err
      Right m -> do
        scheme <- lowerTypeToScheme modName syns tyExpr
        Right (Map.insert name scheme m)
    )
    (Right Map.empty)
    (Map.toUnfoldable sigRaw :: Array (Tuple String TypeExpr))

insertForeignBinding
  :: ModuleName
  -> Map String VarBinding
  -> { name :: String, scheme :: Scheme, ann :: Ann }
  -> Map String VarBinding
insertForeignBinding modName env f =
  Map.insert f.name
    { scheme: f.scheme
    , qualified: Qualified (Just modName) f.name
    , meta: Just IsForeign
    }
    env

insertCtorBinding :: Map String VarBinding -> CtorInfo -> Map String VarBinding
insertCtorBinding env c =
  Map.insert (qualifiedIdent c.ctorName)
    { scheme: c.scheme
    , qualified: c.ctorName
    , meta: Just (IsConstructor c.ctorType c.fieldNames)
    }
    env

freeVarsValueDecl :: ValueDeclInfo -> Set String
freeVarsValueDecl v =
  let
    wrapped = wrapDeclExpr v
  in
    freeVarsExpr Set.empty wrapped

wrapDeclExpr :: ValueDeclInfo -> SurfaceExpr
wrapDeclExpr v =
  let
    withWhere =
      if Array.null v.whereBinds then v.body
      else ExprLet v.span v.whereBinds v.body
  in
    if Array.null v.params then withWhere
    else ExprLam v.span v.params withWhere

-- | Top-level SCC checking loop.
checkTopSCCs
  :: CheckCtx
  -> Map String Scheme
  -> Map String ValueDeclInfo
  -> Array SCC
  -> Either String (Tuple (Array Bind) CheckCtx)
checkTopSCCs ctx0 sigSchemes valMap sccs =
  foldl step (Right (Tuple [] ctx0)) sccs
  where
  step acc scc = case acc of
    Left err -> Left err
    Right (Tuple binds ctx) -> do
      Tuple newBind ctx' <- checkOneTopSCC ctx sigSchemes valMap scc
      Right (Tuple (Array.snoc binds newBind) ctx')

checkOneTopSCC
  :: CheckCtx
  -> Map String Scheme
  -> Map String ValueDeclInfo
  -> SCC
  -> Either String (Tuple Bind CheckCtx)
checkOneTopSCC ctx sigSchemes valMap scc = do
  let
    names = case scc of
      Acyclic n -> [ n ]
      Cyclic ns -> ns
    isRec = case scc of
      Acyclic _ -> false
      Cyclic _ -> true
  decls <- traverseEither (\n -> case Map.lookup n valMap of
    Nothing -> Left ("internal error: missing decl " <> n)
    Just d -> Right d) names

  -- Allocate monomorphic metas for unannotated decls in this SCC
  let
    allocInit (Tuple { env, metas } st) d =
      case Map.lookup d.name sigSchemes of
        Just scheme ->
          let
            env' = Map.insert d.name
              { scheme
              , qualified: Qualified (Just ctx.modName) d.name
              , meta: Nothing
              }
              env
          in
            Tuple { env: env', metas } st
        Nothing ->
          case freshMeta st of
            Tuple m st' ->
              let
                env' = Map.insert d.name
                  { scheme: monoScheme m
                  , qualified: Qualified (Just ctx.modName) d.name
                  , meta: Nothing
                  }
                  env
              in
                Tuple { env: env', metas: Map.insert d.name m metas } st'

    Tuple { env: sccEnv, metas: sccMetas } st1 =
      foldl allocInit (Tuple { env: ctx.env, metas: Map.empty } emptyUnifyState) decls
    sccCtx = ctx { env = sccEnv }

  -- Typecheck each declaration in the SCC
  Tuple checkedItems st2 <- checkDeclGroup sccCtx sigSchemes sccMetas decls st1

  -- Generalize & zonk every declaration in the SCC
  let
    finalize (Tuple { env, coreItems } item) =
      case Map.lookup item.name sigSchemes of
        Just explicitScheme ->
          let
            coreTy = schemeToCoreFn st2.subst Map.empty explicitScheme
            coreExpr = zonkExpr st2.subst Map.empty item.expr
            ann = typedAnn item.span coreTy Nothing
            env' = Map.insert item.name
              { scheme: explicitScheme
              , qualified: Qualified (Just ctx.modName) item.name
              , meta: Nothing
              }
              env
          in
            Tuple { env: env', coreItems: Array.snoc coreItems { ann, ident: item.name, expr: coreExpr } } unit
        Nothing ->
          let
            gen = generalize Set.empty st2.subst item.ty
            coreTy = schemeToCoreFn st2.subst gen.metaNames gen.scheme
            coreExpr = zonkExpr st2.subst gen.metaNames item.expr
            ann = typedAnn item.span coreTy Nothing
            env' = Map.insert item.name
              { scheme: gen.scheme
              , qualified: Qualified (Just ctx.modName) item.name
              , meta: Nothing
              }
              env
          in
            Tuple { env: env', coreItems: Array.snoc coreItems { ann, ident: item.name, expr: coreExpr } } unit

    finalRes =
      foldl
        (\acc item -> case finalize (Tuple acc item) of Tuple acc' _ -> acc')
        { env: ctx.env, coreItems: [] }
        checkedItems

  let
    finalBind =
      if isRec then
        Rec finalRes.coreItems
      else
        case Array.head finalRes.coreItems of
          Just b -> NonRec b.ann b.ident b.expr
          Nothing -> Rec []

  Right (Tuple finalBind (ctx { env = finalRes.env }))

checkDeclGroup
  :: CheckCtx
  -> Map String Scheme
  -> Map String Ty
  -> Array ValueDeclInfo
  -> UnifyState
  -> Either String (Tuple (Array { name :: String, span :: SourceSpan, expr :: TExpr, ty :: Ty }) UnifyState)
checkDeclGroup ctx sigSchemes sccMetas decls st0 =
  foldl step (Right (Tuple [] st0)) decls
  where
  step acc d = case acc of
    Left err -> Left err
    Right (Tuple items st) -> do
      let surfaceExpr = wrapDeclExpr d
      Tuple3 checkedExpr inferredTy st' <-
        case Map.lookup d.name sigSchemes of
          Just scheme -> do
            Tuple3 e t st1 <- inferExpr ctx surfaceExpr st
            st2 <- unify d.span t scheme.ty st1
            Right (Tuple3 e scheme.ty st2)
          Nothing -> do
            Tuple3 e t st1 <- inferExpr ctx surfaceExpr st
            st2 <- case Map.lookup d.name sccMetas of
              Just m -> unify d.span m t st1
              Nothing -> Right st1
            Right (Tuple3 e t st2)
      Right (Tuple (Array.snoc items { name: d.name, span: d.span, expr: checkedExpr, ty: inferredTy }) st')

-- | Expression type inference (Hindley-Milner + Row Polymorphism + Local Let-Polymorphism).
inferExpr :: CheckCtx -> SurfaceExpr -> UnifyState -> Either String (Tuple3 TExpr Ty UnifyState)
inferExpr ctx expr st0 = case expr of
  ExprInt span n ->
    Right (Tuple3 (TLiteral { span, ty: TInt, meta: Nothing } (IntLiteral n)) TInt st0)
  ExprString span s ->
    Right (Tuple3 (TLiteral { span, ty: TString, meta: Nothing } (StringLiteral s)) TString st0)
  ExprChar span c ->
    Right (Tuple3 (TLiteral { span, ty: TChar, meta: Nothing } (CharLiteral c)) TChar st0)
  ExprBool span b ->
    Right (Tuple3 (TLiteral { span, ty: TBoolean, meta: Nothing } (BooleanLiteral b)) TBoolean st0)
  ExprArray span elems -> do
    let Tuple elemTy st1 = freshMeta st0
    Tuple coreElems st2 <- inferArrayElems ctx span elemTy elems st1
    let arrTy = TArray elemTy
    Right (Tuple3 (TLiteral { span, ty: arrTy, meta: Nothing } (ArrayLiteral coreElems)) arrTy st2)
  ExprRecord span fields -> do
    Tuple { coreFields, rowFields } st1 <- inferRecordFields ctx fields st0
    let recTy = TRecord (TRow rowFields Nothing)
    Right (Tuple3 (TLiteral { span, ty: recTy, meta: Nothing } (ObjectLiteral coreFields)) recTy st1)
  ExprAccess span recExpr field -> do
    Tuple3 recCore recTy st1 <- inferExpr ctx recExpr st0
    let
      Tuple fieldTy st2 = freshMeta st1
      Tuple tailTy st3 = freshMeta st2
      expectedRecTy = TRecord (TRow [ Tuple field fieldTy ] (Just tailTy))
    st4 <- unify span recTy expectedRecTy st3
    Right (Tuple3 (TAccessor { span, ty: fieldTy, meta: Nothing } field recCore) fieldTy st4)
  ExprVar span _ name ->
    case Map.lookup name ctx.env of
      Nothing -> Left (typeErr span ("unknown identifier: " <> name))
      Just info ->
        let
          Tuple inst st1 = instantiate info.scheme st0
          ann = { span, ty: inst.ty, meta: info.meta }
          node =
            if Array.null inst.typeArgs then TVar ann info.qualified
            else TInstVar ann info.qualified info.scheme inst.typeArgs
        in
          Right (Tuple3 node inst.ty st1)
  ExprCtor span _ name ->
    case Map.lookup name ctx.ctors of
      Nothing -> Left (typeErr span ("unknown constructor: " <> name))
      Just info ->
        let
          Tuple inst st1 = instantiate info.scheme st0
          meta = Just (IsConstructor info.ctorType info.fieldNames)
          ann = { span, ty: inst.ty, meta }
          -- Nullary constructors (e.g. `Nil`, `Nothing`) emit direct `Var` with instantiated type,
          -- matching `purs` `tcorefn`; polymorphic constructors with fields emit `TypeApp`.
          node =
            if Array.null inst.typeArgs || Array.null info.fieldNames then
              TVar ann info.ctorName
            else
              TInstVar ann info.ctorName info.scheme inst.typeArgs
        in
          Right (Tuple3 node inst.ty st1)
  ExprApp span fnExpr argExpr -> do
    Tuple3 fnCore fnTy st1 <- inferExpr ctx fnExpr st0
    Tuple3 argCore argTy st2 <- inferExpr ctx argExpr st1
    let Tuple retTy st3 = freshMeta st2
    st4 <- unify span fnTy (TFunc argTy retTy) st3
    Right (Tuple3 (TAppExpr { span, ty: retTy, meta: Nothing } fnCore argCore) retTy st4)
  ExprLam span params body ->
    inferLam ctx span params body st0
  ExprLet span binds body ->
    inferLet ctx span binds body st0
  ExprIf span cond thenE elseE -> do
    Tuple3 condCore condTy st1 <- inferExpr ctx cond st0
    st2 <- unify span condTy TBoolean st1
    Tuple3 thenCore thenTy st3 <- inferExpr ctx thenE st2
    Tuple3 elseCore elseTy st4 <- inferExpr ctx elseE st3
    st5 <- unify span thenTy elseTy st4
    let
      caseExpr = TCase { span, ty: thenTy, meta: Nothing } [ condCore ]
        [ TCaseAlt [ TLiteralBinder { span, ty: TBoolean, meta: Nothing } (BooleanLiteral true) ] thenCore
        , TCaseAlt [ TLiteralBinder { span, ty: TBoolean, meta: Nothing } (BooleanLiteral false) ] elseCore
        ]
    Right (Tuple3 caseExpr thenTy st5)
  ExprCase span scrutinees branches ->
    inferCase ctx span scrutinees branches st0

-- | Helper 3-tuple for clean threading without extra package dependencies.
data Tuple3 a b c = Tuple3 a b c

inferArrayElems
  :: CheckCtx
  -> SourceSpan
  -> Ty
  -> Array SurfaceExpr
  -> UnifyState
  -> Either String (Tuple (Array TExpr) UnifyState)
inferArrayElems ctx span elemTy elems st0 =
  foldl step (Right (Tuple [] st0)) elems
  where
  step acc e = case acc of
    Left err -> Left err
    Right (Tuple xs st) -> do
      Tuple3 ce ty st1 <- inferExpr ctx e st
      st2 <- unify span elemTy ty st1
      Right (Tuple (Array.snoc xs ce) st2)

inferRecordFields
  :: CheckCtx
  -> Array (Tuple String SurfaceExpr)
  -> UnifyState
  -> Either String (Tuple { coreFields :: Array (Tuple String TExpr), rowFields :: Array (Tuple String Ty) } UnifyState)
inferRecordFields ctx fields st0 =
  foldl step (Right (Tuple { coreFields: [], rowFields: [] } st0)) fields
  where
  step acc (Tuple label e) = case acc of
    Left err -> Left err
    Right (Tuple res st) -> do
      Tuple3 ce ty st1 <- inferExpr ctx e st
      Right
        (Tuple
          { coreFields: Array.snoc res.coreFields (Tuple label ce)
          , rowFields: Array.snoc res.rowFields (Tuple label ty)
          }
          st1
        )

inferLam
  :: CheckCtx
  -> SourceSpan
  -> Array SurfaceBinder
  -> SurfaceExpr
  -> UnifyState
  -> Either String (Tuple3 TExpr Ty UnifyState)
inferLam ctx span params body st0 =
  case Array.uncons params of
    Nothing -> inferExpr ctx body st0
    Just { head: pat, tail: rest } ->
      case pat of
        PatVar _ name -> do
          let
            Tuple paramTy st1 = freshMeta st0
            env' = Map.insert name { scheme: monoScheme paramTy, qualified: Qualified Nothing name, meta: Nothing } ctx.env
          Tuple3 bodyCore bodyTy st2 <- inferLam (ctx { env = env' }) span rest body st1
          let fnTy = TFunc paramTy bodyTy
          Right (Tuple3 (TAbs { span, ty: fnTy, meta: Nothing } name bodyCore) fnTy st2)
        PatWildcard _ -> do
          let
            Tuple paramTy st1 = freshMeta st0
            Tuple argName st2 = freshName "_unused" st1
          Tuple3 bodyCore bodyTy st3 <- inferLam ctx span rest body st2
          let fnTy = TFunc paramTy bodyTy
          Right (Tuple3 (TAbs { span, ty: fnTy, meta: Nothing } argName bodyCore) fnTy st3)
        _ -> do
          let
            Tuple paramTy st1 = freshMeta st0
            Tuple argName st2 = freshName "_arg" st1
          Tuple3 binderCore env' st3 <- checkBinder ctx pat paramTy ctx.env st2
          Tuple3 bodyCore bodyTy st4 <- inferLam (ctx { env = env' }) span rest body st3
          let
            fnTy = TFunc paramTy bodyTy
            scrutVar = TVar { span, ty: paramTy, meta: Nothing } (Qualified Nothing argName)
            caseBody = TCase { span, ty: bodyTy, meta: Nothing } [ scrutVar ] [ TCaseAlt [ binderCore ] bodyCore ]
          Right (Tuple3 (TAbs { span, ty: fnTy, meta: Nothing } argName caseBody) fnTy st4)

inferLet
  :: CheckCtx
  -> SourceSpan
  -> Array LetBinding
  -> SurfaceExpr
  -> UnifyState
  -> Either String (Tuple3 TExpr Ty UnifyState)
inferLet ctx span binds body st0 = do
  let
    bindMap = foldl (\m b -> Map.insert b.name b m) Map.empty binds
    depNodes = map (\b -> { name: b.name, deps: freeVarsExpr Set.empty (wrapLetBinding b) }) binds
    sccs = computeSCCs depNodes
  Tuple3 coreBinds ctx' st1 <- checkLocalSCCs ctx bindMap sccs st0
  Tuple3 bodyCore bodyTy st2 <- inferExpr ctx' body st1
  Right (Tuple3 (TLet { span, ty: bodyTy, meta: Nothing } coreBinds bodyCore) bodyTy st2)

wrapLetBinding :: LetBinding -> SurfaceExpr
wrapLetBinding b =
  if Array.null b.params then b.value
  else ExprLam b.span b.params b.value

checkLocalSCCs
  :: CheckCtx
  -> Map String LetBinding
  -> Array SCC
  -> UnifyState
  -> Either String (Tuple3 (Array TBind) CheckCtx UnifyState)
checkLocalSCCs ctx0 bindMap sccs st0 =
  foldl step (Right (Tuple3 [] ctx0 st0)) sccs
  where
  step acc scc = case acc of
    Left err -> Left err
    Right (Tuple3 tBinds ctx st) -> do
      Tuple3 newBind ctx' st' <- checkOneLocalSCC ctx bindMap scc st
      Right (Tuple3 (Array.snoc tBinds newBind) ctx' st')

checkOneLocalSCC
  :: CheckCtx
  -> Map String LetBinding
  -> SCC
  -> UnifyState
  -> Either String (Tuple3 TBind CheckCtx UnifyState)
checkOneLocalSCC ctx bindMap scc st0 = do
  let
    names = case scc of
      Acyclic n -> [ n ]
      Cyclic ns -> ns
    isRec = case scc of
      Acyclic _ -> false
      Cyclic _ -> true
  lbs <- traverseEither (\n -> case Map.lookup n bindMap of
    Nothing -> Left ("internal error: missing local binding " <> n)
    Just lb -> Right lb) names

  -- Lower optional local type signatures
  localSigs <- foldl
    (\acc lb -> case acc of
      Left err -> Left err
      Right m -> case lb.sig of
        Nothing -> Right m
        Just tyExpr -> do
          sc <- lowerTypeToScheme ctx.modName ctx.syns tyExpr
          Right (Map.insert lb.name sc m)
    )
    (Right Map.empty)
    lbs

  -- Allocate metas for unannotated bindings in this local SCC
  let
    allocLocal (Tuple { env, metas } st) lb =
      case Map.lookup lb.name localSigs of
        Just sc ->
          Tuple { env: Map.insert lb.name { scheme: sc, qualified: Qualified Nothing lb.name, meta: Nothing } env, metas } st
        Nothing ->
          case freshMeta st of
            Tuple m st' ->
              Tuple
                { env: Map.insert lb.name { scheme: monoScheme m, qualified: Qualified Nothing lb.name, meta: Nothing } env
                , metas: Map.insert lb.name m metas
                }
                st'
    Tuple { env: sccEnv, metas: sccMetas } st1 =
      foldl allocLocal (Tuple { env: ctx.env, metas: Map.empty } st0) lbs
    sccCtx = ctx { env = sccEnv }

  -- Infer each binding in the local SCC
  Tuple items st2 <- foldl
    (\acc lb -> case acc of
      Left err -> Left err
      Right (Tuple xs st) -> do
        Tuple3 ce ty stA <- inferExpr sccCtx (wrapLetBinding lb) st
        Tuple finalTy stB <- case Map.lookup lb.name localSigs of
          Just sc -> do
            stU <- unify lb.span ty sc.ty stA
            Right (Tuple sc.ty stU)
          Nothing ->
            case Map.lookup lb.name sccMetas of
              Just m -> do
                stU <- unify lb.span m ty stA
                Right (Tuple ty stU)
              Nothing -> Right (Tuple ty stA)
        Right (Tuple (Array.snoc xs { lb, expr: ce, ty: finalTy }) stB)
    )
    (Right (Tuple [] st1))
    lbs

  -- Let-generalization over metas not free in outer env
  let
    envMetas = collectEnvMetas st2.subst ctx.env
    genItems =
      map
        (\item ->
          case Map.lookup item.lb.name localSigs of
            Just explicitSc ->
              { item, scheme: explicitSc, metaNames: Map.empty }
            Nothing ->
              let g = generalize envMetas st2.subst item.ty
              in { item, scheme: g.scheme, metaNames: g.metaNames }
        )
        items
    outEnv =
      foldl
        (\e gi ->
          Map.insert gi.item.lb.name
            { scheme: gi.scheme
            , qualified: Qualified Nothing gi.item.lb.name
            , meta: Nothing
            }
            e
        )
        ctx.env
        genItems
    coreItems =
      map
        (\gi ->
          { ann: { span: gi.item.lb.span, ty: gi.item.ty, meta: Nothing }
          , scheme: Just gi.scheme
          , metaNames: gi.metaNames
          , ident: gi.item.lb.name
          , expr: gi.item.expr
          }
        )
        genItems
    tBind =
      if isRec then TRec coreItems
      else case Array.head coreItems of
        Just b -> TNonRec b.ann b.scheme b.metaNames b.ident b.expr
        Nothing -> TRec []

  Right (Tuple3 tBind (ctx { env = outEnv }) st2)

collectEnvMetas :: Subst -> Map String VarBinding -> Set Int
collectEnvMetas subst env =
  foldl
    (\acc (Tuple _ binding) ->
      foldl (\s m -> Set.insert m s) acc (freeMetas subst binding.scheme.ty)
    )
    Set.empty
    (Map.toUnfoldable env :: Array (Tuple String VarBinding))

inferCase
  :: CheckCtx
  -> SourceSpan
  -> Array SurfaceExpr
  -> Array CaseBranch
  -> UnifyState
  -> Either String (Tuple3 TExpr Ty UnifyState)
inferCase ctx span scrutinees branches st0 = do
  Tuple { scCores, scTys } st1 <- foldl
    (\acc s -> case acc of
      Left err -> Left err
      Right (Tuple res st) -> do
        Tuple3 ce ty st' <- inferExpr ctx s st
        Right (Tuple { scCores: Array.snoc res.scCores ce, scTys: Array.snoc res.scTys ty } st')
    )
    (Right (Tuple { scCores: [], scTys: [] } st0))
    scrutinees
  let Tuple resTy st2 = freshMeta st1
  Tuple coreAlts st3 <- foldl
    (\acc br -> case acc of
      Left err -> Left err
      Right (Tuple alts st) -> do
        if Array.length br.binders /= Array.length scTys then
          Left (typeErr br.span "case branch has wrong number of patterns")
        else do
          Tuple3 bCores branchEnv stA <- checkBinders ctx (Array.zip br.binders scTys) ctx.env st
          Tuple3 bodyCore bodyTy stB <- inferExpr (ctx { env = branchEnv }) br.body stA
          stC <- unify br.span resTy bodyTy stB
          Right (Tuple (Array.snoc alts (TCaseAlt bCores bodyCore)) stC)
    )
    (Right (Tuple [] st2))
    branches
  Right (Tuple3 (TCase { span, ty: resTy, meta: Nothing } scCores coreAlts) resTy st3)

checkBinders
  :: CheckCtx
  -> Array (Tuple SurfaceBinder Ty)
  -> Map String VarBinding
  -> UnifyState
  -> Either String (Tuple3 (Array TBinder) (Map String VarBinding) UnifyState)
checkBinders ctx pairs env0 st0 =
  foldl step (Right (Tuple3 [] env0 st0)) pairs
  where
  step acc (Tuple pat ty) = case acc of
    Left err -> Left err
    Right (Tuple3 bs env st) -> do
      Tuple3 b env' st' <- checkBinder ctx pat ty env st
      Right (Tuple3 (Array.snoc bs b) env' st')

checkBinder
  :: CheckCtx
  -> SurfaceBinder
  -> Ty
  -> Map String VarBinding
  -> UnifyState
  -> Either String (Tuple3 TBinder (Map String VarBinding) UnifyState)
checkBinder ctx pat expectedTy env st0 = case pat of
  PatWildcard sp ->
    Right (Tuple3 (TNullBinder { span: sp, ty: expectedTy, meta: Nothing }) env st0)
  PatVar sp name ->
    let
      env' = Map.insert name { scheme: monoScheme expectedTy, qualified: Qualified Nothing name, meta: Nothing } env
    in
      Right (Tuple3 (TVarBinder { span: sp, ty: expectedTy, meta: Nothing } name) env' st0)
  PatInt sp n -> do
    st1 <- unify sp expectedTy TInt st0
    Right (Tuple3 (TLiteralBinder { span: sp, ty: TInt, meta: Nothing } (IntLiteral n)) env st1)
  PatString sp s -> do
    st1 <- unify sp expectedTy TString st0
    Right (Tuple3 (TLiteralBinder { span: sp, ty: TString, meta: Nothing } (StringLiteral s)) env st1)
  PatChar sp c -> do
    st1 <- unify sp expectedTy TChar st0
    Right (Tuple3 (TLiteralBinder { span: sp, ty: TChar, meta: Nothing } (CharLiteral c)) env st1)
  PatBool sp b -> do
    st1 <- unify sp expectedTy TBoolean st0
    Right (Tuple3 (TLiteralBinder { span: sp, ty: TBoolean, meta: Nothing } (BooleanLiteral b)) env st1)
  PatNamed sp name inner -> do
    let env1 = Map.insert name { scheme: monoScheme expectedTy, qualified: Qualified Nothing name, meta: Nothing } env
    Tuple3 innerCore env2 st1 <- checkBinder ctx inner expectedTy env1 st0
    Right (Tuple3 (TNamedBinder { span: sp, ty: expectedTy, meta: Nothing } name innerCore) env2 st1)
  PatCtor sp _ ctorName subBinders ->
    case Map.lookup ctorName ctx.ctors of
      Nothing -> Left (typeErr sp ("unknown constructor in pattern: " <> ctorName))
      Just info ->
        if Array.length subBinders /= Array.length info.fieldTypes then
          Left (typeErr sp ("constructor " <> ctorName <> " expects " <> show (Array.length info.fieldTypes) <> " argument(s)"))
        else do
          let
            -- Instantiate ADT type vars with fresh metas
            step (Tuple m st) v =
              case freshMeta st of
                Tuple meta st' -> Tuple (Map.insert v meta m) st'
            Tuple varMap st1 = foldl step (Tuple Map.empty st0) info.typeVars
            instResTy = substRigid varMap info.resultType
            instFieldTys = map (substRigid varMap) info.fieldTypes
          st2 <- unify sp expectedTy instResTy st1
          Tuple3 subCores env' st3 <- checkBinders ctx (Array.zip subBinders instFieldTys) env st2
          let
            meta = Just (IsConstructor info.ctorType info.fieldNames)
            ann = { span: sp, ty: expectedTy, meta }
          Right (Tuple3 (TConstructorBinder ann info.typeName info.ctorName subCores) env' st3)

-- | Zonking: convert internal typed AST (`TExpr`) with unified `Subst`
-- | into final `tcorefn` `Expr` (emitting exact TAST v3 `TypeApp` chains!).
zonkExpr :: Subst -> Map Int String -> TExpr -> Expr
zonkExpr subst metaNames = go
  where
  zAnn :: TAnn -> Ann
  zAnn a = typedAnn a.span (tyToCoreFn subst metaNames a.ty) a.meta

  go = case _ of
    TVar ann q ->
      Var (zAnn ann) q
    TInstVar ann q scheme typeArgs ->
      zonkInstVar subst metaNames ann q scheme typeArgs
    TLiteral ann lit ->
      Literal (zAnn ann) (mapLit go lit)
    TAccessor ann field e ->
      Accessor (zAnn ann) field (go e)
    TAbs ann param body ->
      Abs (zAnn ann) param (go body)
    TAppExpr ann fn arg ->
      App (zAnn ann) (go fn) (go arg)
    TCase ann scs alts ->
      Case (zAnn ann) (map go scs) (map zonkAlt alts)
    TLet ann binds body ->
      Let (zAnn ann) (map zonkBind binds) (go body)

  zonkBind = case _ of
    TNonRec ann mScheme localMetas ident e ->
      let
        merged = Map.union localMetas metaNames
        bindAnn = case mScheme of
          Just sc -> typedAnn ann.span (schemeToCoreFn subst merged sc) ann.meta
          Nothing -> typedAnn ann.span (tyToCoreFn subst merged ann.ty) ann.meta
      in
        NonRec bindAnn ident (zonkExpr subst merged e)
    TRec bs ->
      Rec
        (map
          (\b ->
            let
              merged = Map.union b.metaNames metaNames
              bindAnn = case b.scheme of
                Just sc -> typedAnn b.ann.span (schemeToCoreFn subst merged sc) b.ann.meta
                Nothing -> typedAnn b.ann.span (tyToCoreFn subst merged b.ann.ty) b.ann.meta
            in
              { ann: bindAnn, ident: b.ident, expr: zonkExpr subst merged b.expr }
          )
          bs
        )

  zonkAlt (TCaseAlt binders body) =
    CaseAlternative (map zonkBinder binders) (Right (go body))

  zonkBinder = case _ of
    TNullBinder ann -> NullBinder (zAnn ann)
    TVarBinder ann ident -> VarBinder (zAnn ann) ident
    TLiteralBinder ann lit -> LiteralBinder (zAnn ann) (mapLit zonkBinder lit)
    TConstructorBinder ann tn cn bs -> ConstructorBinder (zAnn ann) tn cn (map zonkBinder bs)
    TNamedBinder ann ident b -> NamedBinder (zAnn ann) ident (zonkBinder b)

zonkInstVar :: Subst -> Map Int String -> TAnn -> Qualified String -> Scheme -> Array Ty -> Expr
zonkInstVar subst metaNames ann q scheme typeArgs =
  let
    baseType = schemeToCoreFn subst metaNames scheme
    baseVar = Var (typedAnn ann.span baseType ann.meta) q
    pairs = Array.zip scheme.vars typeArgs
    step state (Tuple varName argTy) =
      let
        appliedArg = applySubst subst argTy
        cfArg = tyToCoreFn subst metaNames appliedArg
        subMap' = Map.insert varName appliedArg state.subMap
        remVars = Array.drop (state.idx + 1) scheme.vars
        stepTy =
          schemeToCoreFn subst metaNames
            { vars: remVars
            , ty: substRigid subMap' scheme.ty
            }
        wrapped = TypeApp (typedAnn ann.span stepTy Nothing) state.expr cfArg
      in
        { idx: state.idx + 1, subMap: subMap', expr: wrapped }
    final = foldl step { idx: 0, subMap: Map.empty, expr: baseVar } pairs
  in
    final.expr

mapLit :: forall a b. (a -> b) -> Literal a -> Literal b
mapLit f = case _ of
  IntLiteral n -> IntLiteral n
  NumberLiteral n -> NumberLiteral n
  StringLiteral s -> StringLiteral s
  CharLiteral c -> CharLiteral c
  BooleanLiteral b -> BooleanLiteral b
  ArrayLiteral xs -> ArrayLiteral (map f xs)
  ObjectLiteral fs -> ObjectLiteral (map (\(Tuple k v) -> Tuple k (f v)) fs)

-- | Lower surface TypeExpr into Scheme / Ty (expanding type synonyms).
lowerTypeToScheme :: ModuleName -> Map String TypeSynInfo -> TypeExpr -> Either String Scheme
lowerTypeToScheme modName syns = case _ of
  TyForall _ vars body -> do
    ty <- lowerTypeExpr modName syns Set.empty (Set.fromFoldable vars) body
    Right { vars, ty }
  other -> do
    ty <- lowerTypeExpr modName syns Set.empty Set.empty other
    Right { vars: [], ty }

lowerTypeExpr :: ModuleName -> Map String TypeSynInfo -> Set String -> Set String -> TypeExpr -> Either String Ty
lowerTypeExpr modName syns visited rigids = go
  where
  go = case _ of
    TyForall sp _ _ ->
      Left (typeErr sp "nested rank-N forall is not supported in Milestone 1")
    TyVar _ v ->
      Right (TRigid v)
    TyCon sp mMod name ->
      case mMod of
        Nothing ->
          case Map.lookup name syns of
            Just syn -> expandSyn sp name syn []
            Nothing -> Right (lowerBuiltinOrAdt modName name [])
        Just mn ->
          Right (TAdt (Array.snoc mn name) [])
    TyArrow _ a b -> do
      aTy <- go a
      bTy <- go b
      Right (TFunc aTy bTy)
    TyRecord _ fields mTail -> do
      fs <- traverseEither (\(Tuple k t) -> map (Tuple k) (go t)) fields
      tl <- case mTail of
        Nothing -> Right Nothing
        Just t -> map Just (go t)
      Right (TRecord (TRow fs tl))
    TyApp sp f x -> do
      let Tuple headTy args = unwindTypeApp f [ x ]
      case headTy of
        TyCon _ Nothing name ->
          case Map.lookup name syns of
            Just syn -> expandSyn sp name syn args
            Nothing -> do
              argTys <- traverseEither go args
              case name of
                "Array" ->
                  case argTys of
                    [ e ] -> Right (TArray e)
                    _ -> Left (typeErr sp "Array expects 1 type argument")
                _ -> Right (lowerBuiltinOrAdt modName name argTys)
        TyCon _ (Just mn) name -> do
          argTys <- traverseEither go args
          Right (TAdt (Array.snoc mn name) argTys)
        _ -> do
          hTy <- go headTy
          argTys <- traverseEither go args
          Right (TApp hTy argTys)

  expandSyn sp name syn argExprs =
    if Set.member name visited then
      Left (typeErr sp ("cyclic type synonym: " <> name))
    else if Array.length argExprs /= Array.length syn.vars then
      Left (typeErr sp ("type synonym " <> name <> " expects " <> show (Array.length syn.vars) <> " argument(s)"))
    else do
      argTys <- traverseEither go argExprs
      bodyTy <- lowerTypeExpr modName syns (Set.insert name visited) (Set.union rigids (Set.fromFoldable syn.vars)) syn.body
      let sub = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip syn.vars argTys)
      Right (substRigid sub bodyTy)

lowerBuiltinOrAdt :: ModuleName -> String -> Array Ty -> Ty
lowerBuiltinOrAdt modName name args =
  if Array.null args then
    case name of
      "Int" -> TInt
      "Number" -> TNumber
      "String" -> TString
      "Boolean" -> TBoolean
      "Char" -> TChar
      "Unit" -> TUnit
      "Effect" -> TAdt [ "Effect", "Effect" ] []
      other -> TAdt (Array.snoc modName other) []
  else
    case name of
      "Effect" -> TAdt [ "Effect", "Effect" ] args
      other -> TAdt (Array.snoc modName other) args

unwindTypeApp :: TypeExpr -> Array TypeExpr -> Tuple TypeExpr (Array TypeExpr)
unwindTypeApp ty acc = case ty of
  TyApp _ f x -> unwindTypeApp f (Array.cons x acc)
  _ -> Tuple ty acc

qualifiedIdent :: Qualified String -> String
qualifiedIdent (Qualified _ s) = s

typeErr :: SourceSpan -> String -> String
typeErr sp msg =
  sp.name <> ":" <> show sp.start.line <> ":" <> show sp.start.column <> ": type error: " <> msg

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
