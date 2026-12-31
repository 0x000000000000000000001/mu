module Mu.Check
  ( CheckOptions
  , ParMapFn(..)
  , defaultCheckOptions
  , CheckOutput
  , GlobalEnv
  , emptyGlobalEnv
  , extendGlobalEnv
  , checkModule
  , checkModuleWithPerf
  , checkModuleWithOpts
  , checkModuleWithCheckOpts
  , checkModuleWithPar
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl, foldr, intercalate)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.String.CodeUnits as SCU
import Data.Tuple (Tuple(..))
import Mu.Check.Exhaustivity (checkExprPartialWithIfaces, checkModuleExhaustivityWithPar)
import Mu.Check.SCC (SCC(..), computeSCCs, freeVarsExpr, freeVarsExprIn)
import Mu.Check.Warnings (checkModuleWarningsWithPar)
import Mu.CoreFn.Optimize (optimizeCoreFnDeclsWithOpts)
import Mu.CoreFn.Types (Ann, Bind(..), Binder(..), CaseAlternative(..), ClassDecl, ConstructorType(..), CoreFnType(..), DataConstructor, DataDecl, Expr(..), Literal(..), Meta(..), Module, ModuleName, NewtypeCFInfo, Qualified(..), SourceSpan, emptyAnn, typedAnn, unwrapCoreFnType)
import Mu.Diagnostic (Diagnostic, diagnosticFromErrorString)
import Mu.Pure (MuPerfOps, PtrMemo, emptyBuf, finishBuf, joinStrings, purePerfOps, pushBuf)
import Mu.Module.Interface (ClassFunDep, ClassInfo, CtorInfo, InstanceInfo, ModuleInterface, NewtypeInfo, OpInfo, TypeSynInfo, VarBinding)
import Mu.Syntax.Ast (Associativity(..), CaseBranch, ClassMemberDecl, ConstraintExpr, DataCtorDecl, Decl(..), ExportItem(..), FunDep, ImportDecl, ImportItem(..), InstanceMethodDecl, LetBinding(..), SurfaceBinder(..), SurfaceExpr(..), SurfaceModule, TypeExpr(..), TypeVarBinder)
import Mu.Syntax.Desugar (desugarBinder, desugarExpr, desugarLetBinding)
import Mu.Type.Entailment (DictCache, GivenDict, InstanceIndex, appendInstances, emptyDictCacheWithOpts, emptyDictCacheWithPrefix, finishDictCache, improveConstraints, indexInstances, isPrimMagicConstraint, prepareExpandedGivens, prependInstances, solveConstraintCached, solveConstraintCachedExpanded, sortFieldsByName)
import Mu.Type.Types (TyConstraint, Scheme, Subst, Ty(..), applySubst, derefMeta, emptySubst, freeMetas, freeRigidVars, mkAdtApp, monoScheme, schemeHasAny, schemeToCoreFnMemoWithSize, schemeToCoreFnWith, showConstraint, showTy, substRigid, substRigidConstraint, tyToCoreFn, tyToCoreFnMemoWithSize, tyToCoreFnWith)
import Mu.Type.Unify (UnifyState, checkSkolemEscapeWith, emptyUnifyStateWith, freshMeta, freshName, generalizeLocalWithConstraints, generalizeWithConstraints, instantiate, instantiateWithArgs, unify, unifyWithSkip, walk)

type CheckOutput =
  { coreModule :: Module
  , interface :: ModuleInterface
  , localClasses :: Array ClassInfo
  , localInstances :: Array InstanceInfo
  , localNewtypes :: Array NewtypeInfo
  , warnings :: Array Diagnostic
  }

type GlobalEnv =
  { classes :: Map String ClassInfo
  , instances :: InstanceIndex
  , newtypes :: Map String (Array NewtypeCFInfo)
  }

emptyGlobalEnv :: GlobalEnv
emptyGlobalEnv =
  let
    primPartial = mkPrimClass [ "Prim" ] "Partial" [] []
  in
    { classes: Map.insert "Prim.Partial" primPartial primAllClassesByFqn
    , instances: Map.empty
    , newtypes: Map.empty
    }

insertNewtypeBatchCF :: Map String (Array NewtypeCFInfo) -> Array NewtypeInfo -> Map String (Array NewtypeCFInfo)
insertNewtypeBatchCF m0 nts =
  if Array.null nts then m0
  else
    let
      -- Pass 1: insert raw bodies so same-module mutually-referencing newtypes are visible
      mRaw = foldl insertRaw m0 nts
    in
      -- Pass 2: pre-unwrap each newtype's body once against mRaw
      foldl
        (\acc nt -> case Array.last nt.fqn of
          Nothing -> acc
          Just lastName ->
            let
              rawBody = tyToCoreFn emptySubst Map.empty nt.fieldType
              info =
                { fqn: nt.fqn
                , typeVars: nt.typeVars
                , body: unwrapCoreFnType mRaw [ nt.fqn ] rawBody
                }
            in
              case Map.lookup lastName acc of
                Nothing -> Map.insert lastName [ info ] acc
                Just arr ->
                  let filtered = Array.filter (\x -> x.fqn /= nt.fqn) arr
                  in Map.insert lastName (Array.snoc filtered info) acc
        )
        m0
        nts
  where
  insertRaw m nt =
    case Array.last nt.fqn of
      Nothing -> m
      Just lastName ->
        let
          info =
            { fqn: nt.fqn
            , typeVars: nt.typeVars
            , body: tyToCoreFn emptySubst Map.empty nt.fieldType
            }
        in
          case Map.lookup lastName m of
            Nothing -> Map.insert lastName [ info ] m
            Just arr ->
              let filtered = Array.filter (\x -> x.fqn /= nt.fqn) arr
              in Map.insert lastName (Array.snoc filtered info) m

extendGlobalEnv :: Array ClassInfo -> Array InstanceInfo -> Array NewtypeInfo -> GlobalEnv -> GlobalEnv
extendGlobalEnv localClasses localInstances localNewtypes ge =
  { classes: foldl (\m c -> Map.insert (modNameKey c.fqn) c m) ge.classes localClasses
  , instances: appendInstances ge.instances localInstances
  , newtypes: insertNewtypeBatchCF ge.newtypes localNewtypes
  }

-- | Intermediate typed AST carrying internal inference `Ty`, pending `TypeApp`s,
-- | and pending type-class dictionary placeholders (`TDictApp`).
type TAnn =
  { span :: SourceSpan
  , ty :: Ty
  , meta :: Maybe Meta
  }

data TExpr
  = TVar TAnn (Qualified String)
  | TInstVar TAnn (Qualified String) Scheme (Array Ty)
  | TDictApp TAnn TExpr TyConstraint
  | TAbsDicts TAnn (Array TyConstraint) TExpr
  | TLiteral TAnn (Literal TExpr)
  | TAccessor TAnn String TExpr
  | TObjectUpdate TAnn TExpr (Array (Tuple String TExpr))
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

data TCaseAlt
  = TCaseAlt (Array TBinder) TExpr
  | TCaseAltGuarded (Array TBinder) (Array (Tuple TExpr TExpr))

data Tuple3 a b c = Tuple3 a b c

type ValueDeclInfo =
  { span :: SourceSpan
  , name :: String
  , params :: Array SurfaceBinder
  , body :: SurfaceExpr
  , whereBinds :: Array LetBinding
  }

type RawInstanceDecl =
  { span :: SourceSpan
  , isNewtypeDerive :: Boolean
  , name :: String
  , constraints :: Array ConstraintExpr
  , classMod :: Maybe ModuleName
  , className :: String
  , args :: Array TypeExpr
  , methods :: Array InstanceMethodDecl
  , chainId :: Int
  , chainIndex :: Int
  }

type QMap a = Map String (Map String a)

modNameKey :: ModuleName -> String
modNameKey = case _ of
  [ a ] -> a
  [ a, b ] -> a <> "." <> b
  [ a, b, c ] -> a <> "." <> b <> "." <> c
  [ a, b, c, d ] -> a <> "." <> b <> "." <> c <> "." <> d
  xs -> joinStrings "." xs

qLookup :: forall a. ModuleName -> String -> QMap a -> Maybe a
qLookup mn k qm = case Map.lookup (modNameKey mn) qm of
  Nothing -> Nothing
  Just inner -> Map.lookup k inner

qInsert :: forall a. ModuleName -> String -> a -> QMap a -> QMap a
qInsert mn k v qm =
  let mk = modNameKey mn
  in case Map.lookup mk qm of
    Nothing -> Map.insert mk (Map.insert k v Map.empty) qm
    Just inner -> Map.insert mk (Map.insert k v inner) qm

qInsertMap :: forall a. ModuleName -> Map String a -> QMap a -> QMap a
qInsertMap mn inner qm =
  if Map.size inner == 0 then qm
  else
    let mk = modNameKey mn
    in case Map.lookup mk qm of
      Nothing -> Map.insert mk inner qm
      Just prev -> Map.insert mk (Map.union inner prev) qm

type CheckCtx =
  { modName :: ModuleName
  , types :: Map String (Array String)
  , qTypes :: QMap (Array String)
  , syns :: Map String TypeSynInfo
  , qSyns :: QMap TypeSynInfo
  , ctors :: Map String CtorInfo
  , qCtors :: QMap CtorInfo
  , env :: Map String VarBinding
  , localEnv :: Map String VarBinding
  , qEnv :: QMap VarBinding
  , classes :: Map String ClassInfo
  , qClasses :: QMap ClassInfo
  , typeOpFixities :: Map String { assoc :: Associativity, prec :: Int }
  , qTypeOpFixities :: QMap { assoc :: Associativity, prec :: Int }
  , scopedTyVars :: Map String Ty
  , allClassesByFqn :: Map String ClassInfo
  , instances :: InstanceIndex
  , newtypes :: Map String { typeVars :: Array String, fieldType :: Ty }
  , newtypesCF :: Map String (Array NewtypeCFInfo)
  , checkPartialExpr :: Expr -> Boolean
  , perf :: MuPerfOps
  , sizeMemo :: PtrMemo
  , groundMemo :: PtrMemo
  , skipExprTypes :: Boolean
  }

type CheckOptions =
  { skipSourceUsage :: Boolean
  , skipCoreFnOpt :: Boolean
  , skipExprTypes :: Boolean
  }

defaultCheckOptions :: CheckOptions
defaultCheckOptions =
  { skipSourceUsage: false
  , skipCoreFnOpt: false
  , skipExprTypes: false
  }

type ZonkCtx =
  { subst :: Subst
  , nextMeta :: Int
  , metaNames :: Map Int String
  , classMap :: Map String ClassInfo
  , givens :: Array GivenDict
  , expandedGivens :: Array GivenDict
  , instances :: InstanceIndex
  , forbidNames :: Set String
  , newtypesCF :: Map String (Array NewtypeCFInfo)
  , newPtrMemo :: Int -> PtrMemo
  , tyMemo :: PtrMemo
  , sizeMemo :: PtrMemo
  , groundMemo :: PtrMemo
  , skipExprTypes :: Boolean
  }

-- | Full module checker returning structured `Diagnostic` errors & warnings
-- | (typechecking, entailment, TAST v3 `TypeApp`, exhaustivity, and lint warnings).
checkModule :: Map String ModuleInterface -> GlobalEnv -> String -> SurfaceModule -> Either (Array Diagnostic) CheckOutput
checkModule = checkModuleWithPerf purePerfOps

checkModuleWithPerf :: MuPerfOps -> Map String ModuleInterface -> GlobalEnv -> String -> SurfaceModule -> Either (Array Diagnostic) CheckOutput
checkModuleWithPerf = checkModuleWithOpts false

checkModuleWithOpts :: Boolean -> MuPerfOps -> Map String ModuleInterface -> GlobalEnv -> String -> SurfaceModule -> Either (Array Diagnostic) CheckOutput
checkModuleWithOpts skipSourceUsage =
  checkModuleWithCheckOpts (defaultCheckOptions { skipSourceUsage = skipSourceUsage })

newtype ParMapFn = ParMapFn (forall a b. (a -> b) -> Array a -> Array b)

checkModuleWithCheckOpts :: CheckOptions -> MuPerfOps -> Map String ModuleInterface -> GlobalEnv -> String -> SurfaceModule -> Either (Array Diagnostic) CheckOutput
checkModuleWithCheckOpts = checkModuleWithPar (ParMapFn map)

checkModuleWithPar :: ParMapFn -> CheckOptions -> MuPerfOps -> Map String ModuleInterface -> GlobalEnv -> String -> SurfaceModule -> Either (Array Diagnostic) CheckOutput
checkModuleWithPar parMapFn@(ParMapFn parMapSub) checkOpts perf depIfaces globalEnv modulePath surf =
  case checkModuleCore parMapFn checkOpts perf depIfaces globalEnv modulePath surf of
    Left errMsg ->
      Left [ diagnosticFromErrorString (Just (modNameKey surf.name)) (Just modulePath) errMsg ]
    Right raw ->
      let
        exh = checkModuleExhaustivityWithPar parMapSub surf.name modulePath (map (\i -> i.moduleName) surf.imports) raw.coreModule.dataDecls raw.localCtorMap depIfaces raw.checkedBinds
      in
        if not (Array.null exh.errors) then
          Left exh.errors
        else
          let
            lintWarns = checkModuleWarningsWithPar parMapSub surf.name modulePath surf raw.coreModule depIfaces
          in
            Right
              { coreModule: raw.coreModule
              , interface: raw.interface
              , localClasses: raw.localClasses
              , localInstances: raw.localInstances
              , localNewtypes: raw.localNewtypes
              , warnings: exh.warnings <> lintWarns
              }

checkModuleCore
  :: ParMapFn
  -> CheckOptions
  -> MuPerfOps
  -> Map String ModuleInterface
  -> GlobalEnv
  -> String
  -> SurfaceModule
  -> Either String
       { coreModule :: Module
       , interface :: ModuleInterface
       , localClasses :: Array ClassInfo
       , localInstances :: Array InstanceInfo
       , localNewtypes :: Array NewtypeInfo
       , localCtorMap :: Map String CtorInfo
       , checkedBinds :: Array Bind
       }
checkModuleCore (ParMapFn parMapSub) checkOpts perf depIfaces globalEnv modulePath surf = do
  -- Pass 0: resolve imports from compiled dependencies (O(1) global classes/instances)
  imported <- resolveImports depIfaces globalEnv surf.imports

  -- Pass 1: collect local declarations
  let
    foreignDataNames = Array.mapMaybe extractForeignData surf.decls
    synDeclsRaw = Array.mapMaybe extractTypeSyn surf.decls
    dataDeclsRaw = Array.mapMaybe extractData surf.decls
    newtypeDeclsRaw = Array.mapMaybe extractNewtype surf.decls
    classDeclsRaw = Array.mapMaybe extractClass surf.decls
    orderedInstOrDeriveRaw = extractInstAndDeriveDecls surf.decls
    fixityDeclsRaw = Array.mapMaybe extractFixity surf.decls
    typeFixityDeclsRaw = Array.mapMaybe extractTypeFixity surf.decls
    foreignDeclsRaw = Array.mapMaybe extractForeign surf.decls
    sigRawMap = foldl collectSig Map.empty surf.decls
    valueDeclsRaw = Array.mapMaybe extractValue surf.decls

  -- Register local type names and synonyms so mutually referring types resolve cleanly
  let
    localTypes0 =
      foldl (\m n -> Map.insert n (Array.snoc surf.name n) m) Map.empty foreignDataNames
    localTypes1 =
      foldl (\m d -> Map.insert d.name (Array.snoc surf.name d.name) m) localTypes0 dataDeclsRaw
    localTypes2 =
      foldl (\m nt -> Map.insert nt.name (Array.snoc surf.name nt.name) m) localTypes1 newtypeDeclsRaw
    typesMapBase = Map.union localTypes2 imported.types
    -- Pre-register type operator fixities targeting data/newtype/foreign types BEFORE lowering synonyms
    localTypesPre =
      foldl
        (\tMap tf ->
          let
            lookupT = case tf.targetMod of
              Just mn -> qLookup mn tf.targetName imported.qTypes
              Nothing -> Map.lookup tf.targetName typesMapBase
          in
            case lookupT of
              Just fqn -> Map.insert tf.op fqn tMap
              Nothing -> tMap
        )
        localTypes2
        typeFixityDeclsRaw
    typesMap = Map.union localTypesPre imported.types
    rawLocalSyns0 =
      foldl (\m s -> Map.insert s.name { vars: s.vars, body: s.body } m) Map.empty synDeclsRaw
    -- Also pre-register type operator fixities targeting local/imported synonyms
    rawLocalSyns =
      foldl
        (\sMap tf ->
          case tf.targetMod of
            Nothing ->
              case Map.lookup tf.targetName sMap of
                Just raw -> Map.insert tf.op raw sMap
                Nothing -> sMap
            Just _ -> sMap
        )
        rawLocalSyns0
        typeFixityDeclsRaw
    localClassStubs =
      foldl
        (\m c ->
          Map.insert c.name
            { fqn: Array.snoc surf.name c.name
            , modName: surf.name
            , name: c.name
            , dictCtorName: c.name <> "$Dict"
            , typeVars: c.vars
            , fundeps: lowerFunDeps c.vars c.fundeps
            , superclasses: []
            , methods: []
            }
            m
        )
        Map.empty
        classDeclsRaw
    classesWithStubs = Map.union localClassStubs imported.classes
    importedTypeOpFixities =
      foldl
        (\m (Tuple k o) ->
          if SCU.take 5 k == "type:" then Map.insert (SCU.drop 5 k) { assoc: o.assoc, prec: o.prec } m
          else m
        )
        Map.empty
        (Map.toUnfoldable imported.ops :: Array (Tuple String OpInfo))
    localTypeOpFixities =
      foldl (\m tf -> Map.insert tf.op { assoc: tf.assoc, prec: tf.prec } m) Map.empty typeFixityDeclsRaw
    typeOpFixities = Map.union localTypeOpFixities importedTypeOpFixities
    qTypeOpFixities =
      foldl
        (\qm (Tuple mk inner) ->
          let
            sub =
              foldl
                (\m (Tuple k o) ->
                  if SCU.take 5 k == "type:" then Map.insert (SCU.drop 5 k) { assoc: o.assoc, prec: o.prec } m
                  else m
                )
                Map.empty
                (Map.toUnfoldable inner :: Array (Tuple String OpInfo))
          in
            if Map.size sub == 0 then qm else Map.insert mk sub qm
        )
        Map.empty
        (Map.toUnfoldable imported.qOps :: Array (Tuple String (Map String OpInfo)))
    baseSynCtx =
      { modName: surf.name
      , types: typesMap
      , qTypes: imported.qTypes
      , syns: imported.syns
      , qSyns: imported.qSyns
      , rawLocalSyns
      , classes: classesWithStubs
      , qClasses: imported.qClasses
      , typeOpFixities
      , qTypeOpFixities
      , scopedTyVars: Map.empty
      }

  -- Lower all local type synonyms in module scope (expanding transitive local synonyms once)
  localSyns0 <- lowerAllLocalSyns baseSynCtx synDeclsRaw
  let
    Tuple localTypesWithOps localSyns =
      foldl
        (\(Tuple tMap sMap) tf ->
          let
            lookupT = case tf.targetMod of
              Just mn -> qLookup mn tf.targetName imported.qTypes
              Nothing -> Map.lookup tf.targetName typesMap
            lookupS = case tf.targetMod of
              Just mn -> qLookup mn tf.targetName imported.qSyns
              Nothing -> case Map.lookup tf.targetName sMap of
                Just s -> Just s
                Nothing -> Map.lookup tf.targetName imported.syns
          in
            case lookupS of
              Just s -> Tuple tMap (Map.insert tf.op s sMap)
              Nothing -> case lookupT of
                Just fqn -> Tuple (Map.insert tf.op fqn tMap) sMap
                Nothing -> Tuple tMap sMap
        )
        (Tuple localTypesPre localSyns0)
        typeFixityDeclsRaw

    typesMapWithOps = Map.union localTypesWithOps imported.types
    synsMap = Map.union localSyns imported.syns
    typeCtx =
      { modName: surf.name
      , types: typesMapWithOps
      , qTypes: imported.qTypes
      , syns: synsMap
      , qSyns: imported.qSyns
      , rawLocalSyns: Map.empty
      , classes: classesWithStubs
      , qClasses: imported.qClasses
      , typeOpFixities
      , qTypeOpFixities
      , scopedTyVars: Map.empty
      }

  -- Lower newtypes first so `allNewtypesCF` is ready for fused unwrapping in every CoreFnType
  ntResults <- traverseEither (lowerNewtypeDecl typeCtx) newtypeDeclsRaw
  let
    localNewtypeInfos :: Array NewtypeInfo
    localNewtypeInfos =
      Array.mapMaybe
        (\r -> case Array.head r.ctorInfo.fieldTypes of
          Just ft -> Just { fqn: Array.snoc surf.name r.name, typeVars: r.ctorInfo.typeVars, fieldType: ft }
          Nothing -> Nothing
        )
        ntResults

    allNewtypesCF :: Map String (Array NewtypeCFInfo)
    allNewtypesCF =
      if checkOpts.skipExprTypes then Map.empty
      else insertNewtypeBatchCF globalEnv.newtypes localNewtypeInfos

    ntCtorBinds :: Array Bind
    ntCtorBinds =
      map
        (\r ->
          if checkOpts.skipExprTypes then
            NonRec (emptyAnn r.span) r.ctorName
              (Abs (metaAnn r.span (Just IsNewtype)) "x" (Var (emptyAnn r.span) (Qualified Nothing "x")))
          else
            let
              coreTy = schemeToCoreFnWith allNewtypesCF emptySubst Map.empty r.ctorInfo.scheme
              ann = typedAnn r.span coreTy Nothing
              absExpr = Abs (typedAnn r.span coreTy (Just IsNewtype)) "x" (Var (emptyAnn r.span) (Qualified Nothing "x"))
            in
              NonRec ann r.ctorName absExpr
        )
        ntResults

  -- Lower ADTs -> DataDecls, Constructor Binds, CtorInfos (with fused newtype unwrapping)
  adtResults <- traverseEither (lowerDataDecl checkOpts.skipExprTypes allNewtypesCF typeCtx) dataDeclsRaw

  let
    coreDataDecls :: Array DataDecl
    coreDataDecls = map (\r -> r.dataDecl) adtResults

    ctorBinds :: Array Bind
    ctorBinds = Array.concatMap (\r -> r.ctorBinds) adtResults <> ntCtorBinds

    localCtorInfos :: Array CtorInfo
    localCtorInfos = Array.concatMap (\r -> r.ctorInfos) adtResults <> map (\r -> r.ctorInfo) ntResults

    localTypeCtors :: Map String (Array String)
    localTypeCtors =
      foldl (\m r -> Map.insert r.dataDecl.name (map (\c -> c.name) r.dataDecl.constructors) m)
        (foldl (\m r -> Map.insert r.name [ r.ctorName ] m) Map.empty ntResults)
        adtResults
    localTypeCtorsExact = localTypeCtors

    localCtorMap = foldl (\m c -> Map.insert (qualifiedIdent c.ctorName) c m) Map.empty localCtorInfos
    ctorsMap = Map.union localCtorMap imported.ctors

  -- Lower class declarations (two-step so local superclasses can reference local classes)
  classResults <- traverseEither (lowerClassDecl checkOpts.skipExprTypes allNewtypesCF typeCtx) classDeclsRaw
  let
    coreClassDecls :: Array ClassDecl
    coreClassDecls = map (\r -> r.classDecl) classResults

    classBinds :: Array Bind
    classBinds = Array.concatMap (\r -> r.binds) classResults

    localClassInfos :: Array ClassInfo
    localClassInfos = map (\r -> r.info) classResults

    localClassMap = foldl (\m c -> Map.insert c.name c m) Map.empty localClassInfos
    classesMap = Map.union localClassMap imported.classes
    allClassesByFqn = foldl (\m c -> Map.insert (modNameKey c.fqn) c m) imported.allClassesByFqn localClassInfos

    classMethodBindings :: Map String VarBinding
    classMethodBindings = foldl (\m r -> Map.union r.methodBindings m) Map.empty classResults

    typeCtxFull = typeCtx { classes = classesMap }

  -- Lower foreign imports
  foreignEntries <- traverseEither (lowerForeign checkOpts.skipExprTypes allNewtypesCF typeCtxFull) foreignDeclsRaw
  let
    foreignBindings = foldl (insertForeignBinding surf.name) Map.empty foreignEntries

  -- Lower explicit top-level type signatures
  sigSchemes <- lowerSigMap typeCtxFull sigRawMap

  -- Pre-lower local instance headers so `expandDeriveDecl` can resolve available
  -- Functor/Contravariant/Bifunctor/Profunctor/Foldable/Bifoldable/Traversable/Bitraversable instances
  -- (preferring simpler unary classes over binary ones and handling recursive types).
  let
    preInstDecls =
      Array.mapMaybe
        (\item -> case item of
          Left r -> Just r
          Right d ->
            if d.className == "Generic" || d.className == "Newtype" then Nothing
            else Just
              { span: d.span
              , isNewtypeDerive: d.isNewtype
              , name: d.name
              , constraints: d.constraints
              , classMod: d.classMod
              , className: d.className
              , args: d.args
              , methods: []
              , chainId: d.chainId
              , chainIndex: d.chainIndex
              }
        )
        orderedInstOrDeriveRaw
    preInstInfos =
      Array.mapMaybe
        (\r -> case lowerInstanceHeader typeCtxFull r of
          Right p -> Just p.info
          Left _ -> Nothing
        )
        preInstDecls
    deriveInstances = prependInstances preInstInfos globalEnv.instances

  -- Expand derived instances in source order (preserving instance chain ordering)
  instanceDeclsRaw <-
    traverseEither
      (\item -> case item of
        Left r -> Right r
        Right d -> expandDeriveDecl typeCtxFull allClassesByFqn deriveInstances dataDeclsRaw newtypeDeclsRaw d
      )
      orderedInstOrDeriveRaw

  -- Pre-register local instance headers so value decls and recursive instances can resolve them
  instPairs <- traverseEither (lowerInstanceHeader typeCtxFull) instanceDeclsRaw
  let
    localInstances :: Array InstanceInfo
    localInstances = map (\p -> p.info) instPairs
    allInstances = prependInstances localInstances globalEnv.instances

  -- Assemble value environment (local overrides imported).
  -- Note: PureScript instance names live in a separate namespace and must NOT shadow value bindings!
  let
    ctorVarBindings = foldl insertCtorBinding Map.empty localCtorInfos
    sigVarBindings =
      foldl
        (\e (Tuple name scheme) ->
          Map.insert name
            { scheme
            , qualified: Qualified (Just surf.name) name
            , meta: Nothing
            }
            e
        )
        Map.empty
        (Map.toUnfoldable sigSchemes :: Array (Tuple String Scheme))

    envBase =
      Map.union sigVarBindings
        (Map.union classMethodBindings
          (Map.union foreignBindings
            (Map.union ctorVarBindings imported.env)))

  -- Build operator fixity table (local fixities override imported)
  localOps0 <- buildLocalOps surf.name envBase imported.qEnv ctorsMap imported.qCtors fixityDeclsRaw
  let
    dummyBinding = { scheme: monoScheme TAny, qualified: Qualified (Just surf.name) "", meta: Nothing }
    localOps =
      foldl
        (\m tf ->
          Map.insert ("type:" <> tf.op)
            { assoc: tf.assoc
            , prec: tf.prec
            , targetMod: case tf.targetMod of
                Just mn -> mn
                Nothing -> surf.name
            , targetName: tf.targetName
            , targetBinding: dummyBinding
            }
            m
        )
        localOps0
        typeFixityDeclsRaw
  let
    opsMap = Map.union localOps imported.ops
    qOpsMap = qInsertMap surf.name localOps imported.qOps
    hasDiscard = Map.member "discard" envBase

  -- Pass 2: desugar operators and `do` notation in all value decls and instance methods
  desugaredVals <- traverseEither (desugarValueDecl opsMap qOpsMap hasDiscard) valueDeclsRaw
  desugaredInsts <- traverseEither
    (\p -> do
      ms' <- traverseEither (desugarInstMethod opsMap qOpsMap hasDiscard) p.raw.methods
      Right (p { raw = p.raw { methods = ms' } })
    )
    instPairs

  let
    localOpTargetQEnv =
      if Map.size localOps == 0 then imported.qEnv
      else
        foldl
          (\m o -> qInsert o.targetMod o.targetName o.targetBinding m)
          imported.qEnv
          (Array.fromFoldable (Map.values localOps))
    localOpTargetQCtors =
      if Map.size localOps == 0 then imported.qCtors
      else
        foldl
          (\m o -> case Map.lookup o.targetName ctorsMap of
            Just ci -> qInsert o.targetMod o.targetName ci m
            Nothing -> m
          )
          imported.qCtors
          (Array.fromFoldable (Map.values localOps))
    baseCtx :: CheckCtx
    baseCtx =
      { modName: surf.name
      , types: typesMapWithOps
      , qTypes: imported.qTypes
      , syns: synsMap
      , qSyns: imported.qSyns
      , ctors: ctorsMap
      , qCtors: localOpTargetQCtors
      , env: envBase
      , localEnv: Map.empty
      , qEnv: localOpTargetQEnv
      , classes: classesMap
      , qClasses: imported.qClasses
      , typeOpFixities
      , qTypeOpFixities
      , scopedTyVars: Map.empty
      , allClassesByFqn
      , instances: allInstances
      , newtypes:
          foldl
            (\m r ->
              case r.ctorInfo.fieldTypes of
                [ ft ] -> Map.insert (modNameKey (Array.snoc surf.name r.name)) { typeVars: r.ctorInfo.typeVars, fieldType: ft } m
                _ -> m
            )
            Map.empty
            ntResults
      , newtypesCF: allNewtypesCF
      , checkPartialExpr: checkExprPartialWithIfaces surf.name coreDataDecls localCtorMap depIfaces
      , perf
      , sizeMemo: perf.newPtrMemo 256
      , groundMemo: perf.newPtrMemo 256
      , skipExprTypes: checkOpts.skipExprTypes
      }

  -- Pass 3: split fully-annotated declarations (no `_` wildcards) out of typechecking SCCs
  -- so each annotated binding checks independently in a tiny O(1) Subst (and in parallel on large modules).
  let
    partVals =
      foldl
        (\acc v -> case Map.lookup v.name sigSchemes of
          Just sc | not (schemeHasAny sc) ->
            acc { ann = pushBuf acc.ann { decl: v, scheme: sc } }
          _ ->
            acc { unann = pushBuf acc.unann v }
        )
        { ann: emptyBuf, unann: emptyBuf }
        desugaredVals
    annotatedVals = finishBuf partVals.ann
    unannotatedVals = finishBuf partVals.unann
    baseCtxSeeded =
      foldl
        (\c item ->
          let
            binding =
              { scheme: item.scheme
              , qualified: Qualified (Just surf.name) item.decl.name
              , meta: Nothing
              }
          in
            c
              { env = Map.insert item.decl.name binding c.env
              , qEnv = qInsert surf.name item.decl.name binding c.qEnv
              }
        )
        baseCtx
        annotatedVals
    initCache = emptyDictCacheWithOpts checkOpts.skipExprTypes perf surf.name allNewtypesCF

  Tuple3 unannBinds ctxAfterUnann cacheAfterUnann <-
    if Array.null unannotatedVals then
      Right (Tuple3 [] baseCtxSeeded initCache)
    else
      let
        valMapUnann = foldl (\m v -> Map.insert v.name v m) Map.empty unannotatedVals
        depNodes = map (\v -> { name: v.name, deps: freeVarsValueDecl surf.name v }) unannotatedVals
        sccs = computeSCCs depNodes
      in
        checkTopSCCs baseCtxSeeded sigSchemes valMapUnann sccs initCache

  Tuple3 annBinds extraDictBinds cacheAfterVals <-
    if Array.length annotatedVals < 32 then do
      Tuple bs c' <- checkAnnotatedChunk ctxAfterUnann annotatedVals cacheAfterUnann
      Right (Tuple3 bs [] c')
    else do
      let
        nChunks = min 8 (Array.length annotatedVals / 8)
        chunks = splitRoundRobin nChunks annotatedVals
        chunkInputs = Array.mapWithIndex (\ci items -> { ci, items }) chunks
        chunkResults =
          parMapSub
            (\ch ->
              if Array.null ch.items then Right { binds: [], dicts: [] }
              else
                let
                  cCtx = ctxAfterUnann { sizeMemo = perf.newPtrMemo 128, groundMemo = perf.newPtrMemo 128 }
                  cCache = emptyDictCacheWithPrefix ("$dict_p" <> show ch.ci <> "_") checkOpts.skipExprTypes perf surf.name allNewtypesCF
                in
                  case checkAnnotatedChunk cCtx ch.items cCache of
                    Left err -> Left err
                    Right (Tuple bs dc) -> Right { binds: bs, dicts: finishDictCache dc }
            )
            chunkInputs
      collected <- traverseEither identity chunkResults
      Right
        (Tuple3
          (Array.concatMap (\r -> r.binds) collected)
          (Array.concatMap (\r -> r.dicts) collected)
          cacheAfterUnann)

  let
    valueBinds = unannBinds <> annBinds
    ctxAfterVals = ctxAfterUnann

  -- Pass 4: typecheck instance declarations and build dictionary records + superclass thunks
  let
    localInstNames = Set.fromFoldable (map (\i -> i.name) localInstances)
  Tuple instBinds cacheFinal <-
    traverseStateEither (checkInstanceDecl ctxAfterVals localInstNames) desugaredInsts cacheAfterVals

  -- Pass 5: build exports & ModuleInterface
  let
    localValueBindings :: Map String VarBinding
    localValueBindings =
      foldl
        (\m v ->
          case Map.lookup v.name ctxAfterVals.env of
            Just b -> Map.insert v.name b m
            Nothing -> m
        )
        (Map.union classMethodBindings foreignBindings)
        desugaredVals

    exported =
      buildExports
        surf.name
        surf.exports
        surf.imports
        depIfaces
        localValueBindings
        localCtorMap
        localTypesWithOps
        localTypeCtorsExact
        localSyns
        localClassMap
        localInstances
        localOps

  _ <-
    case surf.exports of
      Nothing -> Right unit
      Just _ ->
        checkTransitiveExports
          surf.span
          surf.name
          localTypesPre
          localTypeCtorsExact
          localSyns0
          synDeclsRaw
          localClassInfos
          localValueBindings
          localCtorMap
          exported.interface

  let

    sortedValInstBinds = topoSortCoreBinds surf.name (extraDictBinds <> finishDictCache cacheFinal <> instBinds <> valueBinds)
    allDecls =
      if checkOpts.skipCoreFnOpt then
        classBinds <> ctorBinds <> sortedValInstBinds
      else
        optimizeCoreFnDeclsWithOpts checkOpts.skipSourceUsage perf surf.name (classBinds <> ctorBinds <> sortedValInstBinds)
    explicitImports =
      [ Tuple (emptyAnn surf.span) [ "Prim" ] ]
        <> map (\imp -> Tuple (emptyAnn imp.span) imp.moduleName) surf.imports
    surfKey = modNameKey surf.name
    explicitSet = Set.fromFoldable (map (\(Tuple _ mn) -> modNameKey mn) explicitImports)
    extraRefMods =
      Array.filter (\mn -> let k = modNameKey mn in k /= surfKey && not (Set.member k explicitSet))
        (collectReferencedModules allDecls exported.reExports)
    imports =
      explicitImports
        <> map (\mn -> Tuple (emptyAnn surf.span) mn) extraRefMods

    coreModule :: Module
    coreModule =
      { sourceSpan: surf.span
      , moduleName: surf.name
      , modulePath
      , imports
      , exports: exported.exportNames
      , reExports: exported.reExports
      , foreigns: map (\f -> Tuple f.ann f.name) foreignEntries
      , decls: allDecls
      , dataDecls: coreDataDecls
      , classDecls: coreClassDecls
      , comments: surf.comments
      , builtWith: "0.15.17"
      }
  Right
    { coreModule
    , interface: exported.interface
    , localClasses: localClassInfos
    , localInstances
    , localNewtypes: localNewtypeInfos
    , localCtorMap
    , checkedBinds: valueBinds <> instBinds
    }

-- | Import resolution.
type ImportedEnv =
  { types :: Map String (Array String)
  , qTypes :: QMap (Array String)
  , syns :: Map String TypeSynInfo
  , qSyns :: QMap TypeSynInfo
  , ctors :: Map String CtorInfo
  , qCtors :: QMap CtorInfo
  , env :: Map String VarBinding
  , qEnv :: QMap VarBinding
  , classes :: Map String ClassInfo
  , qClasses :: QMap ClassInfo
  , allClassesByFqn :: Map String ClassInfo
  , instances :: Array InstanceInfo
  , ops :: Map String OpInfo
  , qOps :: QMap OpInfo
  }

emptyImportedEnv :: ImportedEnv
emptyImportedEnv =
  { types: Map.empty
  , qTypes: Map.empty
  , syns: Map.empty
  , qSyns: Map.empty
  , ctors: Map.empty
  , qCtors: Map.empty
  , env: Map.empty
  , qEnv: Map.empty
  , classes: Map.empty
  , qClasses: Map.empty
  , allClassesByFqn: Map.empty
  , instances: []
  , ops: Map.empty
  , qOps: Map.empty
  }

resolveImports :: Map String ModuleInterface -> GlobalEnv -> Array ImportDecl -> Either String ImportedEnv
resolveImports depIfaces globalEnv imports =
  let
    primPartialClass = mkPrimClass [ "Prim" ] "Partial" [] []
    baseImported =
      emptyImportedEnv
        { classes = Map.insert "Partial" primPartialClass Map.empty
        , qClasses = Map.insert "Prim" (Map.insert "Partial" primPartialClass Map.empty) Map.empty
        , allClassesByFqn = globalEnv.classes
        }
    preseedModules =
      [ "Data.Generic.Rep"
      , "Data.Ordering"
      , "Data.Eq"
      , "Data.Ord"
      , "Data.HeytingAlgebra"
      , "Data.Functor"
      , "Data.Functor.Contravariant"
      , "Data.Bifunctor"
      , "Data.Profunctor"
      , "Data.Semigroup"
      , "Data.Monoid"
      , "Control.Apply"
      , "Control.Applicative"
      , "Data.Foldable"
      , "Data.Bifoldable"
      , "Data.Traversable"
      , "Data.Bitraversable"
      , "Data.Tuple"
      , "Data.Either"
      ]
    initGen =
      foldl
        (\ie modKey -> case Map.lookup modKey depIfaces of
          Nothing -> ie
          Just iface ->
            ie
              { qEnv = if Map.size iface.values == 0 then ie.qEnv else Map.insert modKey iface.values ie.qEnv
              , qCtors = if Map.size iface.ctors == 0 then ie.qCtors else Map.insert modKey iface.ctors ie.qCtors
              , qTypes = if Map.size iface.types == 0 then ie.qTypes else Map.insert modKey iface.types ie.qTypes
              }
        )
        baseImported
        preseedModules
  in
    foldl step (Right initGen) imports
  where
  step acc imp = case acc of
    Left err -> Left err
    Right ie ->
      if imp.moduleName == [ "Prim" ] then
        case primModuleInterface [ "Prim" ] of
          Just pIface -> Right (applyImport depIfaces imp pIface ie)
          Nothing -> Right ie
      else
        case Map.lookup (modNameKey imp.moduleName) depIfaces of
          Just iface ->
            Right (applyImport depIfaces imp iface ie)
          Nothing ->
            case primModuleInterface imp.moduleName of
              Just pIface ->
                Right (applyImport depIfaces imp pIface ie)
              Nothing ->
                -- Allow standalone single-file examples importing built-in Effect/Data.Unit
                if imp.moduleName == [ "Effect" ] || imp.moduleName == [ "Data", "Unit" ] then
                  Right ie
                else
                  Left (typeErr imp.span ("unknown imported module: " <> modNameKey imp.moduleName))

mkPrimClass :: ModuleName -> String -> Array String -> Array ClassFunDep -> ClassInfo
mkPrimClass modName name vars fundeps =
  { fqn: Array.snoc modName name
  , modName
  , name
  , dictCtorName: name <> "$Dict"
  , typeVars: vars
  , fundeps
  , superclasses: []
  , methods: []
  }

primModuleInterface :: ModuleName -> Maybe ModuleInterface
primModuleInterface modName = case modName of
  [ "Prim" ] ->
    let
      tys = foldl (\m n -> Map.insert n [ "Prim", n ] m) Map.empty
        [ "Int", "Number", "String", "Boolean", "Char", "Array", "Record", "Function", "Type", "Symbol", "Constraint", "Row" ]
      cls = Map.insert "Partial" (mkPrimClass modName "Partial" [] []) Map.empty
    in Just (emptyPrimIface modName tys cls)
  [ "Prim", "Row" ] ->
    let
      cls = foldl (\m c -> Map.insert c.name c m) Map.empty
        [ mkPrimClass modName "Cons" [ "label", "a", "tail", "row" ]
            [ { lhs: [ 0, 1, 2 ], rhs: [ 3 ] }, { lhs: [ 0, 3 ], rhs: [ 1, 2 ] } ]
        , mkPrimClass modName "Lacks" [ "label", "row" ] []
        , mkPrimClass modName "Union" [ "left", "right", "union" ]
            [ { lhs: [ 0, 1 ], rhs: [ 2 ] }, { lhs: [ 0, 2 ], rhs: [ 1 ] }, { lhs: [ 1, 2 ], rhs: [ 0 ] } ]
        , mkPrimClass modName "Nub" [ "orig", "nubbed" ]
            [ { lhs: [ 0 ], rhs: [ 1 ] } ]
        ]
    in Just (emptyPrimIface modName Map.empty cls)
  [ "Prim", "RowList" ] ->
    let
      tys = foldl (\m n -> Map.insert n (Array.snoc modName n) m) Map.empty [ "RowList", "Cons", "Nil" ]
      cls = foldl (\m c -> Map.insert c.name c m) Map.empty
        [ mkPrimClass modName "RowToList" [ "row", "list" ]
            [ { lhs: [ 0 ], rhs: [ 1 ] } ]
        ]
    in Just (emptyPrimIface modName tys cls)
  [ "Prim", "Symbol" ] ->
    let
      cls = foldl (\m c -> Map.insert c.name c m) Map.empty
        [ mkPrimClass modName "Cons" [ "head", "tail", "sym" ]
            [ { lhs: [ 0, 1 ], rhs: [ 2 ] }, { lhs: [ 2 ], rhs: [ 0, 1 ] } ]
        , mkPrimClass modName "Append" [ "left", "right", "both" ]
            [ { lhs: [ 0, 1 ], rhs: [ 2 ] }, { lhs: [ 0, 2 ], rhs: [ 1 ] }, { lhs: [ 1, 2 ], rhs: [ 0 ] } ]
        , mkPrimClass modName "Compare" [ "left", "right", "ord" ]
            [ { lhs: [ 0, 1 ], rhs: [ 2 ] } ]
        ]
    in Just (emptyPrimIface modName Map.empty cls)
  [ "Prim", "Boolean" ] ->
    let tys = foldl (\m n -> Map.insert n (Array.snoc modName n) m) Map.empty [ "True", "False" ]
    in Just (emptyPrimIface modName tys Map.empty)
  [ "Prim", "Ordering" ] ->
    let tys = foldl (\m n -> Map.insert n (Array.snoc modName n) m) Map.empty [ "Ordering", "LT", "EQ", "GT" ]
    in Just (emptyPrimIface modName tys Map.empty)
  [ "Prim", "Int" ] ->
    let
      cls = foldl (\m c -> Map.insert c.name c m) Map.empty
        [ mkPrimClass modName "Add" [ "left", "right", "sum" ]
            [ { lhs: [ 0, 1 ], rhs: [ 2 ] }, { lhs: [ 0, 2 ], rhs: [ 1 ] }, { lhs: [ 1, 2 ], rhs: [ 0 ] } ]
        , mkPrimClass modName "Compare" [ "left", "right", "ord" ]
            [ { lhs: [ 0, 1 ], rhs: [ 2 ] } ]
        , mkPrimClass modName "Mul" [ "left", "right", "prod" ]
            [ { lhs: [ 0, 1 ], rhs: [ 2 ] } ]
        , mkPrimClass modName "ToString" [ "i", "s" ]
            [ { lhs: [ 0 ], rhs: [ 1 ] } ]
        ]
    in Just (emptyPrimIface modName Map.empty cls)
  [ "Prim", "TypeError" ] ->
    let
      tys = foldl (\m n -> Map.insert n (Array.snoc modName n) m) Map.empty [ "Doc", "Text", "Quote", "QuoteLabel", "Beside", "Above" ]
      cls = foldl (\m c -> Map.insert c.name c m) Map.empty
        [ mkPrimClass modName "Warn" [ "text" ] []
        , mkPrimClass modName "Fail" [ "text" ] []
        ]
    in Just (emptyPrimIface modName tys cls)
  [ "Prim", "Coerce" ] ->
    let
      cls = foldl (\m c -> Map.insert c.name c m) Map.empty
        [ mkPrimClass modName "Coercible" [ "a", "b" ] []
        ]
    in Just (emptyPrimIface modName Map.empty cls)
  _ -> Nothing

emptyPrimIface :: ModuleName -> Map String (Array String) -> Map String ClassInfo -> ModuleInterface
emptyPrimIface modName types classes =
  { moduleName: modName
  , values: Map.empty
  , ctors: Map.empty
  , types
  , typeCtors: Map.empty
  , syns: Map.empty
  , classes
  , instances: []
  , operators: Map.empty
  }

primAllClassesByFqn :: Map String ClassInfo
primAllClassesByFqn =
  foldl
    (\acc mn -> case primModuleInterface mn of
      Nothing -> acc
      Just iface -> foldl (\m c -> Map.insert (modNameKey c.fqn) c m) acc (Array.fromFoldable (Map.values iface.classes))
    )
    Map.empty
    [ [ "Prim", "Row" ], [ "Prim", "RowList" ], [ "Prim", "Symbol" ], [ "Prim", "Int" ], [ "Prim", "TypeError" ], [ "Prim", "Coerce" ] ]

applyImport :: Map String ModuleInterface -> ImportDecl -> ModuleInterface -> ImportedEnv -> ImportedEnv
applyImport depIfaces imp iface ie =
  let
    ieWithInsts = ie
    filtered = filterInterface imp.hiding imp.items iface
    hasOps = Map.size filtered.operators > 0
    -- Ensure every imported operator's underlying target binding & ctor are reachable by qualified lookup
    opTargetQEnv =
      if not hasOps then ieWithInsts.qEnv
      else
        foldl
          (\m o -> qInsert o.targetMod o.targetName o.targetBinding m)
          ieWithInsts.qEnv
          (Array.fromFoldable (Map.values filtered.operators))
    opTargetQCtors =
      if not hasOps then ieWithInsts.qCtors
      else
        foldl
          (\m o ->
            case Map.lookup o.targetName iface.ctors of
              Just ci -> qInsert o.targetMod o.targetName ci m
              Nothing -> case Map.lookup (modNameKey o.targetMod) depIfaces of
                Just targetIface -> case Map.lookup o.targetName targetIface.ctors of
                  Just ci -> qInsert o.targetMod o.targetName ci m
                  Nothing -> m
                Nothing -> m
          )
          ieWithInsts.qCtors
          (Array.fromFoldable (Map.values filtered.operators))
  in
    case imp.alias of
      Just aliasMod ->
        ieWithInsts
          { qEnv = qInsertMap aliasMod filtered.values opTargetQEnv
          , qCtors = qInsertMap aliasMod filtered.ctors opTargetQCtors
          , qTypes = qInsertMap aliasMod filtered.types ieWithInsts.qTypes
          , qSyns = qInsertMap aliasMod filtered.syns ieWithInsts.qSyns
          , qClasses = qInsertMap aliasMod filtered.classes ieWithInsts.qClasses
          , qOps = qInsertMap aliasMod filtered.operators ieWithInsts.qOps
          }
      Nothing ->
        let modKey = imp.moduleName
        in
          ieWithInsts
            { env = if Map.size filtered.values == 0 then ieWithInsts.env else Map.union filtered.values ieWithInsts.env
            , qEnv = qInsertMap modKey filtered.values opTargetQEnv
            , ctors = if Map.size filtered.ctors == 0 then ieWithInsts.ctors else Map.union filtered.ctors ieWithInsts.ctors
            , qCtors = qInsertMap modKey filtered.ctors opTargetQCtors
            , types = if Map.size filtered.types == 0 then ieWithInsts.types else Map.union filtered.types ieWithInsts.types
            , qTypes = qInsertMap modKey filtered.types ieWithInsts.qTypes
            , syns = if Map.size filtered.syns == 0 then ieWithInsts.syns else Map.union filtered.syns ieWithInsts.syns
            , qSyns = qInsertMap modKey filtered.syns ieWithInsts.qSyns
            , classes = if Map.size filtered.classes == 0 then ieWithInsts.classes else Map.union filtered.classes ieWithInsts.classes
            , qClasses = qInsertMap modKey filtered.classes ieWithInsts.qClasses
            , ops = if Map.size filtered.operators == 0 then ieWithInsts.ops else Map.union filtered.operators ieWithInsts.ops
            , qOps = qInsertMap modKey filtered.operators ieWithInsts.qOps
            }

filterInterface :: Boolean -> Maybe (Array ImportItem) -> ModuleInterface -> ModuleInterface
filterInterface isHiding mItems iface = case mItems of
  Nothing -> iface
  Just items ->
    if isHiding then
      let
        hiddenVals = Set.fromFoldable (Array.mapMaybe (\i -> case i of
          ImportValue n -> Just n
          _ -> Nothing) items)
        hiddenOps = Set.fromFoldable (Array.mapMaybe (\i -> case i of
          ImportOp o -> Just o
          _ -> Nothing) items)
        hiddenTypes = Set.fromFoldable (Array.mapMaybe (\i -> case i of
          ImportType n _ -> Just n
          _ -> Nothing) items)
        hiddenClasses = Set.fromFoldable (Array.mapMaybe (\i -> case i of
          ImportClass n -> Just n
          _ -> Nothing) items)
      in
        iface
          { values = Map.filterKeys (\k -> not (Set.member k hiddenVals)) iface.values
          , operators = Map.filterKeys (\k -> not (Set.member k hiddenOps)) iface.operators
          , types = Map.filterKeys (\k -> not (Set.member k hiddenTypes)) iface.types
          , syns = Map.filterKeys (\k -> not (Set.member k hiddenTypes)) iface.syns
          , classes = Map.filterKeys (\k -> not (Set.member k hiddenClasses)) iface.classes
          }
    else
      foldl addItem
        (iface { values = Map.empty, ctors = Map.empty, types = Map.empty, syns = Map.empty, classes = Map.empty, operators = Map.empty })
        items
  where
  addItem acc = case _ of
    ImportValue name ->
      case Map.lookup name iface.values of
        Just b -> acc { values = Map.insert name b acc.values }
        Nothing -> acc
    ImportOp op ->
      case Map.lookup op iface.operators of
        Just o -> acc { operators = Map.insert op o acc.operators }
        Nothing -> acc
    ImportTypeOp op ->
      let
        acc1 = case Map.lookup op iface.syns of
          Just syn -> acc { syns = Map.insert op syn acc.syns }
          Nothing -> acc
        acc2 = case Map.lookup op iface.types of
          Just fqn -> acc1 { types = Map.insert op fqn acc1.types }
          Nothing -> acc1
      in
        case Map.lookup ("type:" <> op) iface.operators of
          Just o -> acc2 { operators = Map.insert ("type:" <> op) o acc2.operators }
          Nothing -> acc2
    ImportClass name ->
      case Map.lookup name iface.classes of
        Just cls -> acc { classes = Map.insert name cls acc.classes }
        Nothing -> acc
    ImportType name mCtors ->
      let
        acc1 = case Map.lookup name iface.types of
          Just fqn -> acc { types = Map.insert name fqn acc.types }
          Nothing -> acc
        acc2 = case Map.lookup name iface.syns of
          Just syn -> acc1 { syns = Map.insert name syn acc1.syns }
          Nothing -> acc1
        ctorNames = case mCtors of
          Nothing -> []
          Just [] -> case Map.lookup name iface.typeCtors of
            Just cs -> cs
            Nothing -> []
          Just cs -> cs
      in
        foldl
          (\a cn -> case Map.lookup cn iface.ctors of
            Just ci -> a { ctors = Map.insert cn ci a.ctors }
            Nothing -> a
          )
          acc2
          ctorNames

-- | Export filtering & ModuleInterface builder (including `module Foo` re-exports).
buildExports
  :: ModuleName
  -> Maybe (Array ExportItem)
  -> Array ImportDecl
  -> Map String ModuleInterface
  -> Map String VarBinding
  -> Map String CtorInfo
  -> Map String (Array String)
  -> Map String (Array String)
  -> Map String TypeSynInfo
  -> Map String ClassInfo
  -> Array InstanceInfo
  -> Map String OpInfo
  -> { exportNames :: Array String, reExports :: Array (Tuple ModuleName (Array String)), interface :: ModuleInterface }
buildExports modName mExports modImports depIfaces vals ctors types typeCtors syns classes instances ops =
  let
    instNames = map (\i -> i.name) instances
  in
    case mExports of
      Nothing ->
        let
          allNames =
            nubStrings
              (Array.fromFoldable (Map.keys ctors)
                <> Array.fromFoldable (Map.keys vals)
                <> instNames)
        in
          { exportNames: allNames
          , reExports: []
          , interface:
              { moduleName: modName
              , values: vals
              , ctors
              , types
              , typeCtors
              , syns
              , classes
              , instances
              , operators: ops
              }
          }
      Just items ->
        let
          mergeReExpMod acc realMod iface =
            let
              reExpNames =
                nubStrings
                  (Array.fromFoldable (Map.keys iface.values)
                    <> Array.fromFoldable (Map.keys iface.ctors))
              isPrim = Array.head realMod == Just "Prim"
              reExports' =
                if isPrim || Array.null reExpNames then acc.reExports
                else
                  let
                    key = modNameKey realMod
                    merged = case Map.lookup key acc.reExports of
                      Just (Tuple _ prev) -> Tuple realMod (nubStrings (prev <> reExpNames))
                      Nothing -> Tuple realMod reExpNames
                  in
                    Map.insert key merged acc.reExports
            in
              acc
                { values = Map.union iface.values acc.values
                , ctors = Map.union iface.ctors acc.ctors
                , types = Map.union iface.types acc.types
                , typeCtors = Map.union iface.typeCtors acc.typeCtors
                , syns = Map.union iface.syns acc.syns
                , classes = Map.union iface.classes acc.classes
                , operators = Map.union iface.operators acc.operators
                , reExports = reExports'
                }

          lookupIface mn = case Map.lookup (modNameKey mn) depIfaces of
            Just i -> Just i
            Nothing -> primModuleInterface mn

          step acc = case _ of
            ExportValue name ->
              case Map.lookup name vals of
                Just b -> acc { values = Map.insert name b acc.values, names = Array.snoc acc.names name }
                Nothing -> acc
            ExportOp op ->
              case Map.lookup op ops of
                Just o -> acc { operators = Map.insert op o acc.operators }
                Nothing -> acc
            ExportTypeOp op ->
              let
                acc1 = case Map.lookup op syns of
                  Just syn -> acc { syns = Map.insert op syn acc.syns }
                  Nothing -> acc
                acc2 = case Map.lookup op types of
                  Just fqn -> acc1 { types = Map.insert op fqn acc1.types }
                  Nothing -> acc1
              in
                case Map.lookup ("type:" <> op) ops of
                  Just o -> acc2 { operators = Map.insert ("type:" <> op) o acc2.operators }
                  Nothing -> acc2
            ExportClass name ->
              case Map.lookup name classes of
                Just cls -> acc { classes = Map.insert name cls acc.classes }
                Nothing -> acc
            ExportModule targetMod ->
              if targetMod == modName then
                let
                  allLocalNames =
                    nubStrings
                      (Array.fromFoldable (Map.keys ctors)
                        <> Array.fromFoldable (Map.keys vals))
                in
                  acc
                    { values = Map.union vals acc.values
                    , ctors = Map.union ctors acc.ctors
                    , types = Map.union types acc.types
                    , typeCtors = Map.union typeCtors acc.typeCtors
                    , syns = Map.union syns acc.syns
                    , classes = Map.union classes acc.classes
                    , operators = Map.union ops acc.operators
                    , names = acc.names <> allLocalNames
                    }
              else
                let
                  matchingImps =
                    Array.filter
                      (\imp -> case imp.alias of
                        Just a -> a == targetMod
                        Nothing -> imp.moduleName == targetMod
                      )
                      modImports
                in
                  if Array.null matchingImps then
                    case lookupIface targetMod of
                      Nothing -> acc
                      Just iface -> mergeReExpMod acc targetMod iface
                  else
                    foldl
                      (\a imp -> case lookupIface imp.moduleName of
                        Nothing -> a
                        Just iface -> mergeReExpMod a imp.moduleName (filterInterface imp.hiding imp.items iface)
                      )
                      acc
                      matchingImps
            ExportType name mCtors ->
              let
                acc1 = case Map.lookup name types of
                  Just fqn -> acc { types = Map.insert name fqn acc.types }
                  Nothing -> acc
                acc2 = case Map.lookup name syns of
                  Just s -> acc1 { syns = Map.insert name s acc1.syns }
                  Nothing -> acc1
                ctorNames = case mCtors of
                  Nothing -> []
                  Just [] -> case Map.lookup name typeCtors of
                    Just cs -> cs
                    Nothing -> []
                  Just cs -> cs
              in
                foldl
                  (\a cn -> case Map.lookup cn ctors of
                    Just ci -> a { ctors = Map.insert cn ci a.ctors, names = Array.snoc a.names cn }
                    Nothing -> a
                  )
                  acc2
                  ctorNames
          res =
            foldl step
              { values: Map.empty, ctors: Map.empty, types: Map.empty, typeCtors, syns: Map.empty, classes: Map.empty, instances, operators: Map.empty, names: [], reExports: Map.empty }
              items
        in
          { exportNames: nubStrings (res.names <> instNames)
          , reExports: Array.fromFoldable (Map.values res.reExports)
          , interface:
              { moduleName: modName
              , values: res.values
              , ctors: res.ctors
              , types: res.types
              , typeCtors: res.typeCtors
              , syns: res.syns
              , classes: res.classes
              , instances: res.instances
              , operators: res.operators
              }
          }

-- | Verify PureScript's transitive export rule (`TransitiveExportError`):
-- | when a module specifies an explicit export list, no exported local value,
-- | exported data/newtype constructor, exported type synonym, or exported type
-- | class may reference an unexported type, type synonym (from another exported
-- | synonym), or type class defined in the same module.
checkTransitiveExports
  :: SourceSpan
  -> ModuleName
  -> Map String (Array String)
  -> Map String (Array String)
  -> Map String TypeSynInfo
  -> Array { name :: String, vars :: Array String, body :: TypeExpr }
  -> Array ClassInfo
  -> Map String VarBinding
  -> Map String CtorInfo
  -> ModuleInterface
  -> Either String Unit
checkTransitiveExports modSpan modName localTypesPre localTypeCtorsExact localSyns0 synDeclsRaw localClassInfos localValueBindings localCtorMap iface =
  let
    localTypeFqnToName :: Map String String
    localTypeFqnToName =
      foldl
        (\m (Tuple nm fqn) -> Map.insert (modNameKey fqn) nm m)
        Map.empty
        (Map.toUnfoldable localTypesPre :: Array (Tuple String (Array String)))

    localClassFqnToName :: Map String String
    localClassFqnToName =
      foldl
        (\m cls -> Map.insert (modNameKey cls.fqn) cls.name m)
        Map.empty
        localClassInfos

    localClassNameToFqn :: Map String String
    localClassNameToFqn =
      foldl
        (\m cls -> Map.insert cls.name (modNameKey cls.fqn) m)
        Map.empty
        localClassInfos

    localSynNames :: Set String
    localSynNames = Set.fromFoldable (Array.fromFoldable (Map.keys localSyns0))

    exportedTypeFqns :: Set String
    exportedTypeFqns =
      Set.fromFoldable (map modNameKey (Array.fromFoldable (Map.values iface.types)))

    exportedSynNames :: Set String
    exportedSynNames = Set.fromFoldable (Array.fromFoldable (Map.keys iface.syns))

    exportedClassFqns :: Set String
    exportedClassFqns =
      Set.fromFoldable (map (\c -> modNameKey c.fqn) (Array.fromFoldable (Map.values iface.classes)))

    exportedValNames :: Set String
    exportedValNames = Set.fromFoldable (Array.fromFoldable (Map.keys iface.values))

    collectTyRefs :: Ty -> { adts :: Set String, classes :: Set String } -> { adts :: Set String, classes :: Set String }
    collectTyRefs ty acc = case ty of
      TAdt fqn args ->
        foldl (\a x -> collectTyRefs x a) (acc { adts = Set.insert (modNameKey fqn) acc.adts }) args
      TArray e -> collectTyRefs e acc
      TApp c args -> foldl (\a x -> collectTyRefs x a) (collectTyRefs c acc) args
      TFunc a b -> collectTyRefs b (collectTyRefs a acc)
      TRecord r -> collectTyRefs r acc
      TRow fs mTail ->
        let acc1 = foldl (\a (Tuple _ t) -> collectTyRefs t a) acc fs
        in case mTail of
          Nothing -> acc1
          Just tl -> collectTyRefs tl acc1
      TForall _ _ b -> collectTyRefs b acc
      TConstrained cs b ->
        let
          acc1 =
            foldl
              (\a c ->
                foldl (\a2 x -> collectTyRefs x a2) (a { classes = Set.insert (modNameKey c.classFqn) a.classes }) c.args
              )
              acc
              cs
        in
          collectTyRefs b acc1
      _ -> acc

    emptyRefs = { adts: Set.empty, classes: Set.empty }

    collectSchemeRefs :: Scheme -> { adts :: Set String, classes :: Set String }
    collectSchemeRefs sc =
      let
        acc1 =
          foldl
            (\a c ->
              foldl (\a2 x -> collectTyRefs x a2) (a { classes = Set.insert (modNameKey c.classFqn) a.classes }) c.args
            )
            emptyRefs
            sc.constraints
      in
        collectTyRefs sc.ty acc1

    missingFromRefs :: { adts :: Set String, classes :: Set String } -> Array String
    missingFromRefs refs =
      let
        missTypes =
          Array.mapMaybe
            (\k ->
              if Set.member k exportedTypeFqns then Nothing
              else Map.lookup k localTypeFqnToName
            )
            (Array.fromFoldable refs.adts)
        missClasses =
          Array.mapMaybe
            (\k ->
              if Set.member k exportedClassFqns then Nothing
              else map (\nm -> "class " <> nm) (Map.lookup k localClassFqnToName)
            )
            (Array.fromFoldable refs.classes)
      in
        nubStrings (missTypes <> missClasses)

    collectTypeExprMissing :: TypeExpr -> Array String -> Array String
    collectTypeExprMissing te acc = case te of
      TyCon _ mMod nm ->
        if mMod == Nothing || mMod == Just modName then
          let
            acc1 = case Map.lookup nm localTypesPre of
              Just fqn | not (Set.member (modNameKey fqn) exportedTypeFqns) -> Array.snoc acc nm
              _ -> acc
            acc2 =
              if Set.member nm localSynNames && not (Set.member nm exportedSynNames) then
                Array.snoc acc1 nm
              else
                acc1
          in
            acc2
        else
          acc
      TyApp _ f x -> collectTypeExprMissing x (collectTypeExprMissing f acc)
      TyOp _ l mMod op r ->
        let
          acc0 = collectTypeExprMissing r (collectTypeExprMissing l acc)
        in
          if mMod == Nothing || mMod == Just modName then
            if Set.member op localSynNames && not (Set.member op exportedSynNames) then
              Array.snoc acc0 op
            else
              acc0
          else
            acc0
      TyKinded _ a b -> collectTypeExprMissing b (collectTypeExprMissing a acc)
      TyArrow _ a b -> collectTypeExprMissing b (collectTypeExprMissing a acc)
      TyForall _ _ b -> collectTypeExprMissing b acc
      TyConstrained _ cs b ->
        let
          acc1 =
            foldl
              (\a c ->
                let
                  a1 =
                    if c.classMod == Nothing || c.classMod == Just modName then
                      case Map.lookup c.className localClassNameToFqn of
                        Just fqnKey | not (Set.member fqnKey exportedClassFqns) -> Array.snoc a ("class " <> c.className)
                        _ -> a
                    else
                      a
                in
                  foldl (\a2 arg -> collectTypeExprMissing arg a2) a1 c.args
              )
              acc
              cs
        in
          collectTypeExprMissing b acc1
      TyRecord _ fs mTl ->
        let acc1 = foldl (\a (Tuple _ t) -> collectTypeExprMissing t a) acc fs
        in case mTl of
          Nothing -> acc1
          Just tl -> collectTypeExprMissing tl acc1
      TyRow _ fs mTl ->
        let acc1 = foldl (\a (Tuple _ t) -> collectTypeExprMissing t a) acc fs
        in case mTl of
          Nothing -> acc1
          Just tl -> collectTypeExprMissing tl acc1
      _ -> acc

    reportIfMissing :: String -> Array String -> Either String Unit
    reportIfMissing subject miss0 =
      let miss = nubStrings miss0
      in
        if Array.null miss then Right unit
        else
          Left
            (typeErr modSpan
              ("An export for " <> subject <> " requires the following to also be exported: " <> intercalate ", " miss))

    checkValues :: Either String Unit
    checkValues =
      foldl
        (\acc (Tuple valName b) -> case acc of
          Left err -> Left err
          Right _ ->
            if not (Map.member valName localValueBindings) then Right unit
            else reportIfMissing valName (missingFromRefs (collectSchemeRefs b.scheme))
        )
        (Right unit)
        (Map.toUnfoldable iface.values :: Array (Tuple String VarBinding))

    checkCtors :: Either String Unit
    checkCtors =
      foldl
        (\acc (Tuple ctorName ci) -> case acc of
          Left err -> Left err
          Right _ ->
            if not (Map.member ctorName localCtorMap) then Right unit
            else
              let
                refs = foldl (\a ft -> collectTyRefs ft a) (collectSchemeRefs ci.scheme) ci.fieldTypes
              in
                reportIfMissing (qualifiedIdent ci.typeName) (missingFromRefs refs)
        )
        (Right unit)
        (Map.toUnfoldable iface.ctors :: Array (Tuple String CtorInfo))

    checkSyns :: Either String Unit
    checkSyns =
      foldl
        (\acc sd -> case acc of
          Left err -> Left err
          Right _ ->
            if not (Set.member sd.name exportedSynNames) then Right unit
            else
              let
                rawMiss = collectTypeExprMissing sd.body []
                tyMiss = case Map.lookup sd.name localSyns0 of
                  Just synInfo -> missingFromRefs (collectTyRefs synInfo.bodyTy emptyRefs)
                  Nothing -> []
              in
                reportIfMissing sd.name (rawMiss <> tyMiss)
        )
        (Right unit)
        synDeclsRaw

    checkClasses :: Either String Unit
    checkClasses =
      foldl
        (\acc cls -> case acc of
          Left err -> Left err
          Right _ ->
            if not (Set.member (modNameKey cls.fqn) exportedClassFqns) then Right unit
            else
              let
                missMethods =
                  Array.mapMaybe
                    (\(Tuple mName _) -> if Set.member mName exportedValNames then Nothing else Just mName)
                    cls.methods
                supRefs =
                  foldl
                    (\a c ->
                      foldl (\a2 x -> collectTyRefs x a2) (a { classes = Set.insert (modNameKey c.classFqn) a.classes }) c.args
                    )
                    emptyRefs
                    cls.superclasses
                allRefs =
                  foldl (\a (Tuple _ mTy) -> collectTyRefs mTy a) supRefs cls.methods
              in
                reportIfMissing ("class " <> cls.name) (missMethods <> missingFromRefs allRefs)
        )
        (Right unit)
        localClassInfos
    checkDataConstructors :: Either String Unit
    checkDataConstructors =
      foldl
        (\acc (Tuple typeName allCtors) -> case acc of
          Left err -> Left err
          Right _ ->
            let
              isExportedLocalCtor c =
                case Map.lookup c iface.ctors of
                  Just ci -> ci.typeName == Qualified (Just modName) typeName
                  Nothing -> false
              exportedCtors = Array.filter isExportedLocalCtor allCtors
              missingCtors = Array.filter (\c -> not (isExportedLocalCtor c)) allCtors
            in
              if Array.null exportedCtors || Array.null missingCtors then Right unit
              else
                Left
                  (typeErr modSpan
                    ("The data type " <> typeName <> " cannot be exported without its sibling data constructors: " <> intercalate ", " missingCtors))
        )
        (Right unit)
        (Map.toUnfoldable localTypeCtorsExact :: Array (Tuple String (Array String)))
  in do
    _ <- checkValues
    _ <- checkCtors
    _ <- checkDataConstructors
    _ <- checkSyns
    checkClasses

-- | Declaration extractors.

extractForeignData :: Decl -> Maybe String
extractForeignData = case _ of
  DeclForeignData _ name _ -> Just name
  _ -> Nothing

extractTypeSyn :: Decl -> Maybe { name :: String, vars :: Array String, body :: TypeExpr }
extractTypeSyn = case _ of
  DeclTypeSynonym _ name vars body -> Just { name, vars, body }
  _ -> Nothing

extractData :: Decl -> Maybe { span :: SourceSpan, name :: String, vars :: Array String, ctors :: Array DataCtorDecl }
extractData = case _ of
  DeclData span name vars ctors -> Just { span, name, vars, ctors }
  _ -> Nothing

extractNewtype :: Decl -> Maybe { span :: SourceSpan, name :: String, vars :: Array String, ctorName :: String, field :: TypeExpr }
extractNewtype = case _ of
  DeclNewtype span name vars ctorName field -> Just { span, name, vars, ctorName, field }
  _ -> Nothing

extractClass :: Decl -> Maybe { span :: SourceSpan, supers :: Array ConstraintExpr, name :: String, vars :: Array String, fundeps :: Array FunDep, members :: Array ClassMemberDecl }
extractClass = case _ of
  DeclClass span supers name vars fundeps members -> Just { span, supers, name, vars, fundeps, members }
  _ -> Nothing

type RawDeriveDecl =
  { span :: SourceSpan
  , isNewtype :: Boolean
  , name :: String
  , constraints :: Array ConstraintExpr
  , classMod :: Maybe ModuleName
  , className :: String
  , args :: Array TypeExpr
  , chainId :: Int
  , chainIndex :: Int
  }

-- | Collect explicit and derived instance declarations in source order,
-- | assigning per-module `(chainId, chainIndex)` across contiguous `else` chains.
extractInstAndDeriveDecls :: Array Decl -> Array (Either RawInstanceDecl RawDeriveDecl)
extractInstAndDeriveDecls decls =
  (foldl step { out: [], nextChainId: 0, curChain: Nothing } decls).out
  where
  allocChain isElse st =
    case isElse, st.curChain of
      true, Just prev ->
        { chainId: prev.chainId
        , chainIndex: prev.nextIdx
        , nextChainId: st.nextChainId
        , curChain: Just { chainId: prev.chainId, nextIdx: prev.nextIdx + 1 }
        }
      _, _ ->
        { chainId: st.nextChainId
        , chainIndex: 0
        , nextChainId: st.nextChainId + 1
        , curChain: Just { chainId: st.nextChainId, nextIdx: 1 }
        }
  step st = case _ of
    DeclInstance span isElse name constraints classMod className args methods ->
      let c = allocChain isElse st
      in
        { out: Array.snoc st.out
            (Left
              { span
              , isNewtypeDerive: false
              , name
              , constraints
              , classMod
              , className
              , args
              , methods
              , chainId: c.chainId
              , chainIndex: c.chainIndex
              })
        , nextChainId: c.nextChainId
        , curChain: c.curChain
        }
    DeclDerive span isElse isNewtype name constraints classMod className args ->
      let c = allocChain isElse st
      in
        { out: Array.snoc st.out
            (Right
              { span
              , isNewtype
              , name
              , constraints
              , classMod
              , className
              , args
              , chainId: c.chainId
              , chainIndex: c.chainIndex
              })
        , nextChainId: c.nextChainId
        , curChain: c.curChain
        }
    _ -> st { curChain = Nothing }

-- | Expand `derive [newtype] instance ...` into a `RawInstanceDecl`.
expandDeriveDecl
  :: TypeLowerCtx
  -> Map String ClassInfo
  -> InstanceIndex
  -> Array { span :: SourceSpan, name :: String, vars :: Array String, ctors :: Array DataCtorDecl }
  -> Array { span :: SourceSpan, name :: String, vars :: Array String, ctorName :: String, field :: TypeExpr }
  -> RawDeriveDecl
  -> Either String RawInstanceDecl
expandDeriveDecl typeCtx allClassesByFqn deriveInstances dataDecls ntDecls drv =
  if drv.isNewtype then
    Right
      { span: drv.span
      , isNewtypeDerive: true
      , name: drv.name
      , constraints: drv.constraints
      , classMod: drv.classMod
      , className: drv.className
      , args: drv.args
      , methods: []
      , chainId: drv.chainId
      , chainIndex: drv.chainIndex
      }
  else if drv.className == "Eq1" then
    Right
      { span: drv.span
      , isNewtypeDerive: false
      , name: drv.name
      , constraints: drv.constraints
      , classMod: drv.classMod
      , className: drv.className
      , args: drv.args
      , methods: [ deriveEq1Method drv.span ]
      , chainId: drv.chainId
      , chainIndex: drv.chainIndex
      }
  else if drv.className == "Ord1" then
    Right
      { span: drv.span
      , isNewtypeDerive: false
      , name: drv.name
      , constraints: drv.constraints
      , classMod: drv.classMod
      , className: drv.className
      , args: drv.args
      , methods: [ deriveOrd1Method drv.span ]
      , chainId: drv.chainId
      , chainIndex: drv.chainIndex
      }
  else if drv.className == "Newtype" then do
    case drv.args of
      [ ntHeadTy, _ ] -> do
        let Tuple baseTy headArgs = unwindTypeApp ntHeadTy []
        typeName <- case baseTy of
          TyCon _ Nothing n -> Right n
          _ -> Left (typeErr drv.span "derive instance Newtype requires a local newtype")
        nt <- case Array.find (\n -> n.name == typeName) ntDecls of
          Just found -> Right found
          Nothing -> Left (typeErr drv.span ("derive instance Newtype requires a local newtype: " <> typeName))
        let
          subMap = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip nt.vars headArgs)
          fieldSubst = substTypeExpr subMap nt.field
        Right
          { span: drv.span
          , isNewtypeDerive: false
          , name: drv.name
          , constraints: drv.constraints
          , classMod: drv.classMod
          , className: drv.className
          , args: [ ntHeadTy, fieldSubst ]
          , methods: []
          , chainId: drv.chainId
          , chainIndex: drv.chainIndex
          }
      _ -> Left (typeErr drv.span "derive instance Newtype expects 2 type arguments")
  else if drv.className == "Generic" then do
    case drv.args of
      [ headTy, _ ] -> do
        let Tuple baseTy headArgs = unwindTypeApp headTy []
        typeName <- case baseTy of
          TyCon _ Nothing n -> Right n
          _ -> Left (typeErr drv.span "derive instance Generic requires a local data/newtype declaration")
        typeDecl <- case Array.find (\d -> d.name == typeName) dataDecls of
          Just d -> Right { vars: d.vars, ctors: map (\c -> { name: c.name, fields: c.fields }) d.ctors }
          Nothing -> case Array.find (\nt -> nt.name == typeName) ntDecls of
            Just nt -> Right { vars: nt.vars, ctors: [ { name: nt.ctorName, fields: [ nt.field ] } ] }
            Nothing -> Left (typeErr drv.span ("cannot derive Generic for unknown local type: " <> typeName))
        let
          subMap = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip typeDecl.vars headArgs)
          instCtors = map (\c -> { name: c.name, fields: map (substTypeExpr subMap) c.fields }) typeDecl.ctors
          repTy = deriveGenericRepType drv.span instCtors
          methods = deriveGenericMethods drv.span instCtors
        Right
          { span: drv.span
          , isNewtypeDerive: false
          , name: drv.name
          , constraints: drv.constraints
          , classMod: drv.classMod
          , className: drv.className
          , args: [ headTy, repTy ]
          , methods
          , chainId: drv.chainId
          , chainIndex: drv.chainIndex
          }
      _ -> Left (typeErr drv.span "derive instance Generic expects 2 type arguments")
  else do
    headTy <- case drv.args of
      [ single ] -> Right single
      _ -> Left (typeErr drv.span ("derive instance " <> drv.className <> " expects exactly 1 type argument"))
    loweredHead <- lowerTypeExpr typeCtx Set.empty Set.empty headTy
    Tuple typeName headArgs <- case loweredHead of
      TAdt fqn args -> case Array.unsnoc fqn of
        Just { init, last } | init == typeCtx.modName -> Right (Tuple last args)
        _ -> Left (typeErr drv.span ("derive instance " <> drv.className <> " requires a local data/newtype declaration"))
      _ -> Left (typeErr drv.span ("derive instance " <> drv.className <> " requires a local data/newtype declaration"))
    typeDecl <- case Array.find (\d -> d.name == typeName) dataDecls of
      Just d -> Right { vars: d.vars, ctors: map (\c -> { name: c.name, fields: c.fields }) d.ctors }
      Nothing -> case Array.find (\nt -> nt.name == typeName) ntDecls of
        Just nt -> Right { vars: nt.vars, ctors: [ { name: nt.ctorName, fields: [ nt.field ] } ] }
        Nothing -> Left (typeErr drv.span ("cannot derive " <> drv.className <> " for unknown local type: " <> typeName))
    drvCs <- traverseEither (lowerConstraintExpr typeCtx Set.empty Set.empty) drv.constraints
    let
      ctorArities = map (\c -> { name: c.name, arity: Array.length c.fields }) typeDecl.ctors
      drvGivens :: Array GivenDict
      drvGivens =
        Array.mapWithIndex
          (\i c -> { constraint: c, expr: Var (emptyAnn drv.span) (Qualified Nothing ("$dg_" <> show i)) })
          drvCs
      probeCache = emptyDictCacheWithOpts true purePerfOps [] Map.empty
      canSolveClass :: Array String -> Ty -> Boolean
      canSolveClass classFqn argTy =
        case solveConstraintCached drv.span emptySubst Map.empty allClassesByFqn drvGivens deriveInstances Set.empty { classFqn, args: [ argTy ] } probeCache of
          Right _ -> true
          Left _ -> false
      lowerCtorsFor :: Int -> Either String (Array { name :: String, fields :: Array Ty })
      lowerCtorsFor dropCount =
        let
          totalVars = Array.length typeDecl.vars
          keptCount = totalVars - dropCount
        in
          if keptCount < 0 then
            Left (typeErr drv.span ("cannot derive " <> drv.className <> " for type with too few type parameters: " <> typeName))
          else
            let
              boundVars = Set.fromFoldable typeDecl.vars
              keptVars = Array.slice 0 keptCount typeDecl.vars
              targetVars = Array.slice keptCount totalVars typeDecl.vars
              sub0 = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip keptVars headArgs)
              subMap =
                foldl
                  (\m (Tuple idx v) -> Map.insert v (TRigid ("$drv_" <> show idx)) m)
                  sub0
                  (Array.mapWithIndex Tuple targetVars)
            in
              traverseEither
                (\c -> do
                  fields' <- traverseEither (lowerTypeExpr typeCtx boundVars Set.empty) c.fields
                  Right { name: c.name, fields: map (substRigid subMap) fields' }
                )
                typeDecl.ctors
    methods <- case drv.className of
      "Eq" -> Right [ deriveEqMethod drv.span ctorArities ]
      "Ord" -> Right [ deriveOrdMethod drv.span ctorArities ]
      "Eq1" -> Right [ deriveEq1Method drv.span ]
      "Ord1" -> Right [ deriveOrd1Method drv.span ]
      "Functor" -> do
        lowered <- lowerCtorsFor 1
        m <- deriveMapperMethod canSolveClass drv.span "map" [ "$f" ]
          [ { var: "$drv_0", pol: PolCovariant, fn: ExprVar drv.span Nothing "$f" } ]
          lowered
        Right [ m ]
      "Contravariant" -> do
        lowered <- lowerCtorsFor 1
        m <- deriveMapperMethod canSolveClass drv.span "cmap" [ "$f" ]
          [ { var: "$drv_0", pol: PolContravariant, fn: ExprVar drv.span Nothing "$f" } ]
          lowered
        Right [ m ]
      "Bifunctor" -> do
        lowered <- lowerCtorsFor 2
        m <- deriveMapperMethod canSolveClass drv.span "bimap" [ "$f", "$g" ]
          [ { var: "$drv_0", pol: PolCovariant, fn: ExprVar drv.span Nothing "$f" }
          , { var: "$drv_1", pol: PolCovariant, fn: ExprVar drv.span Nothing "$g" }
          ]
          lowered
        Right [ m ]
      "Profunctor" -> do
        lowered <- lowerCtorsFor 2
        m <- deriveMapperMethod canSolveClass drv.span "dimap" [ "$f", "$g" ]
          [ { var: "$drv_0", pol: PolContravariant, fn: ExprVar drv.span Nothing "$f" }
          , { var: "$drv_1", pol: PolCovariant, fn: ExprVar drv.span Nothing "$g" }
          ]
          lowered
        Right [ m ]
      "Foldable" -> do
        lowered <- lowerCtorsFor 1
        Right (deriveFoldableLike false canSolveClass drv.span [ { var: "$drv_0", fn: ExprVar drv.span Nothing "$f" } ] lowered)
      "Bifoldable" -> do
        lowered <- lowerCtorsFor 2
        Right
          (deriveFoldableLike true canSolveClass drv.span
            [ { var: "$drv_0", fn: ExprVar drv.span Nothing "$f" }
            , { var: "$drv_1", fn: ExprVar drv.span Nothing "$g" }
            ]
            lowered)
      "Traversable" -> do
        lowered <- lowerCtorsFor 1
        Right (deriveTraversableLike false canSolveClass drv.span [ "$drv_0" ] lowered)
      "Bitraversable" -> do
        lowered <- lowerCtorsFor 2
        Right (deriveTraversableLike true canSolveClass drv.span [ "$drv_0", "$drv_1" ] lowered)
      other -> Left (typeErr drv.span ("unsupported derive instance class: " <> other))
    Right
      { span: drv.span
      , isNewtypeDerive: false
      , name: drv.name
      , constraints: drv.constraints
      , classMod: drv.classMod
      , className: drv.className
      , args: drv.args
      , methods
      , chainId: drv.chainId
      , chainIndex: drv.chainIndex
      }

deriveEq1Method :: SourceSpan -> InstanceMethodDecl
deriveEq1Method sp =
  { span: sp
  , name: "eq1"
  , params: []
  , body: ExprVar sp Nothing "eq"
  , whereBinds: []
  }

deriveOrd1Method :: SourceSpan -> InstanceMethodDecl
deriveOrd1Method sp =
  { span: sp
  , name: "compare1"
  , params: []
  , body: ExprVar sp Nothing "compare"
  , whereBinds: []
  }

deriveGenericRepType :: SourceSpan -> Array { name :: String, fields :: Array TypeExpr } -> TypeExpr
deriveGenericRepType sp ctors =
  let
    repMod = Just [ "Data", "Generic", "Rep" ]
    repCon n = TyCon sp repMod n
    repFields fs = case Array.uncons fs of
      Nothing -> repCon "NoArguments"
      Just { head: f, tail: rest } ->
        let argTy = TyApp sp (repCon "Argument") f
        in
          if Array.null rest then argTy
          else TyApp sp (TyApp sp (repCon "Product") argTy) (repFields rest)
    repCtor c =
      TyApp sp (TyApp sp (repCon "Constructor") (TyString sp c.name)) (repFields c.fields)
    repSum cs = case Array.uncons cs of
      Nothing -> repCon "NoConstructors"
      Just { head: c, tail: rest } ->
        let cTy = repCtor c
        in
          if Array.null rest then cTy
          else TyApp sp (TyApp sp (repCon "Sum") cTy) (repSum rest)
  in
    repSum ctors

deriveGenericMethods :: SourceSpan -> Array { name :: String, fields :: Array TypeExpr } -> Array InstanceMethodDecl
deriveGenericMethods sp ctors =
  let
    repMod = Just [ "Data", "Generic", "Rep" ]
    total = Array.length ctors

    wrapInrExpr n e =
      if n <= 0 then e
      else ExprApp sp (ExprCtor sp repMod "Inr") (wrapInrExpr (n - 1) e)

    wrapInrPat n p =
      if n <= 0 then p
      else PatCtor sp repMod "Inr" [ wrapInrPat (n - 1) p ]

    fieldsExpr vs = case Array.uncons vs of
      Nothing -> ExprCtor sp repMod "NoArguments"
      Just { head: v, tail: rest } ->
        let a = ExprApp sp (ExprCtor sp repMod "Argument") (ExprVar sp Nothing v)
        in
          if Array.null rest then a
          else ExprApp sp (ExprApp sp (ExprCtor sp repMod "Product") a) (fieldsExpr rest)

    fieldsPat vs = case Array.uncons vs of
      Nothing -> PatCtor sp repMod "NoArguments" []
      Just { head: v, tail: rest } ->
        let a = PatCtor sp repMod "Argument" [ PatVar sp v ]
        in
          if Array.null rest then a
          else PatCtor sp repMod "Product" [ a, fieldsPat rest ]

    mkFromBranch idx c =
      let
        vars = mkNames "$g" (Array.length c.fields)
        pat = PatCtor sp Nothing c.name (map (PatVar sp) vars)
        ctorExpr = ExprApp sp (ExprCtor sp repMod "Constructor") (fieldsExpr vars)
        tagged = if idx + 1 < total then ExprApp sp (ExprCtor sp repMod "Inl") ctorExpr else ctorExpr
        body = wrapInrExpr idx tagged
      in
        { span: sp, binders: [ pat ], guards: [], body: Just body }

    mkToBranch idx c =
      let
        vars = mkNames "$g" (Array.length c.fields)
        ctorPat = PatCtor sp repMod "Constructor" [ fieldsPat vars ]
        taggedPat = if idx + 1 < total then PatCtor sp repMod "Inl" [ ctorPat ] else ctorPat
        pat = wrapInrPat idx taggedPat
        body = foldl (ExprApp sp) (ExprCtor sp Nothing c.name) (map (ExprVar sp Nothing) vars)
      in
        { span: sp, binders: [ pat ], guards: [], body: Just body }

    fromMethod =
      { span: sp
      , name: "from"
      , params: [ PatVar sp "$x" ]
      , body:
          if total == 0 then
            ExprApp sp (ExprVar sp repMod "from") (ExprVar sp Nothing "$x")
          else
            ExprCase sp [ ExprVar sp Nothing "$x" ] (Array.mapWithIndex mkFromBranch ctors)
      , whereBinds: []
      }

    toMethod =
      { span: sp
      , name: "to"
      , params: [ PatVar sp "$x" ]
      , body:
          if total == 0 then
            ExprApp sp (ExprVar sp repMod "to") (ExprVar sp Nothing "$x")
          else
            ExprCase sp [ ExprVar sp Nothing "$x" ] (Array.mapWithIndex mkToBranch ctors)
      , whereBinds: []
      }
  in
    [ fromMethod, toMethod ]

data DerivePolarity
  = PolCovariant
  | PolContravariant

derive instance eqDerivePolarity :: Eq DerivePolarity

flipPolarity :: DerivePolarity -> DerivePolarity
flipPolarity = case _ of
  PolCovariant -> PolContravariant
  PolContravariant -> PolCovariant

type MapperTarget =
  { var :: String
  , pol :: DerivePolarity
  , fn :: SurfaceExpr
  }

tyMentionsAnyRigid :: Set String -> Ty -> Boolean
tyMentionsAnyRigid vars =
  if Set.isEmpty vars then \_ -> false
  else go vars
  where
  go vs = case _ of
    TRigid n -> Set.member n vs
    TArray t -> go vs t
    TFunc a b -> go vs a || go vs b
    TAdt _ args -> Array.any (go vs) args
    TApp f args -> go vs f || Array.any (go vs) args
    TRecord r -> go vs r
    TRow fs mTail ->
      Array.any (\(Tuple _ t) -> go vs t) fs || case mTail of
        Nothing -> false
        Just t -> go vs t
    TForall bound _ body ->
      let vs' = foldl (\s b -> Set.delete b s) vs bound
      in if Set.isEmpty vs' then false else go vs' body
    TConstrained cs body -> Array.any (\c -> Array.any (go vs) c.args) cs || go vs body
    _ -> false

splitTyAppForDerive :: Ty -> Maybe { unaryHead :: Ty, binaryHead :: Maybe Ty, args :: Array Ty }
splitTyAppForDerive = case _ of
  TAdt fqn args ->
    let n = Array.length args
    in
      if n == 0 then Nothing
      else
        Just
          { unaryHead: TAdt fqn (Array.slice 0 (n - 1) args)
          , binaryHead: if n >= 2 then Just (TAdt fqn (Array.slice 0 (n - 2) args)) else Nothing
          , args
          }
  TApp head args ->
    let n = Array.length args
    in
      if n == 0 then Nothing
      else
        let
          mkApp xs = if Array.null xs then head else TApp head xs
        in
          Just
            { unaryHead: mkApp (Array.slice 0 (n - 1) args)
            , binaryHead: if n >= 2 then Just (mkApp (Array.slice 0 (n - 2) args)) else Nothing
            , args
            }
  _ -> Nothing

deriveMapperMethod
  :: (Array String -> Ty -> Boolean)
  -> SourceSpan
  -> String
  -> Array String
  -> Array MapperTarget
  -> Array { name :: String, fields :: Array Ty }
  -> Either String InstanceMethodDecl
deriveMapperMethod canSolveClass sp methodName fnParams initTargets ctors = do
  let
    idLam = ExprLam sp [ PatVar sp "$id" ] (ExprVar sp Nothing "$id")
    targetSet ts = Set.fromFoldable (map _.var ts)
    dropTargets vs ts = Array.filter (\t -> not (Array.elem t.var vs)) ts
    mentions ts ty = tyMentionsAnyRigid (targetSet ts) ty

    orTry :: Either String (Maybe SurfaceExpr) -> (Unit -> Either String (Maybe SurfaceExpr)) -> Either String (Maybe SurfaceExpr)
    orTry first next = case first of
      Right r -> Right r
      Left _ -> next unit

    applyMapper :: Int -> DerivePolarity -> Array MapperTarget -> Ty -> SurfaceExpr -> Either String SurfaceExpr
    applyMapper d pol targets fty valExpr =
      if not (mentions targets fty) then
        Right valExpr
      else case fty of
        TRigid n -> case Array.find (\t -> t.var == n) targets of
          Just t | t.pol == pol -> Right (ExprApp sp t.fn valExpr)
          Just _ -> Left (typeErr sp ("variance mismatch while deriving " <> methodName))
          Nothing -> Right valExpr
        TForall vs _ body ->
          applyMapper d pol (dropTargets vs targets) body valExpr
        TConstrained _ body ->
          applyMapper d pol targets body valExpr
        TFunc dom cod -> do
          let argName = "$arg" <> show d
          domArg <- applyMapper (d + 1) (flipPolarity pol) targets dom (ExprVar sp Nothing argName)
          codRes <- applyMapper (d + 1) pol targets cod (ExprApp sp valExpr domArg)
          Right (ExprLam sp [ PatVar sp argName ] codRes)
        TRecord (TRow fs Nothing) -> do
          fs' <- traverseEither
            (\(Tuple k ft) -> do
              v' <- applyMapper (d + 1) pol targets ft (ExprAccess sp valExpr k)
              Right (Tuple k v')
            )
            fs
          Right (ExprRecord sp fs')
        TRecord (TRow fs (Just _)) -> do
          updates <- foldl
            (\acc (Tuple k ft) -> case acc of
              Left err -> Left err
              Right us ->
                if mentions targets ft then do
                  v' <- applyMapper (d + 1) pol targets ft (ExprAccess sp valExpr k)
                  Right (Array.snoc us (Tuple k v'))
                else
                  Right us
            )
            (Right [])
            fs
          Right (if Array.null updates then valExpr else ExprRecordUpdate sp valExpr updates)
        _ -> do
          mFn <- buildMapperFn d pol targets fty
          case mFn of
            Nothing -> Right valExpr
            Just fn -> Right (ExprApp sp fn valExpr)

    buildMapperFn :: Int -> DerivePolarity -> Array MapperTarget -> Ty -> Either String (Maybe SurfaceExpr)
    buildMapperFn d pol targets fty =
      if not (mentions targets fty) then
        Right Nothing
      else case fty of
        TRigid n -> case Array.find (\t -> t.var == n) targets of
          Just t | t.pol == pol -> Right (Just t.fn)
          Just _ -> Left (typeErr sp ("variance mismatch while deriving " <> methodName))
          Nothing -> Right Nothing
        TForall vs _ body ->
          buildMapperFn d pol (dropTargets vs targets) body
        TConstrained _ body ->
          buildMapperFn d pol targets body
        TArray inner -> do
          mInner <- buildMapperFn (d + 1) pol targets inner
          case mInner of
            Nothing -> Right Nothing
            Just fn -> Right (Just (ExprApp sp (ExprVar sp (Just [ "Data", "Functor" ]) "map") fn))
        _ -> case splitTyAppForDerive fty of
          Just { unaryHead, binaryHead, args } ->
            let
              n = Array.length args
              prefixArgs = if n >= 2 then Array.slice 0 (n - 2) args else []
              mPenult = if n >= 2 then Array.index args (n - 2) else Nothing
              mLast = Array.index args (n - 1)
              penultMentions = case mPenult of
                Just p -> mentions targets p
                Nothing -> false
              tryFunctor =
                if penultMentions then Left "penultimate mentions target"
                else case mLast of
                  Just lastArg | canSolveClass [ "Data", "Functor", "Functor" ] unaryHead -> do
                    mFn <- buildMapperFn (d + 1) pol targets lastArg
                    case mFn of
                      Nothing -> Right Nothing
                      Just fn -> Right (Just (ExprApp sp (ExprVar sp (Just [ "Data", "Functor" ]) "map") fn))
                  _ -> Left "no Functor"
              tryContra =
                if penultMentions then Left "penultimate mentions target"
                else case mLast of
                  Just lastArg | canSolveClass [ "Data", "Functor", "Contravariant", "Contravariant" ] unaryHead -> do
                    mFn <- buildMapperFn (d + 1) (flipPolarity pol) targets lastArg
                    case mFn of
                      Nothing -> Right Nothing
                      Just fn -> Right (Just (ExprApp sp (ExprVar sp (Just [ "Data", "Functor", "Contravariant" ]) "cmap") fn))
                  _ -> Left "no Contravariant"
              tryBi = case Tuple binaryHead (Tuple mPenult mLast) of
                Tuple (Just bHead) (Tuple (Just pArg) (Just lArg)) | canSolveClass [ "Data", "Bifunctor", "Bifunctor" ] bHead -> do
                  mL <- buildMapperFn (d + 1) pol targets pArg
                  mR <- buildMapperFn (d + 1) pol targets lArg
                  let
                    fnL = case mL of
                      Just f -> f
                      Nothing -> idLam
                    fnR = case mR of
                      Just f -> f
                      Nothing -> idLam
                  Right (Just (ExprApp sp (ExprApp sp (ExprVar sp (Just [ "Data", "Bifunctor" ]) "bimap") fnL) fnR))
                _ -> Left "no Bifunctor"
              tryPro = case Tuple binaryHead (Tuple mPenult mLast) of
                Tuple (Just bHead) (Tuple (Just pArg) (Just lArg)) | canSolveClass [ "Data", "Profunctor", "Profunctor" ] bHead -> do
                  mL <- buildMapperFn (d + 1) (flipPolarity pol) targets pArg
                  mR <- buildMapperFn (d + 1) pol targets lArg
                  let
                    fnL = case mL of
                      Just f -> f
                      Nothing -> idLam
                    fnR = case mR of
                      Just f -> f
                      Nothing -> idLam
                  Right (Just (ExprApp sp (ExprApp sp (ExprVar sp (Just [ "Data", "Profunctor" ]) "dimap") fnL) fnR))
                _ -> Left "no Profunctor"
              tryFallbackFunctor =
                if penultMentions then Left (typeErr sp ("cannot derive " <> methodName <> " for type application"))
                else case mLast of
                  Just lastArg -> do
                    mFn <- buildMapperFn (d + 1) pol targets lastArg
                    case mFn of
                      Nothing -> Right Nothing
                      Just fn -> Right (Just (ExprApp sp (ExprVar sp (Just [ "Data", "Functor" ]) "map") fn))
                  Nothing -> Right Nothing
            in
              if Array.any (mentions targets) prefixArgs then
                Left (typeErr sp ("cannot derive " <> methodName <> ": target variable appears in non-trailing type argument"))
              else
                orTry tryFunctor \_ ->
                  orTry tryContra \_ ->
                    orTry tryBi \_ ->
                      orTry tryPro \_ ->
                        tryFallbackFunctor
          Nothing -> do
            let vName = "$v" <> show d
            body <- applyMapper (d + 1) pol targets fty (ExprVar sp Nothing vName)
            Right (Just (ExprLam sp [ PatVar sp vName ] body))

    mkBranch c = do
      let
        vars = mkNames "$x" (Array.length c.fields)
        pat = PatCtor sp Nothing c.name (map (PatVar sp) vars)
      mappedFields <- traverseEither
        (\(Tuple v fty) -> applyMapper 0 PolCovariant initTargets fty (ExprVar sp Nothing v))
        (Array.zip vars c.fields)
      let body = foldl (ExprApp sp) (ExprCtor sp Nothing c.name) mappedFields
      Right { span: sp, binders: [ pat ], guards: [], body: Just body }

  branches <- traverseEither mkBranch ctors
  Right
    { span: sp
    , name: methodName
    , params: map (PatVar sp) fnParams <> [ PatVar sp "$m" ]
    , body: ExprCase sp [ ExprVar sp Nothing "$m" ] branches
    , whereBinds: []
    }

deriveFoldableLike
  :: Boolean
  -> (Array String -> Ty -> Boolean)
  -> SourceSpan
  -> Array { var :: String, fn :: SurfaceExpr }
  -> Array { name :: String, fields :: Array Ty }
  -> Array InstanceMethodDecl
deriveFoldableLike isBi canSolveClass sp initTargets ctors =
  let
    targetSet ts = Set.fromFoldable (map _.var ts)
    dropTargets vs ts = Array.filter (\t -> not (Array.elem t.var vs)) ts
    mentions ts ty = tyMentionsAnyRigid (targetSet ts) ty
    sortFields = sortFieldsByName
    ignoreFoldrFn = ExprLam sp [ PatWildcard sp, PatVar sp "$ia" ] (ExprVar sp Nothing "$ia")
    ignoreFoldlFn = ExprLam sp [ PatVar sp "$ia", PatWildcard sp ] (ExprVar sp Nothing "$ia")
    ignoreFoldMapFn = ExprLam sp [ PatWildcard sp ] (ExprVar sp (Just [ "Data", "Monoid" ]) "mempty")

    mkFoldrInner d ts inner =
      if not (mentions ts inner) then ignoreFoldrFn
      else case inner of
        TRigid n -> case Array.find (\t -> t.var == n) ts of
          Just t -> t.fn
          Nothing -> ignoreFoldrFn
        _ ->
          let vN = "$fv" <> show d
              aN = "$fa" <> show d
          in ExprLam sp [ PatVar sp vN, PatVar sp aN ] (foldrField (d + 1) ts inner (ExprVar sp Nothing aN) (ExprVar sp Nothing vN))

    foldrField d ts fty accExpr valExpr =
      if not (mentions ts fty) then accExpr
      else case fty of
        TRigid n -> case Array.find (\t -> t.var == n) ts of
          Just t -> ExprApp sp (ExprApp sp t.fn valExpr) accExpr
          Nothing -> accExpr
        TForall vs _ body -> foldrField d (dropTargets vs ts) body accExpr valExpr
        TConstrained _ body -> foldrField d ts body accExpr valExpr
        TRecord (TRow fs _) ->
          foldr
            (\(Tuple k ft) acc -> foldrField (d + 1) ts ft acc (ExprAccess sp valExpr k))
            accExpr
            (sortFields fs)
        TArray inner ->
          ExprApp sp (ExprApp sp (ExprApp sp (ExprVar sp (Just [ "Data", "Foldable" ]) "foldr") (mkFoldrInner d ts inner)) accExpr) valExpr
        _ -> case splitTyAppForDerive fty of
          Just { unaryHead, binaryHead, args } ->
            let
              n = Array.length args
              mPenult = if n >= 2 then Array.index args (n - 2) else Nothing
              mLast = Array.index args (n - 1)
              penultMentions = case mPenult of
                Just p -> mentions ts p
                Nothing -> false
            in
              if not penultMentions && canSolveClass [ "Data", "Foldable", "Foldable" ] unaryHead then
                case mLast of
                  Just inner ->
                    ExprApp sp (ExprApp sp (ExprApp sp (ExprVar sp (Just [ "Data", "Foldable" ]) "foldr") (mkFoldrInner d ts inner)) accExpr) valExpr
                  Nothing -> accExpr
              else case Tuple binaryHead (Tuple mPenult mLast) of
                Tuple (Just bHead) (Tuple (Just pArg) (Just lArg)) | canSolveClass [ "Data", "Bifoldable", "Bifoldable" ] bHead ->
                  ExprApp sp
                    (ExprApp sp
                      (ExprApp sp
                        (ExprApp sp (ExprVar sp (Just [ "Data", "Bifoldable" ]) "bifoldr") (mkFoldrInner d ts pArg))
                        (mkFoldrInner d ts lArg))
                      accExpr)
                    valExpr
                _ -> case mLast of
                  Just inner | not penultMentions ->
                    ExprApp sp (ExprApp sp (ExprApp sp (ExprVar sp (Just [ "Data", "Foldable" ]) "foldr") (mkFoldrInner d ts inner)) accExpr) valExpr
                  _ -> accExpr
          Nothing -> accExpr

    mkFoldlInner d ts inner =
      if not (mentions ts inner) then ignoreFoldlFn
      else case inner of
        TRigid n -> case Array.find (\t -> t.var == n) ts of
          Just t -> t.fn
          Nothing -> ignoreFoldlFn
        _ ->
          let aN = "$la" <> show d
              vN = "$lv" <> show d
          in ExprLam sp [ PatVar sp aN, PatVar sp vN ] (foldlField (d + 1) ts inner (ExprVar sp Nothing aN) (ExprVar sp Nothing vN))

    foldlField d ts fty accExpr valExpr =
      if not (mentions ts fty) then accExpr
      else case fty of
        TRigid n -> case Array.find (\t -> t.var == n) ts of
          Just t -> ExprApp sp (ExprApp sp t.fn accExpr) valExpr
          Nothing -> accExpr
        TForall vs _ body -> foldlField d (dropTargets vs ts) body accExpr valExpr
        TConstrained _ body -> foldlField d ts body accExpr valExpr
        TRecord (TRow fs _) ->
          foldl
            (\acc (Tuple k ft) -> foldlField (d + 1) ts ft acc (ExprAccess sp valExpr k))
            accExpr
            (sortFields fs)
        TArray inner ->
          ExprApp sp (ExprApp sp (ExprApp sp (ExprVar sp (Just [ "Data", "Foldable" ]) "foldl") (mkFoldlInner d ts inner)) accExpr) valExpr
        _ -> case splitTyAppForDerive fty of
          Just { unaryHead, binaryHead, args } ->
            let
              n = Array.length args
              mPenult = if n >= 2 then Array.index args (n - 2) else Nothing
              mLast = Array.index args (n - 1)
              penultMentions = case mPenult of
                Just p -> mentions ts p
                Nothing -> false
            in
              if not penultMentions && canSolveClass [ "Data", "Foldable", "Foldable" ] unaryHead then
                case mLast of
                  Just inner ->
                    ExprApp sp (ExprApp sp (ExprApp sp (ExprVar sp (Just [ "Data", "Foldable" ]) "foldl") (mkFoldlInner d ts inner)) accExpr) valExpr
                  Nothing -> accExpr
              else case Tuple binaryHead (Tuple mPenult mLast) of
                Tuple (Just bHead) (Tuple (Just pArg) (Just lArg)) | canSolveClass [ "Data", "Bifoldable", "Bifoldable" ] bHead ->
                  ExprApp sp
                    (ExprApp sp
                      (ExprApp sp
                        (ExprApp sp (ExprVar sp (Just [ "Data", "Bifoldable" ]) "bifoldl") (mkFoldlInner d ts pArg))
                        (mkFoldlInner d ts lArg))
                      accExpr)
                    valExpr
                _ -> case mLast of
                  Just inner | not penultMentions ->
                    ExprApp sp (ExprApp sp (ExprApp sp (ExprVar sp (Just [ "Data", "Foldable" ]) "foldl") (mkFoldlInner d ts inner)) accExpr) valExpr
                  _ -> accExpr
          Nothing -> accExpr

    mkFoldMapInner d ts inner =
      if not (mentions ts inner) then ignoreFoldMapFn
      else case inner of
        TRigid n -> case Array.find (\t -> t.var == n) ts of
          Just t -> t.fn
          Nothing -> ignoreFoldMapFn
        _ ->
          let vN = "$mv" <> show d
          in ExprLam sp [ PatVar sp vN ] (foldMapField (d + 1) ts inner (ExprVar sp Nothing vN))

    foldMapField d ts fty valExpr =
      if not (mentions ts fty) then ExprVar sp (Just [ "Data", "Monoid" ]) "mempty"
      else case fty of
        TRigid n -> case Array.find (\t -> t.var == n) ts of
          Just t -> ExprApp sp t.fn valExpr
          Nothing -> ExprVar sp (Just [ "Data", "Monoid" ]) "mempty"
        TForall vs _ body -> foldMapField d (dropTargets vs ts) body valExpr
        TConstrained _ body -> foldMapField d ts body valExpr
        TRecord (TRow fs _) ->
          let
            terms =
              Array.mapMaybe
                (\(Tuple k ft) ->
                  if mentions ts ft then Just (foldMapField (d + 1) ts ft (ExprAccess sp valExpr k))
                  else Nothing
                )
                (sortFields fs)
          in
            case Array.uncons terms of
              Nothing -> ExprVar sp (Just [ "Data", "Monoid" ]) "mempty"
              Just { head: first, tail: rest } ->
                foldl (\acc t -> ExprApp sp (ExprApp sp (ExprVar sp (Just [ "Data", "Semigroup" ]) "append") acc) t) first rest
        TArray inner ->
          ExprApp sp (ExprApp sp (ExprVar sp (Just [ "Data", "Foldable" ]) "foldMap") (mkFoldMapInner d ts inner)) valExpr
        _ -> case splitTyAppForDerive fty of
          Just { unaryHead, binaryHead, args } ->
            let
              n = Array.length args
              mPenult = if n >= 2 then Array.index args (n - 2) else Nothing
              mLast = Array.index args (n - 1)
              penultMentions = case mPenult of
                Just p -> mentions ts p
                Nothing -> false
            in
              if not penultMentions && canSolveClass [ "Data", "Foldable", "Foldable" ] unaryHead then
                case mLast of
                  Just inner ->
                    ExprApp sp (ExprApp sp (ExprVar sp (Just [ "Data", "Foldable" ]) "foldMap") (mkFoldMapInner d ts inner)) valExpr
                  Nothing -> ExprVar sp (Just [ "Data", "Monoid" ]) "mempty"
              else case Tuple binaryHead (Tuple mPenult mLast) of
                Tuple (Just bHead) (Tuple (Just pArg) (Just lArg)) | canSolveClass [ "Data", "Bifoldable", "Bifoldable" ] bHead ->
                  ExprApp sp
                    (ExprApp sp
                      (ExprApp sp (ExprVar sp (Just [ "Data", "Bifoldable" ]) "bifoldMap") (mkFoldMapInner d ts pArg))
                      (mkFoldMapInner d ts lArg))
                    valExpr
                _ -> case mLast of
                  Just inner | not penultMentions ->
                    ExprApp sp (ExprApp sp (ExprVar sp (Just [ "Data", "Foldable" ]) "foldMap") (mkFoldMapInner d ts inner)) valExpr
                  _ -> ExprVar sp (Just [ "Data", "Monoid" ]) "mempty"
          Nothing -> ExprVar sp (Just [ "Data", "Monoid" ]) "mempty"

    mkFoldrBranch c =
      let
        vars = mkNames "$x" (Array.length c.fields)
        pat = PatCtor sp Nothing c.name (map (PatVar sp) vars)
        body =
          foldr
            (\(Tuple v fty) acc -> foldrField 0 initTargets fty acc (ExprVar sp Nothing v))
            (ExprVar sp Nothing "$z")
            (Array.zip vars c.fields)
      in
        { span: sp, binders: [ pat ], guards: [], body: Just body }

    mkFoldlBranch c =
      let
        vars = mkNames "$x" (Array.length c.fields)
        pat = PatCtor sp Nothing c.name (map (PatVar sp) vars)
        body =
          foldl
            (\acc (Tuple v fty) -> foldlField 0 initTargets fty acc (ExprVar sp Nothing v))
            (ExprVar sp Nothing "$z")
            (Array.zip vars c.fields)
      in
        { span: sp, binders: [ pat ], guards: [], body: Just body }

    mkFoldMapBranch c =
      let
        vars = mkNames "$x" (Array.length c.fields)
        pat = PatCtor sp Nothing c.name (map (PatVar sp) vars)
        terms =
          Array.mapMaybe
            (\(Tuple v fty) ->
              if mentions initTargets fty then
                Just (foldMapField 0 initTargets fty (ExprVar sp Nothing v))
              else
                Nothing
            )
            (Array.zip vars c.fields)
        body = case Array.uncons terms of
          Nothing -> ExprVar sp (Just [ "Data", "Monoid" ]) "mempty"
          Just { head: first, tail: rest } ->
            foldl (\acc t -> ExprApp sp (ExprApp sp (ExprVar sp (Just [ "Data", "Semigroup" ]) "append") acc) t) first rest
      in
        { span: sp, binders: [ pat ], guards: [], body: Just body }

    fnPats = if isBi then [ PatVar sp "$f", PatVar sp "$g" ] else [ PatVar sp "$f" ]
    prefix = if isBi then "bi" else ""
  in
    [ { span: sp
      , name: prefix <> "foldr"
      , params: fnPats <> [ PatVar sp "$z", PatVar sp "$m" ]
      , body: ExprCase sp [ ExprVar sp Nothing "$m" ] (map mkFoldrBranch ctors)
      , whereBinds: []
      }
    , { span: sp
      , name: prefix <> "foldl"
      , params: fnPats <> [ PatVar sp "$z", PatVar sp "$m" ]
      , body: ExprCase sp [ ExprVar sp Nothing "$m" ] (map mkFoldlBranch ctors)
      , whereBinds: []
      }
    , { span: sp
      , name: prefix <> "foldMap"
      , params: fnPats <> [ PatVar sp "$m" ]
      , body: ExprCase sp [ ExprVar sp Nothing "$m" ] (map mkFoldMapBranch ctors)
      , whereBinds: []
      }
    ]

deriveTraversableLike
  :: Boolean
  -> (Array String -> Ty -> Boolean)
  -> SourceSpan
  -> Array String
  -> Array { name :: String, fields :: Array Ty }
  -> Array InstanceMethodDecl
deriveTraversableLike isBi canSolveClass sp targetVars ctors =
  let
    targetSet ts = Set.fromFoldable (map _.var ts)
    dropTargets vs ts = Array.filter (\t -> not (Array.elem t.var vs)) ts
    mentions ts ty = tyMentionsAnyRigid (targetSet ts) ty
    sortFields = sortFieldsByName
    pureVar = ExprVar sp (Just [ "Control", "Applicative" ]) "pure"

    mkTravInner d ts inner =
      if not (mentions ts inner) then pureVar
      else case inner of
        TRigid n -> case Array.find (\t -> t.var == n) ts of
          Just t -> t.fn
          Nothing -> pureVar
        _ ->
          let vN = "$tv" <> show d
          in ExprLam sp [ PatVar sp vN ] (travField (d + 1) ts inner (ExprVar sp Nothing vN))

    travField d ts fty valExpr =
      if not (mentions ts fty) then ExprApp sp pureVar valExpr
      else case fty of
        TRigid n -> case Array.find (\t -> t.var == n) ts of
          Just t -> ExprApp sp t.fn valExpr
          Nothing -> ExprApp sp pureVar valExpr
        TForall vs _ body -> travField d (dropTargets vs ts) body valExpr
        TConstrained _ body -> travField d ts body valExpr
        TRecord (TRow fs Nothing) ->
          let
            indexed = Array.mapWithIndex Tuple (sortFields fs)
            recInfo =
              foldl
                (\acc (Tuple idx (Tuple k ft)) ->
                  if mentions ts ft then
                    let pName = "$rt" <> show d <> "_" <> show idx
                    in
                      { params: Array.snoc acc.params (PatVar sp pName)
                      , recFields: Array.snoc acc.recFields (Tuple k (ExprVar sp Nothing pName))
                      , effects: Array.snoc acc.effects (travField (d + 1) ts ft (ExprAccess sp valExpr k))
                      }
                  else
                    acc { recFields = Array.snoc acc.recFields (Tuple k (ExprAccess sp valExpr k)) }
                )
                { params: [], recFields: [], effects: [] }
                indexed
            recVal = ExprRecord sp recInfo.recFields
          in
            case Array.uncons recInfo.effects of
              Nothing -> ExprApp sp pureVar recVal
              Just { head: firstEff, tail: restEffs } ->
                let
                  recLam = ExprLam sp recInfo.params recVal
                  start = ExprApp sp (ExprApp sp (ExprVar sp (Just [ "Data", "Functor" ]) "map") recLam) firstEff
                in
                  foldl (\acc eff -> ExprApp sp (ExprApp sp (ExprVar sp (Just [ "Control", "Apply" ]) "apply") acc) eff) start restEffs
        TArray inner ->
          ExprApp sp (ExprApp sp (ExprVar sp (Just [ "Data", "Traversable" ]) "traverse") (mkTravInner d ts inner)) valExpr
        _ -> case splitTyAppForDerive fty of
          Just { unaryHead, binaryHead, args } ->
            let
              n = Array.length args
              mPenult = if n >= 2 then Array.index args (n - 2) else Nothing
              mLast = Array.index args (n - 1)
              penultMentions = case mPenult of
                Just p -> mentions ts p
                Nothing -> false
            in
              if not penultMentions && canSolveClass [ "Data", "Traversable", "Traversable" ] unaryHead then
                case mLast of
                  Just inner ->
                    ExprApp sp (ExprApp sp (ExprVar sp (Just [ "Data", "Traversable" ]) "traverse") (mkTravInner d ts inner)) valExpr
                  Nothing -> ExprApp sp pureVar valExpr
              else case Tuple binaryHead (Tuple mPenult mLast) of
                Tuple (Just bHead) (Tuple (Just pArg) (Just lArg)) | canSolveClass [ "Data", "Bitraversable", "Bitraversable" ] bHead ->
                  ExprApp sp
                    (ExprApp sp
                      (ExprApp sp (ExprVar sp (Just [ "Data", "Bitraversable" ]) "bitraverse") (mkTravInner d ts pArg))
                      (mkTravInner d ts lArg))
                    valExpr
                _ -> case mLast of
                  Just inner | not penultMentions ->
                    ExprApp sp (ExprApp sp (ExprVar sp (Just [ "Data", "Traversable" ]) "traverse") (mkTravInner d ts inner)) valExpr
                  _ -> ExprApp sp pureVar valExpr
          Nothing -> ExprApp sp pureVar valExpr

    mkBranch ts c =
      let
        vars = mkNames "$x" (Array.length c.fields)
        pat = PatCtor sp Nothing c.name (map (PatVar sp) vars)
        pairs = Array.zip vars c.fields
        indexed = Array.mapWithIndex Tuple pairs
        travInfo =
          foldl
            (\acc (Tuple idx (Tuple v fty)) ->
              if mentions ts fty then
                let pName = "$t" <> show idx
                in
                  { params: Array.snoc acc.params (PatVar sp pName)
                  , ctorArgs: Array.snoc acc.ctorArgs (ExprVar sp Nothing pName)
                  , effects: Array.snoc acc.effects (travField 0 ts fty (ExprVar sp Nothing v))
                  }
              else
                acc { ctorArgs = Array.snoc acc.ctorArgs (ExprVar sp Nothing v) }
            )
            { params: [], ctorArgs: [], effects: [] }
            indexed
        ctorVal = foldl (ExprApp sp) (ExprCtor sp Nothing c.name) travInfo.ctorArgs
        body = case Array.uncons travInfo.effects of
          Nothing ->
            ExprApp sp pureVar ctorVal
          Just { head: firstEff, tail: restEffs } ->
            let
              ctorLam = ExprLam sp travInfo.params ctorVal
              start = ExprApp sp (ExprApp sp (ExprVar sp (Just [ "Data", "Functor" ]) "map") ctorLam) firstEff
            in
              foldl (\acc eff -> ExprApp sp (ExprApp sp (ExprVar sp (Just [ "Control", "Apply" ]) "apply") acc) eff) start restEffs
      in
        { span: sp, binders: [ pat ], guards: [], body: Just body }

    idLam = ExprLam sp [ PatVar sp "$id" ] (ExprVar sp Nothing "$id")
    fnNames = if isBi then [ "$f", "$g" ] else [ "$f" ]
    travTargets = Array.zipWith (\v fn -> { var: v, fn: ExprVar sp Nothing fn }) targetVars fnNames
    seqTargets = map (\v -> { var: v, fn: idLam }) targetVars
    prefix = if isBi then "bi" else ""
  in
    [ { span: sp
      , name: prefix <> "traverse"
      , params: map (PatVar sp) fnNames <> [ PatVar sp "$m" ]
      , body: ExprCase sp [ ExprVar sp Nothing "$m" ] (map (mkBranch travTargets) ctors)
      , whereBinds: []
      }
    , { span: sp
      , name: prefix <> "sequence"
      , params: [ PatVar sp "$m" ]
      , body: ExprCase sp [ ExprVar sp Nothing "$m" ] (map (mkBranch seqTargets) ctors)
      , whereBinds: []
      }
    ]

deriveEqMethod :: SourceSpan -> Array { name :: String, arity :: Int } -> InstanceMethodDecl
deriveEqMethod sp ctors =
  let
    mkSameBranch c =
      let
        lhsVars = mkNames "$a" c.arity
        rhsVars = mkNames "$b" c.arity
        lhsPat = PatCtor sp Nothing c.name (map (PatVar sp) lhsVars)
        rhsPat = PatCtor sp Nothing c.name (map (PatVar sp) rhsVars)
        comparisons =
          Array.zipWith
            (\a b -> ExprApp sp (ExprApp sp (ExprVar sp (Just [ "Data", "Eq" ]) "eq") (ExprVar sp Nothing a)) (ExprVar sp Nothing b))
            lhsVars
            rhsVars
        body = case Array.uncons comparisons of
          Nothing -> ExprBool sp true
          Just { head: first, tail: rest } ->
            foldl (\acc cmp -> ExprApp sp (ExprApp sp (ExprVar sp (Just [ "Data", "HeytingAlgebra" ]) "conj") acc) cmp) first rest
      in
        { span: sp, binders: [ lhsPat, rhsPat ], guards: [], body: Just body }
    sameBranches = map mkSameBranch ctors
    fallback =
      if Array.length ctors > 1 then
        [ { span: sp, binders: [ PatWildcard sp, PatWildcard sp ], guards: [], body: Just (ExprBool sp false) } ]
      else
        []
    caseExpr = ExprCase sp [ ExprVar sp Nothing "$x", ExprVar sp Nothing "$y" ] (sameBranches <> fallback)
  in
    { span: sp
    , name: "eq"
    , params: [ PatVar sp "$x", PatVar sp "$y" ]
    , body: caseExpr
    , whereBinds: []
    }

deriveOrdMethod :: SourceSpan -> Array { name :: String, arity :: Int } -> InstanceMethodDecl
deriveOrdMethod sp ctors =
  let
    total = Array.length ctors
    mkBranches idx c =
      let
        lhsVars = mkNames "$a" c.arity
        rhsVars = mkNames "$b" c.arity
        lhsPat = PatCtor sp Nothing c.name (map (PatVar sp) lhsVars)
        rhsPat = PatCtor sp Nothing c.name (map (PatVar sp) rhsVars)
        wildPat = PatCtor sp Nothing c.name (Array.replicate c.arity (PatWildcard sp))
        lexBody =
          foldr
            (\(Tuple a b) rest ->
              let cmp = ExprApp sp (ExprApp sp (ExprVar sp (Just [ "Data", "Ord" ]) "compare") (ExprVar sp Nothing a)) (ExprVar sp Nothing b)
              in
                ExprCase sp [ cmp ]
                  [ { span: sp, binders: [ PatCtor sp (Just [ "Data", "Ordering" ]) "EQ" [] ], guards: [], body: Just rest }
                  , { span: sp, binders: [ PatVar sp "$ord" ], guards: [], body: Just (ExprVar sp Nothing "$ord") }
                  ]
            )
            (ExprCtor sp (Just [ "Data", "Ordering" ]) "EQ")
            (Array.zip lhsVars rhsVars)
        sameBr = { span: sp, binders: [ lhsPat, rhsPat ], guards: [], body: Just lexBody }
      in
        if idx + 1 < total then
          [ sameBr
          , { span: sp, binders: [ wildPat, PatWildcard sp ], guards: [], body: Just (ExprCtor sp (Just [ "Data", "Ordering" ]) "LT") }
          , { span: sp, binders: [ PatWildcard sp, wildPat ], guards: [], body: Just (ExprCtor sp (Just [ "Data", "Ordering" ]) "GT") }
          ]
        else
          [ sameBr ]
    branches = Array.concat (Array.mapWithIndex mkBranches ctors)
    caseExpr = ExprCase sp [ ExprVar sp Nothing "$x", ExprVar sp Nothing "$y" ] branches
  in
    { span: sp
    , name: "compare"
    , params: [ PatVar sp "$x", PatVar sp "$y" ]
    , body: caseExpr
    , whereBinds: []
    }

mkNames :: String -> Int -> Array String
mkNames prefix n = go 0 []
  where
  go i acc = if i >= n then acc else go (i + 1) (Array.snoc acc (prefix <> show i))

extractFixity :: Decl -> Maybe { span :: SourceSpan, assoc :: Associativity, prec :: Int, targetMod :: Maybe ModuleName, targetName :: String, op :: String }
extractFixity = case _ of
  DeclFixity span false assoc prec targetMod targetName op ->
    Just { span, assoc, prec, targetMod, targetName, op }
  _ -> Nothing

extractTypeFixity :: Decl -> Maybe { span :: SourceSpan, assoc :: Associativity, prec :: Int, targetMod :: Maybe ModuleName, targetName :: String, op :: String }
extractTypeFixity = case _ of
  DeclFixity span true assoc prec targetMod targetName op ->
    Just { span, assoc, prec, targetMod, targetName, op }
  _ -> Nothing

substTypeExpr :: Map String TypeExpr -> TypeExpr -> TypeExpr
substTypeExpr sub = go
  where
  go = case _ of
    TyVar sp v -> case Map.lookup v sub of
      Just t -> t
      Nothing -> TyVar sp v
    TyCon sp m n -> TyCon sp m n
    TyString sp s -> TyString sp s
    TyInt sp n -> TyInt sp n
    TyWildcard sp -> TyWildcard sp
    TyApp sp f x -> TyApp sp (go f) (go x)
    TyOp sp l m o r -> TyOp sp (go l) m o (go r)
    TyKinded sp t k -> TyKinded sp (go t) (go k)
    TyArrow sp a b -> TyArrow sp (go a) (go b)
    TyForall sp vs b ->
      let sub' = foldl (\m v -> Map.delete v.name m) sub vs
      in TyForall sp vs (substTypeExpr sub' b)
    TyConstrained sp cs b ->
      TyConstrained sp (map (\c -> c { args = map go c.args }) cs) (go b)
    TyRecord sp fs tl ->
      TyRecord sp (map (\(Tuple k t) -> Tuple k (go t)) fs) (map go tl)
    TyRow sp fs tl ->
      TyRow sp (map (\(Tuple k t) -> Tuple k (go t)) fs) (map go tl)

extractForeign :: Decl -> Maybe { span :: SourceSpan, name :: String, ty :: TypeExpr }
extractForeign = case _ of
  DeclForeignImport span name ty -> Just { span, name, ty }
  _ -> Nothing

collectSig :: Map String TypeExpr -> Decl -> Map String TypeExpr
collectSig acc = case _ of
  DeclTypeSig _ name ty -> Map.insert name ty acc
  _ -> acc

extractValue :: Decl -> Maybe ValueDeclInfo
extractValue = case _ of
  DeclValue span name params body whereBinds ->
    Just { span, name, params, body, whereBinds }
  _ -> Nothing

buildLocalOps
  :: ModuleName
  -> Map String VarBinding
  -> QMap VarBinding
  -> Map String CtorInfo
  -> QMap CtorInfo
  -> Array { span :: SourceSpan, assoc :: Associativity, prec :: Int, targetMod :: Maybe ModuleName, targetName :: String, op :: String }
  -> Either String (Map String OpInfo)
buildLocalOps modName env qEnv ctors qCtors fixities =
  foldl step (Right Map.empty) fixities
  where
  ctorToBinding :: CtorInfo -> VarBinding
  ctorToBinding ci =
    { scheme: ci.scheme
    , qualified: ci.ctorName
    , meta:
        if ci.isNewtype then Just IsNewtype
        else Just (IsConstructor ci.ctorType ci.fieldNames)
    }

  step acc f = case acc of
    Left err -> Left err
    Right m -> do
      binding <- case f.targetMod of
        Just mn ->
          case qLookup mn f.targetName qEnv of
            Just b -> Right b
            Nothing -> case qLookup mn f.targetName qCtors of
              Just ci -> Right (ctorToBinding ci)
              Nothing -> Left (typeErr f.span ("unknown fixity target: " <> modNameKey mn <> "." <> f.targetName))
        Nothing ->
          case Map.lookup f.targetName env of
            Just b -> Right b
            Nothing -> case Map.lookup f.targetName ctors of
              Just ci -> Right (ctorToBinding ci)
              Nothing -> Left (typeErr f.span ("unknown fixity target: " <> f.targetName))
      let
        targetMod = case binding.qualified of
          Qualified (Just actualMod) _ -> actualMod
          Qualified Nothing _ -> modName
      Right (Map.insert f.op { assoc: f.assoc, prec: f.prec, targetMod, targetName: f.targetName, targetBinding: binding } m)

desugarValueDecl :: Map String OpInfo -> QMap OpInfo -> Boolean -> ValueDeclInfo -> Either String ValueDeclInfo
desugarValueDecl ops qOps hasDiscard v = do
  params' <- traverseEither (desugarBinder ops qOps) v.params
  body' <- desugarExpr ops qOps hasDiscard v.body
  where' <- traverseEither (desugarLetBinding ops qOps hasDiscard) v.whereBinds
  Right (v { params = params', body = body', whereBinds = where' })

desugarInstMethod :: Map String OpInfo -> QMap OpInfo -> Boolean -> InstanceMethodDecl -> Either String InstanceMethodDecl
desugarInstMethod ops qOps hasDiscard m = do
  params' <- traverseEither (desugarBinder ops qOps) m.params
  body' <- desugarExpr ops qOps hasDiscard m.body
  where' <- traverseEither (desugarLetBinding ops qOps hasDiscard) m.whereBinds
  Right (m { params = params', body = body', whereBinds = where' })

type TypeLowerCtx =
  { modName :: ModuleName
  , types :: Map String (Array String)
  , qTypes :: QMap (Array String)
  , syns :: Map String TypeSynInfo
  , qSyns :: QMap TypeSynInfo
  , rawLocalSyns :: Map String { vars :: Array String, body :: TypeExpr }
  , classes :: Map String ClassInfo
  , qClasses :: QMap ClassInfo
  , typeOpFixities :: Map String { assoc :: Associativity, prec :: Int }
  , qTypeOpFixities :: QMap { assoc :: Associativity, prec :: Int }
  , scopedTyVars :: Map String Ty
  }

ctxToTypeLower :: CheckCtx -> TypeLowerCtx
ctxToTypeLower ctx =
  { modName: ctx.modName
  , types: ctx.types
  , qTypes: ctx.qTypes
  , syns: ctx.syns
  , qSyns: ctx.qSyns
  , rawLocalSyns: Map.empty
  , classes: ctx.classes
  , qClasses: ctx.qClasses
  , typeOpFixities: ctx.typeOpFixities
  , qTypeOpFixities: ctx.qTypeOpFixities
  , scopedTyVars: ctx.scopedTyVars
  }

lowerAllLocalSyns
  :: TypeLowerCtx
  -> Array { name :: String, vars :: Array String, body :: TypeExpr }
  -> Either String (Map String TypeSynInfo)
lowerAllLocalSyns tctx synDecls =
  foldl
    (\acc s -> case acc of
      Left err -> Left err
      Right m -> do
        bodyTy <- lowerTypeExpr tctx (Set.singleton s.name) (Set.fromFoldable s.vars) s.body
        Right (Map.insert s.name { vars: s.vars, bodyTy } m)
    )
    (Right Map.empty)
    synDecls

-- | Lower `data` declaration.
lowerDataDecl
  :: Boolean
  -> Map String (Array NewtypeCFInfo)
  -> TypeLowerCtx
  -> { span :: SourceSpan, name :: String, vars :: Array String, ctors :: Array DataCtorDecl }
  -> Either String { dataDecl :: DataDecl, ctorBinds :: Array Bind, ctorInfos :: Array CtorInfo }
lowerDataDecl skipExprTypes ntByLast tctx decl = do
  let
    ctorType = if Array.length decl.ctors == 1 then ProductType else SumType
    resTy = TAdt (Array.snoc tctx.modName decl.name) (map TRigid decl.vars)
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
  lowerOneCtor ctorType resTy rigids ctor = do
    fieldTys <- traverseEither (lowerTypeExpr tctx Set.empty rigids) ctor.fields
    let
      fieldNames = Array.mapWithIndex (\i _ -> "value" <> show i) fieldTys
      ctorTy = foldr TFunc resTy fieldTys
      scheme = { vars: decl.vars, visibleVars: allVisibleIndices decl.vars, constraints: [], ty: ctorTy }
      coreFields =
        if skipExprTypes then Array.replicate (Array.length fieldTys) CFAny
        else map (tyToCoreFnWith ntByLast emptySubst Map.empty) fieldTys
      ann =
        if skipExprTypes then emptyAnn decl.span
        else typedAnn decl.span (schemeToCoreFnWith ntByLast emptySubst Map.empty scheme) Nothing
      ctorBind = NonRec ann ctor.name (Constructor ann decl.name ctor.name fieldNames)
      info :: CtorInfo
      info =
        { typeName: Qualified (Just tctx.modName) decl.name
        , ctorName: Qualified (Just tctx.modName) ctor.name
        , ctorType
        , isNewtype: false
        , fieldNames
        , typeVars: decl.vars
        , fieldTypes: fieldTys
        , resultType: resTy
        , scheme
        }
      coreCtor :: DataConstructor
      coreCtor = { name: ctor.name, fields: coreFields }
    Right { coreCtor, bind: ctorBind, info }

-- | Lower `newtype` declaration into its type metadata (`ctorBind` is built after `allNewtypesCF`).
lowerNewtypeDecl
  :: TypeLowerCtx
  -> { span :: SourceSpan, name :: String, vars :: Array String, ctorName :: String, field :: TypeExpr }
  -> Either String { span :: SourceSpan, name :: String, ctorName :: String, ctorInfo :: CtorInfo }
lowerNewtypeDecl tctx decl = do
  let
    resTy = TAdt (Array.snoc tctx.modName decl.name) (map TRigid decl.vars)
    rigids = Set.fromFoldable decl.vars
  fieldTy <- lowerTypeExpr tctx Set.empty rigids decl.field
  let
    ctorTy = TFunc fieldTy resTy
    scheme = { vars: decl.vars, visibleVars: allVisibleIndices decl.vars, constraints: [], ty: ctorTy }
    ctorInfo :: CtorInfo
    ctorInfo =
      { typeName: Qualified (Just tctx.modName) decl.name
      , ctorName: Qualified (Just tctx.modName) decl.ctorName
      , ctorType: ProductType
      , isNewtype: true
      , fieldNames: [ "value0" ]
      , typeVars: decl.vars
      , fieldTypes: [ fieldTy ]
      , resultType: resTy
      , scheme
      }
  Right { span: decl.span, name: decl.name, ctorName: decl.ctorName, ctorInfo }

lowerFunDeps :: Array String -> Array FunDep -> Array ClassFunDep
lowerFunDeps vars fds =
  let
    varIdx = foldl (\m (Tuple i v) -> Map.insert v i m) Map.empty (Array.mapWithIndex Tuple vars)
  in
    map (\fd -> { lhs: Array.mapMaybe (\v -> Map.lookup v varIdx) fd.lhs, rhs: Array.mapMaybe (\v -> Map.lookup v varIdx) fd.rhs }) fds

-- | Lower `class` declaration into `ClassDecl`, `<Class>$Dict`, and method accessors.
lowerClassDecl
  :: Boolean
  -> Map String (Array NewtypeCFInfo)
  -> TypeLowerCtx
  -> { span :: SourceSpan, supers :: Array ConstraintExpr, name :: String, vars :: Array String, fundeps :: Array FunDep, members :: Array ClassMemberDecl }
  -> Either String { classDecl :: ClassDecl, binds :: Array Bind, info :: ClassInfo, methodBindings :: Map String VarBinding }
lowerClassDecl skipExprTypes ntByLast tctx decl = do
  let
    rigids = Set.fromFoldable decl.vars
    classFqn = Array.snoc tctx.modName decl.name
    dictCtorName = decl.name <> "$Dict"
  superCs <- traverseEither (lowerConstraintExpr tctx Set.empty rigids) decl.supers
  memberPairs <- traverseEither
    (\m -> do
      rawTy <- lowerTypeExpr tctx Set.empty rigids m.ty
      let mSc = flattenTopScheme rawTy
      Right { span: m.span, name: m.name, rawTy, mVars: mSc.vars, mVis: mSc.visibleVars, mCs: mSc.constraints, bodyTy: mSc.ty }
    )
    decl.members

  let
    info :: ClassInfo
    info =
      { fqn: classFqn
      , modName: tctx.modName
      , name: decl.name
      , dictCtorName
      , typeVars: decl.vars
      , fundeps: lowerFunDeps decl.vars decl.fundeps
      , superclasses: superCs
      , methods: map (\m -> Tuple m.name m.rawTy) memberPairs
      }

    classDecl :: ClassDecl
    classDecl =
      if skipExprTypes then
        { name: decl.name, typeVars: decl.vars, superclasses: [], methods: [] }
      else
        { name: decl.name
        , typeVars: decl.vars
        , superclasses: map (\c -> Tuple c.classFqn (map (tyToCoreFnWith ntByLast emptySubst Map.empty) c.args)) superCs
        , methods: map (\m -> Tuple m.name (tyToCoreFnWith ntByLast emptySubst Map.empty m.rawTy)) memberPairs
        }

    -- Build `<Class>$Dict :: forall vars. { methods..., Super0 :: Unit -> Super ... } -> Class vars`
    dictRecTy =
      let
        methodRowFields = map (\m -> Tuple m.name (tyToCoreFnWith ntByLast emptySubst Map.empty m.rawTy)) memberPairs
        superRowFields =
          Array.mapWithIndex
            (\idx sc ->
              let
                sname = case Array.last sc.classFqn of
                  Just s -> s <> show idx
                  Nothing -> "Super" <> show idx
                sTy = CFFunc [ CFRecord (CFRow [] Nothing) ] (CFAdt sc.classFqn (map (tyToCoreFnWith ntByLast emptySubst Map.empty) sc.args))
              in
                Tuple sname sTy
            )
            superCs
      in
        CFRecord (CFRow (methodRowFields <> superRowFields) Nothing)

    dictBind :: Bind
    dictBind =
      if skipExprTypes then
        NonRec
          (metaAnn decl.span (Just IsTypeClassConstructor))
          dictCtorName
          (Abs (metaAnn decl.span (Just IsNewtype)) "x" (Var (emptyAnn decl.span) (Qualified Nothing "x")))
      else
        let
          dictAdtTy = CFAdt classFqn (map CFTypeVar decl.vars)
          dictFnTy = CFFunc [ dictRecTy ] dictAdtTy
          dictCtorFullTy = if Array.null decl.vars then dictFnTy else CFForAll decl.vars dictFnTy
        in
          NonRec
            (typedAnn decl.span dictCtorFullTy (Just IsTypeClassConstructor))
            dictCtorName
            (Abs (typedAnn decl.span dictCtorFullTy (Just IsNewtype)) "x" (Var (emptyAnn decl.span) (Qualified Nothing "x")))

    selfConstraint :: TyConstraint
    selfConstraint = { classFqn, args: map TRigid decl.vars }

    -- Build each method accessor `myEq :: forall a. MyEq a => a -> a -> Boolean`
    mkMethodBind m =
      let
        clsVis = allVisibleIndices decl.vars
        clsLen = Array.length decl.vars
        mVisShifted = if Array.null m.mVis then [] else map (\i -> i + clsLen) m.mVis
        scheme :: Scheme
        scheme = { vars: decl.vars <> m.mVars, visibleVars: clsVis <> mVisShifted, constraints: Array.cons selfConstraint m.mCs, ty: m.bodyTy }
        dictQ = Qualified (Just tctx.modName) dictCtorName
        body =
          if skipExprTypes then
            Abs (emptyAnn m.span) "dict"
              (Case (emptyAnn m.span) [ Var (emptyAnn m.span) (Qualified Nothing "dict") ]
                [ CaseAlternative
                    [ ConstructorBinder
                        (emptyAnn m.span) { meta = Just IsNewtype }
                        dictQ
                        dictQ
                        [ VarBinder (emptyAnn m.span) "v" ]
                    ]
                    (Right (Accessor (emptyAnn m.span) m.name (Var (emptyAnn m.span) (Qualified Nothing "v"))))
                ]
              )
          else
            let
              fullCoreTy = schemeToCoreFnWith ntByLast emptySubst Map.empty scheme
              methodCoreTy = tyToCoreFnWith ntByLast emptySubst Map.empty m.rawTy
            in
              Abs (typedAnn m.span fullCoreTy Nothing) "dict"
                (Case (emptyAnn m.span) [ Var (emptyAnn m.span) (Qualified Nothing "dict") ]
                  [ CaseAlternative
                      [ ConstructorBinder
                          (emptyAnn m.span) { meta = Just IsNewtype }
                          dictQ
                          dictQ
                          [ VarBinder (emptyAnn m.span) "v" ]
                      ]
                      (Right (Accessor (typedAnn m.span methodCoreTy Nothing) m.name (Var (typedAnn m.span dictRecTy Nothing) (Qualified Nothing "v"))))
                  ]
                )
        bindAnn =
          if skipExprTypes then emptyAnn m.span
          else typedAnn m.span (schemeToCoreFnWith ntByLast emptySubst Map.empty scheme) Nothing
      in
        { bind: NonRec bindAnn m.name body
        , binding: Tuple m.name { scheme, qualified: Qualified (Just tctx.modName) m.name, meta: Nothing }
        }

    builtMethods = map mkMethodBind memberPairs
    methodBindings = foldl (\acc bm -> case bm.binding of Tuple k v -> Map.insert k v acc) Map.empty builtMethods

  Right
    { classDecl
    , binds: Array.cons dictBind (map (\bm -> bm.bind) builtMethods)
    , info
    , methodBindings
    }

-- | Lower instance header into `InstanceInfo`.
lowerInstanceHeader
  :: TypeLowerCtx
  -> RawInstanceDecl
  -> Either String { raw :: RawInstanceDecl, info :: InstanceInfo, cls :: ClassInfo }
lowerInstanceHeader tctx raw = do
  cls <- lookupClass tctx raw.span raw.classMod raw.className
  if Array.length raw.args /= Array.length cls.typeVars then
    Left (typeErr raw.span ("instance for " <> raw.className <> " expects " <> show (Array.length cls.typeVars) <> " type argument(s)"))
  else do
    argTys <- traverseEither (lowerTypeExpr tctx Set.empty Set.empty) raw.args
    cs <- traverseEither (lowerConstraintExpr tctx Set.empty Set.empty) raw.constraints
    -- Collect all free rigid type variables in the instance head + constraints (in order)
    let
      allRigids =
        nubStrings
          (Array.concatMap (\c -> Array.concatMap (\a -> Array.fromFoldable (freeRigidVars a)) c.args) cs
            <> Array.concatMap (\a -> Array.fromFoldable (freeRigidVars a)) argTys)
      varKinds = Array.concatMap collectVarKinds raw.args
      info :: InstanceInfo
      info =
        { modName: tctx.modName
        , name: raw.name
        , classFqn: cls.fqn
        , typeVars: allRigids
        , varKinds
        , constraints: cs
        , args: argTys
        , chainId: raw.chainId
        , chainIndex: raw.chainIndex
        }
    Right { raw, info, cls }

collectVarKinds :: TypeExpr -> Array (Tuple String String)
collectVarKinds = go
  where
  kindTag = case _ of
    TyCon _ _ n -> Just n
    TyApp _ (TyCon _ _ "Row") _ -> Just "Row"
    TyArrow _ _ _ -> Just "Arrow"
    _ -> Nothing
  go = case _ of
    TyKinded _ (TyVar _ v) k -> case kindTag k of
      Just tag -> [ Tuple v tag ]
      Nothing -> []
    TyKinded _ inner _ -> go inner
    TyApp _ f x -> go f <> go x
    TyOp _ l _ _ r -> go l <> go r
    TyArrow _ a b -> go a <> go b
    TyRecord _ fs mTl ->
      Array.concatMap (\(Tuple _ t) -> go t) fs <> case mTl of
        Just tl -> go tl
        Nothing -> []
    TyRow _ fs mTl ->
      Array.concatMap (\(Tuple _ t) -> go t) fs <> case mTl of
        Just tl -> go tl
        Nothing -> []
    TyForall _ _ b -> go b
    TyConstrained _ cs b -> Array.concatMap (\c -> Array.concatMap go c.args) cs <> go b
    _ -> []

-- | Check an instance declaration, emitting its dictionary constructor application + superclass thunks.
checkInstanceDecl
  :: CheckCtx
  -> Set String
  -> { raw :: RawInstanceDecl, info :: InstanceInfo, cls :: ClassInfo }
  -> DictCache
  -> Either String (Tuple Bind DictCache)
checkInstanceDecl ctx localInstNames { raw, info, cls } cache0 = do
  let
    varMap = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip cls.typeVars info.args)
    instHeadTy = TAdt cls.fqn info.args
    instScheme :: Scheme
    instScheme = { vars: info.typeVars, visibleVars: [], constraints: info.constraints, ty: instHeadTy }
    mkInstBindAnn _ =
      if ctx.skipExprTypes then
        { sourceSpan: raw.span, meta: Nothing, typ: partialOnlyCfTy info.constraints, usage: Nothing }
      else
        typedAnn raw.span (schemeToCoreFnWith ctx.newtypesCF emptySubst Map.empty instScheme) Nothing

    -- Given dictionaries for this instance's constraints
    givens :: Array GivenDict
    givens =
      Array.mapWithIndex
        (\i c ->
          let
            dName = "dict_" <> show i
            dAnn =
              if ctx.skipExprTypes then emptyAnn raw.span
              else typedAnn raw.span (CFAdt c.classFqn (map (tyToCoreFnWith ctx.newtypesCF emptySubst Map.empty) c.args)) Nothing
          in
            { constraint: c
            , expr: Var dAnn (Qualified Nothing dName)
            }
        )
        info.constraints

    zctx :: ZonkCtx
    zctx =
      { subst: emptySubst
      , nextMeta: 0
      , metaNames: Map.empty
      , classMap: ctx.allClassesByFqn
      , givens
      , expandedGivens: prepareExpandedGivens ctx.skipExprTypes ctx.newtypesCF raw.span emptySubst Map.empty ctx.allClassesByFqn givens
      , instances: ctx.instances
      , forbidNames: localInstNames
      , newtypesCF: ctx.newtypesCF
      , newPtrMemo: ctx.perf.newPtrMemo
      , tyMemo: if ctx.skipExprTypes then ctx.sizeMemo else ctx.perf.newPtrMemo 64
      , sizeMemo: ctx.sizeMemo
      , groundMemo: ctx.groundMemo
      , skipExprTypes: ctx.skipExprTypes
      }

  if raw.isNewtypeDerive then do
    -- `derive newtype instance`: unwrap the last class argument to its underlying newtype field type
    -- and delegate directly to the underlying dictionary.
    { init: initArgs, last: lastArg } <- case Array.unsnoc info.args of
      Just p -> Right p
      Nothing -> Left (typeErr raw.span ("derive newtype instance requires at least 1 class argument"))
    underlyingTy <- unwrapNewtypeArg raw.span ctx.newtypes lastArg
    let underlyingC = { classFqn: info.classFqn, args: Array.snoc initArgs underlyingTy }
    Tuple dictExpr cache1 <- solveConstraintCached raw.span emptySubst Map.empty ctx.allClassesByFqn givens ctx.instances localInstNames underlyingC cache0
    let
      fullExpr =
        wrapConstraintLambdasWith ctx.skipExprTypes ctx.newtypesCF "dict_" raw.span info.constraints
          (\_ -> tyToCoreFnMemoWithSize (Just ctx.sizeMemo) Nothing ctx.newtypesCF emptySubst Map.empty instHeadTy)
          dictExpr
      bindAnn = mkInstBindAnn unit
    if exprMentionsIdent ctx.modName raw.name fullExpr then
      Right (Tuple (Rec [ { ann: bindAnn, ident: raw.name, expr: fullExpr } ]) cache1)
    else
      Right (Tuple (NonRec bindAnn raw.name fullExpr) cache1)
  else do
    -- Check every required method of the class
    let
      methodImplMap = foldl (\m im -> Map.insert im.name im m) Map.empty raw.methods
      hasFailConstraint = Array.any (\c -> c.classFqn == [ "Prim", "TypeError", "Fail" ]) info.constraints
    Tuple methodCoreFields cache1 <- traverseStateEither
      (\(Tuple mName mRawTy) c ->
        case Map.lookup mName methodImplMap of
          Nothing ->
            if hasFailConstraint then
              let
                mAnn =
                  if ctx.skipExprTypes then emptyAnn raw.span
                  else
                    let expectedFull = substRigid varMap mRawTy
                        mCfTy = tyToCoreFnMemoWithSize (Just ctx.sizeMemo) Nothing ctx.newtypesCF emptySubst Map.empty expectedFull
                    in typedAnn raw.span mCfTy Nothing
              in
                Right (Tuple (Tuple mName (Literal mAnn (ObjectLiteral []))) c)
            else
              Left (typeErr raw.span ("missing method `" <> mName <> "` in instance " <> raw.name))
          Just impl -> do
            let
              expectedFull = substRigid varMap mRawTy
              expectedSc = flattenTopScheme expectedFull
              methodGivens =
                Array.mapWithIndex
                  (\i sc ->
                    let
                      dName = "mdict_" <> show i
                      dAnn =
                        if ctx.skipExprTypes then emptyAnn impl.span
                        else typedAnn impl.span (CFAdt sc.classFqn (map (tyToCoreFnWith ctx.newtypesCF emptySubst Map.empty) sc.args)) Nothing
                    in
                      { constraint: sc
                      , expr: Var dAnn (Qualified Nothing dName)
                      }
                  )
                  expectedSc.constraints
              wrapped = wrapInstMethod impl
            Tuple tExpr st2 <- checkExpr ctx impl.span wrapped expectedSc.ty (emptyUnifyStateWith ctx.groundMemo)
            let allMethodGivens = givens <> methodGivens
            st3 <- improveConstraints impl.span ctx.allClassesByFqn allMethodGivens ctx.instances (collectTExprConstraints st2.subst tExpr) st2
            let methodMemo = if ctx.skipExprTypes then zctx.tyMemo else ctx.perf.newPtrMemo 64
            let methodExpandedGivens = prepareExpandedGivens ctx.skipExprTypes ctx.newtypesCF impl.span st3.subst Map.empty ctx.allClassesByFqn allMethodGivens
            Tuple coreE0 c' <- zonkExpr (zctx { subst = st3.subst, nextMeta = st3.nextMeta, givens = allMethodGivens, expandedGivens = methodExpandedGivens, tyMemo = methodMemo }) tExpr c
            let
              coreE =
                wrapConstraintLambdasWith ctx.skipExprTypes ctx.newtypesCF "mdict_" impl.span expectedSc.constraints
                  (\_ -> tyToCoreFnMemoWithSize (Just ctx.sizeMemo) (Just methodMemo) ctx.newtypesCF st3.subst Map.empty expectedSc.ty)
                  coreE0
            Right (Tuple (Tuple mName coreE) c')
      )
      cls.methods
      cache0

    -- Resolve every superclass dictionary and wrap in `\$__unused -> superDict`
    Tuple superCoreFields cache2 <- traverseStateEither
      (\(Tuple idx sc) c -> do
        let
          instSuper = substRigidConstraint varMap sc
          superShort = case Array.last sc.classFqn of
            Just s -> s
            Nothing -> "Super"
          fieldName = superShort <> show idx
          thunkAnn =
            if ctx.skipExprTypes then emptyAnn raw.span
            else
              let superDictCfTy = CFAdt instSuper.classFqn (map (tyToCoreFnWith ctx.newtypesCF emptySubst Map.empty) instSuper.args)
                  thunkTy = CFFunc [ CFRecord (CFRow [] Nothing) ] superDictCfTy
              in typedAnn raw.span thunkTy Nothing
        Tuple superExpr c' <- solveConstraintCached raw.span emptySubst Map.empty ctx.allClassesByFqn givens ctx.instances localInstNames instSuper c
        let thunk = Abs thunkAnn "$__unused" superExpr
        Right (Tuple (Tuple fieldName thunk) c')
      )
      (Array.mapWithIndex Tuple cls.superclasses)
      cache1

    -- Build `App (TypeApp... (Var Mod.Class$Dict) info.args...) (ObjectLiteral fields)`
    let
      dictExpr =
        if ctx.skipExprTypes then
          let
            dictCtorVar = Var (metaAnn raw.span (Just IsNewtype)) (Qualified (Just cls.modName) cls.dictCtorName)
            objLit = Literal (emptyAnn raw.span) (ObjectLiteral (methodCoreFields <> superCoreFields))
          in
            App (emptyAnn raw.span) dictCtorVar objLit
        else
          let
            methodRowFields =
              map (\(Tuple mName mRawTy) -> Tuple mName (tyToCoreFnMemoWithSize (Just ctx.sizeMemo) Nothing ctx.newtypesCF emptySubst Map.empty (substRigid varMap mRawTy))) cls.methods
            superRowFields =
              Array.mapWithIndex
                (\idx sc ->
                  let
                    instSuper = substRigidConstraint varMap sc
                    sname = case Array.last sc.classFqn of
                      Just s -> s <> show idx
                      Nothing -> "Super" <> show idx
                    sTy = CFFunc [ CFRecord (CFRow [] Nothing) ] (CFAdt instSuper.classFqn (map (tyToCoreFnMemoWithSize (Just ctx.sizeMemo) Nothing ctx.newtypesCF emptySubst Map.empty) instSuper.args))
                  in
                    Tuple sname sTy
                )
                cls.superclasses
            dictRecTy = CFRecord (CFRow (methodRowFields <> superRowFields) Nothing)
            instHeadCfTy = tyToCoreFnMemoWithSize (Just ctx.sizeMemo) Nothing ctx.newtypesCF emptySubst Map.empty instHeadTy
            dictCtorBaseTy =
              let
                rawMethodRows = map (\(Tuple mName mRawTy) -> Tuple mName (tyToCoreFnMemoWithSize (Just ctx.sizeMemo) Nothing ctx.newtypesCF emptySubst Map.empty mRawTy)) cls.methods
                rawSuperRows =
                  Array.mapWithIndex
                    (\idx sc ->
                      let
                        sname = case Array.last sc.classFqn of
                          Just s -> s <> show idx
                          Nothing -> "Super" <> show idx
                        sTy = CFFunc [ CFRecord (CFRow [] Nothing) ] (CFAdt sc.classFqn (map (tyToCoreFnWith ctx.newtypesCF emptySubst Map.empty) sc.args))
                      in
                        Tuple sname sTy
                    )
                    cls.superclasses
                rawRec = CFRecord (CFRow (rawMethodRows <> rawSuperRows) Nothing)
                rawAdt = CFAdt cls.fqn (map CFTypeVar cls.typeVars)
                fn = CFFunc [ rawRec ] rawAdt
              in
                if Array.null cls.typeVars then fn else CFForAll cls.typeVars fn
            dictCtorVar =
              Var (typedAnn raw.span dictCtorBaseTy (Just IsNewtype)) (Qualified (Just cls.modName) cls.dictCtorName)
            dictCtorApplied =
              foldl
                (\e argTy ->
                  let cfArg = tyToCoreFnWith ctx.newtypesCF emptySubst Map.empty argTy
                  in TypeApp (typedAnn raw.span (CFFunc [ dictRecTy ] instHeadCfTy) Nothing) e cfArg
                )
                dictCtorVar
                info.args
            objLit = Literal (typedAnn raw.span dictRecTy Nothing) (ObjectLiteral (methodCoreFields <> superCoreFields))
          in
            App (typedAnn raw.span instHeadCfTy Nothing) dictCtorApplied objLit

      -- Wrap in leading dictionary lambdas `Abs "dict_0" ...`
      fullExpr =
        wrapConstraintLambdasWith ctx.skipExprTypes ctx.newtypesCF "dict_" raw.span info.constraints
          (\_ -> tyToCoreFnMemoWithSize (Just ctx.sizeMemo) Nothing ctx.newtypesCF emptySubst Map.empty instHeadTy)
          dictExpr
      bindAnn = mkInstBindAnn unit

    -- Use `Rec` if the instance references itself (e.g. `Eq (List a)`), else `NonRec`
    if exprMentionsIdent ctx.modName raw.name fullExpr then
      Right (Tuple (Rec [ { ann: bindAnn, ident: raw.name, expr: fullExpr } ]) cache2)
    else
      Right (Tuple (NonRec bindAnn raw.name fullExpr) cache2)

unwrapNewtypeArg
  :: SourceSpan
  -> Map String { typeVars :: Array String, fieldType :: Ty }
  -> Ty
  -> Either String Ty
unwrapNewtypeArg sp ntMap arg = case arg of
  TAdt fqn ntArgs -> case Map.lookup (modNameKey fqn) ntMap of
    Nothing -> Left (typeErr sp ("derive newtype instance requires a local newtype, got: " <> intercalate "." fqn))
    Just nt ->
      let
        nPassed = Array.length ntArgs
        nParams = Array.length nt.typeVars
      in
        if nPassed > nParams then
          Left (typeErr sp ("too many type arguments to newtype " <> intercalate "." fqn))
        else do
          let
            trailingVars = Array.drop nPassed nt.typeVars
            passedVars = Array.take nPassed nt.typeVars
            subMap = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip passedVars ntArgs)
          etaField <- stripTrailingVars sp trailingVars nt.fieldType
          Right (substRigid subMap etaField)
  _ -> Left (typeErr sp "derive newtype instance requires a local newtype type constructor")

stripTrailingVars :: SourceSpan -> Array String -> Ty -> Either String Ty
stripTrailingVars sp vars ty0 =
  foldr step (Right ty0) vars
  where
  step v acc = case acc of
    Left err -> Left err
    Right t -> case t of
      TArray (TRigid u) | u == v -> Right (TAdt [ "Prim", "Array" ] [])
      TFunc dom (TRigid u) | u == v -> Right (TAdt [ "Prim", "Function" ] [ dom ])
      TRecord (TRigid u) | u == v -> Right (TAdt [ "Prim", "Record" ] [])
      TAdt fqn args -> case Array.unsnoc args of
        Just { init, last: TRigid u } | u == v -> Right (mkAdtApp fqn init)
        _ -> Left (typeErr sp ("cannot eta-reduce newtype field over type variable " <> v))
      TApp c args -> case Array.unsnoc args of
        Just { init, last: TRigid u } | u == v ->
          Right (if Array.null init then c else TApp c init)
        _ -> Left (typeErr sp ("cannot eta-reduce newtype field over type variable " <> v))
      _ -> Left (typeErr sp ("cannot eta-reduce newtype field over type variable " <> v))

wrapInstMethod :: InstanceMethodDecl -> SurfaceExpr
wrapInstMethod m =
  let
    withWhere =
      if Array.null m.whereBinds then m.body
      else ExprLet m.span m.whereBinds m.body
  in
    if Array.null m.params then withWhere
    else ExprLam m.span m.params withWhere

wrapConstraintLambdasWith
  :: Boolean
  -> Map String (Array NewtypeCFInfo)
  -> String
  -> SourceSpan
  -> Array TyConstraint
  -> (Unit -> CoreFnType)
  -> Expr
  -> Expr
wrapConstraintLambdasWith skipExprTypes ntByLast prefix span cs mkBodyCfTy bodyExpr =
  if Array.null cs then bodyExpr
  else if skipExprTypes then
    goUntyped 0 cs
  else
    let bodyCfTy = mkBodyCfTy unit
    in goTyped bodyCfTy 0 cs
  where
  goUntyped idx rem = case Array.uncons rem of
    Nothing -> bodyExpr
    Just { head: _, tail: rest } ->
      let
        dName = prefix <> show idx
        ann = { sourceSpan: span, meta: Nothing, typ: partialOnlyCfTy rem, usage: Nothing }
      in
        Abs ann dName (goUntyped (idx + 1) rest)

  goTyped bodyCfTy idx rem = case Array.uncons rem of
    Nothing -> bodyExpr
    Just { head: _, tail: rest } ->
      let
        dName = prefix <> show idx
        stepTy =
          CFConstrainedType
            (map (\c -> Tuple c.classFqn (map (tyToCoreFnWith ntByLast emptySubst Map.empty) c.args)) rem)
            bodyCfTy
      in
        Abs (typedAnn span stepTy Nothing) dName (goTyped bodyCfTy (idx + 1) rest)

metaAnn :: SourceSpan -> Maybe Meta -> Ann
metaAnn sp meta = { sourceSpan: sp, meta, typ: Nothing, usage: Nothing }

partialOnlyCfTy :: Array TyConstraint -> Maybe CoreFnType
partialOnlyCfTy cs =
  if Array.any (\c -> c.classFqn == [ "Prim", "Partial" ]) cs then
    Just (CFConstrainedType [ Tuple [ "Prim", "Partial" ] [] ] CFAny)
  else
    Nothing

partialOnlySchemeCfTy :: Scheme -> Maybe CoreFnType
partialOnlySchemeCfTy sc = partialOnlyCfTy sc.constraints

partialOnlyTyCfTy :: Subst -> Ty -> Maybe CoreFnType
partialOnlyTyCfTy subst ty =
  case derefMeta subst ty of
    TConstrained cs _ -> partialOnlyCfTy cs
    TForall _ _ body -> partialOnlyTyCfTy subst body
    _ -> Nothing

texprTy :: TExpr -> Ty
texprTy = case _ of
  TVar ann _ -> ann.ty
  TInstVar ann _ _ _ -> ann.ty
  TDictApp ann _ _ -> ann.ty
  TAbsDicts ann _ _ -> ann.ty
  TLiteral ann _ -> ann.ty
  TAccessor ann _ _ -> ann.ty
  TObjectUpdate ann _ _ -> ann.ty
  TAbs ann _ _ -> ann.ty
  TAppExpr ann _ _ -> ann.ty
  TCase ann _ _ -> ann.ty
  TLet ann _ _ -> ann.ty

scrutineeShallowCfTy :: Subst -> TExpr -> Maybe CoreFnType
scrutineeShallowCfTy subst e =
  case derefMeta subst (texprTy e) of
    TBoolean -> Just CFBoolean
    TAdt fqn _ -> Just (CFAdt fqn [])
    _ -> Nothing

setExprAnnTyp :: Maybe CoreFnType -> Expr -> Expr
setExprAnnTyp mTy = case mTy of
  Nothing -> identity
  Just _ -> case _ of
    Var ann q -> Var (ann { typ = mTy }) q
    Literal ann l -> Literal (ann { typ = mTy }) l
    Constructor ann tn cn fs -> Constructor (ann { typ = mTy }) tn cn fs
    Accessor ann f e -> Accessor (ann { typ = mTy }) f e
    ObjectUpdate ann e cp us -> ObjectUpdate (ann { typ = mTy }) e cp us
    Abs ann p b -> Abs (ann { typ = mTy }) p b
    App ann f a -> App (ann { typ = mTy }) f a
    TypeApp ann e t -> TypeApp (ann { typ = mTy }) e t
    Case ann scs alts -> Case (ann { typ = mTy }) scs alts
    Let ann bs b -> Let (ann { typ = mTy }) bs b

selectResidualConstraints
  :: SourceSpan
  -> Subst
  -> Map Int String
  -> Map String ClassInfo
  -> InstanceIndex
  -> Set String
  -> Set String
  -> Array TyConstraint
  -> Array TyConstraint
selectResidualConstraints span subst metaNames classMap instances forbidNames quantSet cs =
  let
    probeCache = emptyDictCacheWithOpts true purePerfOps [] Map.empty
    mentionsQuant c =
      c.classFqn == [ "Prim", "Partial" ]
        || Array.any (\arg -> Array.any (\v -> Set.member v quantSet) (Array.fromFoldable (freeRigidVars arg))) c.args
    isSolved c =
      if isPrimMagicConstraint c.classFqn then false
      else
        case solveConstraintCached span subst metaNames classMap [] instances forbidNames c probeCache of
          Right _ -> true
          Left _ -> false
  in
    Array.filter (\c -> mentionsQuant c && not (isSolved c)) cs

simplifyConstraints :: SourceSpan -> Map String ClassInfo -> Array TyConstraint -> Array TyConstraint
simplifyConstraints span classMap cs0 =
  let
    deduped =
      (foldl
        (\acc c ->
          let k = showConstraint emptySubst c
          in if Set.member k acc.seen then acc else { seen: Set.insert k acc.seen, out: Array.snoc acc.out c }
        )
        { seen: Set.empty, out: [] }
        cs0).out
    emptyInsts = indexInstances []
    probeCache = emptyDictCacheWithOpts true purePerfOps [] Map.empty
    entailedBy others c =
      if isPrimMagicConstraint c.classFqn then false
      else
        let
          gs =
            Array.mapWithIndex
              (\i oc -> { constraint: oc, expr: Var (emptyAnn span) (Qualified Nothing ("p_" <> show i)) })
              others
        in
          case solveConstraintCached span emptySubst Map.empty classMap gs emptyInsts Set.empty c probeCache of
            Right _ -> true
            Left _ -> false
    prune kept idx = case Array.index deduped idx of
      Nothing -> kept
      Just c ->
        let
          rest = Array.drop (idx + 1) deduped
          others = kept <> rest
        in
          if entailedBy others c then prune kept (idx + 1)
          else prune (Array.snoc kept c) (idx + 1)
  in
    prune [] 0

applyDictsToSelfRef :: ModuleName -> String -> Array Expr -> Expr -> Expr
applyDictsToSelfRef modName target dictVars = go
  where
  go = case _ of
    Var ann q@(Qualified (Just mn) n) | mn == modName && n == target ->
      foldl (\acc d -> App ann acc d) (Var ann q) dictVars
    Var ann q -> Var ann q
    Literal ann lit -> Literal ann (mapLit go lit)
    Constructor ann tn cn fs -> Constructor ann tn cn fs
    Accessor ann f e -> Accessor ann f (go e)
    ObjectUpdate ann e cp fs -> ObjectUpdate ann (go e) cp (map (\(Tuple k v) -> Tuple k (go v)) fs)
    Abs ann p b -> Abs ann p (go b)
    App ann f x -> App ann (go f) (go x)
    TypeApp ann e ty -> TypeApp ann (go e) ty
    Case ann scs alts -> Case ann (map go scs) (map goAlt alts)
    Let ann binds body -> Let ann (map goBind binds) (go body)

  goAlt (CaseAlternative bs rhs) =
    CaseAlternative bs
      (case rhs of
        Right e -> Right (go e)
        Left gs -> Left (map (\(Tuple g e) -> Tuple (go g) (go e)) gs)
      )

  goBind = case _ of
    NonRec ann n e -> NonRec ann n (go e)
    Rec bs -> Rec (map (\b -> b { expr = go b.expr }) bs)

resolveTypeOpChain :: TypeLowerCtx -> TypeExpr -> TypeExpr
resolveTypeOpChain tctx expr0 =
  let
    flatten acc = case _ of
      TyOp sp lhs mMod op rhs ->
        let
          fixity = case mMod of
            Nothing -> Map.lookup op tctx.typeOpFixities
            Just mn -> qLookup mn op tctx.qTypeOpFixities
          prec = case fixity of
            Just f -> f.prec
            Nothing -> 9
          assoc = case fixity of
            Just f -> f.assoc
            Nothing -> InfixRight
        in
          flatten (Array.snoc acc { sp, mMod, op, prec, assoc, lhs }) rhs
      lastTy -> Tuple acc lastTy
    Tuple segs lastTy = flatten [] expr0
    applyOp opEntry vals = case Array.unsnoc vals of
      Just { init: init1, last: r } -> case Array.unsnoc init1 of
        Just { init: init2, last: l } ->
          Array.snoc init2 (TyApp opEntry.sp (TyApp opEntry.sp (TyCon opEntry.sp opEntry.mMod opEntry.op) l) r)
        Nothing -> vals
      Nothing -> vals
    popHigher inc vals stack = case Array.unsnoc stack of
      Nothing -> Tuple vals stack
      Just { init, last: top } ->
        if top.prec > inc.prec || (top.prec == inc.prec && top.assoc == InfixLeft) then
          popHigher inc (applyOp top vals) init
        else
          Tuple vals stack
    drain vals stack = case Array.unsnoc stack of
      Nothing -> case Array.last vals of
        Just res -> res
        Nothing -> expr0
      Just { init, last: top } -> drain (applyOp top vals) init
    step { vals, stack } seg =
      let
        vals1 = Array.snoc vals seg.lhs
        Tuple vals2 stack2 = popHigher seg vals1 stack
      in
        { vals: vals2, stack: Array.snoc stack2 seg }
    finalSt = foldl step { vals: [], stack: [] } segs
  in
    drain (Array.snoc finalSt.vals lastTy) finalSt.stack

exprMentionsIdent :: ModuleName -> String -> Expr -> Boolean
exprMentionsIdent modName target = go
  where
  go = case _ of
    Var _ (Qualified (Just mn) n) -> mn == modName && n == target
    Var _ _ -> false
    Literal _ lit -> litMentions lit
    Constructor _ _ _ _ -> false
    Accessor _ _ e -> go e
    ObjectUpdate _ e _ fs -> go e || Array.any (\(Tuple _ v) -> go v) fs
    Abs _ _ b -> go b
    App _ f x -> go f || go x
    TypeApp _ e _ -> go e
    Case _ scs alts -> Array.any go scs || Array.any altMentions alts
    Let _ binds b -> Array.any bindMentions binds || go b
  litMentions = case _ of
    ArrayLiteral xs -> Array.any go xs
    ObjectLiteral fs -> Array.any (\(Tuple _ v) -> go v) fs
    _ -> false
  altMentions (CaseAlternative _ res) = case res of
    Left gs -> Array.any (\(Tuple g e) -> go g || go e) gs
    Right e -> go e
  bindMentions = case _ of
    NonRec _ _ e -> go e
    Rec bs -> Array.any (\b -> go b.expr) bs

-- | Topologically sort top-level value and instance `Bind`s by same-module references,
-- | grouping cycles (including self-recursion and value/instance mutual recursion) into `Rec`.
topoSortCoreBinds :: ModuleName -> Array Bind -> Array Bind
topoSortCoreBinds modName binds =
  let
    flat = Array.concatMap flattenBind binds
    itemMap = foldl (\m it -> Map.insert it.ident it m) Map.empty flat
    nodes =
      map
        (\it ->
          { name: it.ident
          , deps: collectSameModRefs modName it.expr
          }
        )
        flat
    sccs = computeSCCs nodes
  in
    Array.mapMaybe
      (\scc -> case scc of
        Acyclic n ->
          map (\it -> NonRec it.ann it.ident it.expr) (Map.lookup n itemMap)
        Cyclic ns ->
          let xs = Array.mapMaybe (\n -> Map.lookup n itemMap) ns
          in if Array.null xs then Nothing else Just (Rec xs)
      )
      sccs
  where
  flattenBind = case _ of
    NonRec ann ident expr -> [ { ann, ident, expr } ]
    Rec xs -> xs

collectSameModRefs :: ModuleName -> Expr -> Set String
collectSameModRefs modName = go Set.empty
  where
  go s = case _ of
    Var _ (Qualified (Just mn) n) | mn == modName ->
      if Set.member n s then s else Set.insert n s
    Var _ _ -> s
    Literal _ lit -> case lit of
      ArrayLiteral xs -> foldl go s xs
      ObjectLiteral fs -> foldl (\acc (Tuple _ v) -> go acc v) s fs
      _ -> s
    Constructor _ _ _ _ -> s
    Accessor _ _ e -> go s e
    ObjectUpdate _ e _ fs -> foldl (\acc (Tuple _ v) -> go acc v) (go s e) fs
    Abs _ _ b -> go s b
    App _ f x -> go (go s f) x
    TypeApp _ e _ -> go s e
    Case _ scs alts -> foldl goAlt (foldl go s scs) alts
    Let _ bs b -> go (foldl goBind s bs) b
  goAlt s (CaseAlternative _ res) = case res of
    Left gs -> foldl (\acc (Tuple g e) -> go (go acc g) e) s gs
    Right e -> go s e
  goBind s = case _ of
    NonRec _ _ e -> go s e
    Rec xs -> foldl (\acc x -> go acc x.expr) s xs

collectReferencedModules :: Array Bind -> Array (Tuple ModuleName (Array String)) -> Array ModuleName
collectReferencedModules binds reExps =
  let
    addMod s mn =
      let k = modNameKey mn
      in if Map.member k s then s else Map.insert k mn s
    fromReExps = foldl (\s (Tuple mn _) -> addMod s mn) Map.empty reExps
  in
    Array.fromFoldable (Map.values (foldl addBind fromReExps binds))
  where
  addModKey s mn =
    let k = modNameKey mn
    in if Map.member k s then s else Map.insert k mn s
  addBind s = case _ of
    NonRec _ _ e -> addExpr s e
    Rec bs -> foldl (\acc b -> addExpr acc b.expr) s bs
  addExpr s = case _ of
    Var _ (Qualified (Just mn) _) -> addModKey s mn
    Var _ _ -> s
    Literal _ lit -> addLit s lit
    Constructor _ _ _ _ -> s
    Accessor _ _ e -> addExpr s e
    ObjectUpdate _ e _ fs -> foldl (\acc (Tuple _ v) -> addExpr acc v) (addExpr s e) fs
    Abs _ _ b -> addExpr s b
    App _ f x -> addExpr (addExpr s f) x
    TypeApp _ e _ -> addExpr s e
    Case _ scs alts -> foldl addAlt (foldl addExpr s scs) alts
    Let _ bs b -> addExpr (foldl addBind s bs) b
  addLit s = case _ of
    ArrayLiteral xs -> foldl addExpr s xs
    ObjectLiteral fs -> foldl (\acc (Tuple _ v) -> addExpr acc v) s fs
    _ -> s
  addAlt s (CaseAlternative bs res) =
    let
      s1 = foldl addBinder s bs
    in
      case res of
        Left gs -> foldl (\acc (Tuple g e) -> addExpr (addExpr acc g) e) s1 gs
        Right e -> addExpr s1 e
  addBinder s = case _ of
    NullBinder _ -> s
    VarBinder _ _ -> s
    NamedBinder _ _ b -> addBinder s b
    LiteralBinder _ lit -> case lit of
      ArrayLiteral bs -> foldl addBinder s bs
      ObjectLiteral fs -> foldl (\acc (Tuple _ b) -> addBinder acc b) s fs
      _ -> s
    ConstructorBinder _ (Qualified m1 _) (Qualified m2 _) bs ->
      let
        s1 = case m1 of
          Just mn -> addModKey s mn
          Nothing -> s
        s2 = case m2 of
          Just mn -> addModKey s1 mn
          Nothing -> s1
      in
        foldl addBinder s2 bs

lowerForeign
  :: Boolean
  -> Map String (Array NewtypeCFInfo)
  -> TypeLowerCtx
  -> { span :: SourceSpan, name :: String, ty :: TypeExpr }
  -> Either String { name :: String, scheme :: Scheme, ann :: Ann }
lowerForeign skipExprTypes ntByLast tctx decl = do
  scheme <- lowerTypeToScheme tctx decl.ty
  let
    ann =
      if skipExprTypes then metaAnn decl.span (Just IsForeign)
      else typedAnn decl.span (schemeToCoreFnWith ntByLast emptySubst Map.empty scheme) (Just IsForeign)
  Right
    { name: decl.name
    , scheme
    , ann
    }

lowerSigMap :: TypeLowerCtx -> Map String TypeExpr -> Either String (Map String Scheme)
lowerSigMap tctx sigRaw =
  foldl
    (\acc (Tuple name tyExpr) -> case acc of
      Left err -> Left err
      Right m -> do
        scheme <- lowerTypeToScheme tctx tyExpr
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
  let
    meta =
      if c.isNewtype then Just IsNewtype
      else Just (IsConstructor c.ctorType c.fieldNames)
  in
    Map.insert (qualifiedIdent c.ctorName)
      { scheme: c.scheme
      , qualified: c.ctorName
      , meta
      }
      env

freeVarsValueDecl :: ModuleName -> ValueDeclInfo -> Set String
freeVarsValueDecl modName v = freeVarsExprIn (Just modName) Set.empty (wrapDeclExpr v)

wrapDeclExpr :: ValueDeclInfo -> SurfaceExpr
wrapDeclExpr v =
  let
    withWhere =
      if Array.null v.whereBinds then v.body
      else ExprLet v.span v.whereBinds v.body
  in
    if Array.null v.params then withWhere
    else ExprLam v.span v.params withWhere

splitRoundRobin :: forall a. Int -> Array a -> Array (Array a)
splitRoundRobin numChunks xs =
  let
    n = Array.length xs
    buildChunk ci = finishBuf (go ci emptyBuf)
      where
      go i buf =
        if i >= n then buf
        else case Array.index xs i of
          Nothing -> buf
          Just v -> go (i + numChunks) (pushBuf buf v)
  in
    Array.mapWithIndex (\ci _ -> buildChunk ci) (Array.replicate numChunks unit)

checkAnnotatedChunk
  :: CheckCtx
  -> Array { decl :: ValueDeclInfo, scheme :: Scheme }
  -> DictCache
  -> Either String (Tuple (Array Bind) DictCache)
checkAnnotatedChunk ctx items cache0 =
  case foldl step (Right (Tuple emptyBuf cache0)) items of
    Left err -> Left err
    Right (Tuple buf cacheF) -> Right (Tuple (finishBuf buf) cacheF)
  where
  step acc item = case acc of
    Left err -> Left err
    Right (Tuple buf cache) -> do
      Tuple declBind cache' <- checkOneAnnotatedDecl ctx item.decl item.scheme cache
      Right (Tuple (pushBuf buf declBind) cache')

checkOneAnnotatedDecl
  :: CheckCtx
  -> ValueDeclInfo
  -> Scheme
  -> DictCache
  -> Either String (Tuple Bind DictCache)
checkOneAnnotatedDecl ctx d explicitScheme cache0 = do
  let surfaceExpr = wrapDeclExpr d
  Tuple checkedExpr st2 <- checkExpr ctx d.span surfaceExpr explicitScheme.ty (emptyUnifyStateWith ctx.groundMemo)
  let
    givens =
      Array.mapWithIndex
        (\i c ->
          let
            dAnn =
              if ctx.skipExprTypes then emptyAnn d.span
              else typedAnn d.span (CFAdt c.classFqn (map (tyToCoreFnWith ctx.newtypesCF emptySubst Map.empty) c.args)) Nothing
          in { constraint: c, expr: Var dAnn (Qualified Nothing ("dict_" <> show i)) }
        )
        explicitScheme.constraints
  stImp <- improveConstraints d.span ctx.allClassesByFqn givens ctx.instances (collectTExprConstraints st2.subst checkedExpr) st2
  let
    mMemo = if ctx.skipExprTypes then ctx.sizeMemo else ctx.perf.newPtrMemo 128
    expandedGivens = prepareExpandedGivens ctx.skipExprTypes ctx.newtypesCF d.span stImp.subst Map.empty ctx.allClassesByFqn givens
    zctx =
      { subst: stImp.subst
      , nextMeta: stImp.nextMeta
      , metaNames: Map.empty
      , classMap: ctx.allClassesByFqn
      , givens
      , expandedGivens
      , instances: ctx.instances
      , forbidNames: Set.singleton d.name
      , newtypesCF: ctx.newtypesCF
      , newPtrMemo: ctx.perf.newPtrMemo
      , tyMemo: mMemo
      , sizeMemo: ctx.sizeMemo
      , groundMemo: ctx.groundMemo
      , skipExprTypes: ctx.skipExprTypes
      }
  Tuple coreBody cache' <- zonkExpr zctx checkedExpr cache0
  let
    coreExpr =
      wrapConstraintLambdasWith ctx.skipExprTypes ctx.newtypesCF "dict_" d.span explicitScheme.constraints
        (\_ -> tyToCoreFnMemoWithSize (Just ctx.sizeMemo) (Just mMemo) ctx.newtypesCF stImp.subst Map.empty explicitScheme.ty)
        coreBody
    ann =
      if ctx.skipExprTypes then
        { sourceSpan: d.span, meta: Nothing, typ: partialOnlySchemeCfTy explicitScheme, usage: Nothing }
      else
        typedAnn d.span (schemeToCoreFnMemoWithSize (Just ctx.sizeMemo) (Just mMemo) ctx.newtypesCF stImp.subst Map.empty explicitScheme) Nothing
  Right (Tuple (NonRec ann d.name coreExpr) cache')

-- | Top-level SCC checking loop.
checkTopSCCs
  :: CheckCtx
  -> Map String Scheme
  -> Map String ValueDeclInfo
  -> Array SCC
  -> DictCache
  -> Either String (Tuple3 (Array Bind) CheckCtx DictCache)
checkTopSCCs ctx0 sigSchemes valMap sccs cache0 =
  foldl step (Right (Tuple3 [] ctx0 cache0)) sccs
  where
  step acc scc = case acc of
    Left err -> Left err
    Right (Tuple3 binds ctx cache) -> do
      Tuple3 newBind ctx' cache' <- checkOneTopSCC ctx sigSchemes valMap scc cache
      Right (Tuple3 (Array.snoc binds newBind) ctx' cache')

checkOneTopSCC
  :: CheckCtx
  -> Map String Scheme
  -> Map String ValueDeclInfo
  -> SCC
  -> DictCache
  -> Either String (Tuple3 Bind CheckCtx DictCache)
checkOneTopSCC ctx sigSchemes valMap scc cache0 = do
  let
    names = case scc of
      Acyclic n -> [ n ]
      Cyclic ns -> ns
    sccForbid = Set.fromFoldable names
    isRec = case scc of
      Acyclic _ -> false
      Cyclic _ -> true
  decls <- traverseEither (\n -> case Map.lookup n valMap of
    Nothing -> Left ("internal error: missing decl " <> n)
    Just d -> Right d) names

  let
    allocInit (Tuple { env, localEnv, metas } st) d =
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
            Tuple { env: env', localEnv, metas } st
        Nothing ->
          case freshMeta st of
            Tuple m st' ->
              let
                binding =
                  { scheme: monoScheme m
                  , qualified: Qualified (Just ctx.modName) d.name
                  , meta: Nothing
                  }
                env' = Map.insert d.name binding env
                localEnv' = Map.insert d.name binding localEnv
              in
                Tuple { env: env', localEnv: localEnv', metas: Map.insert d.name m metas } st'

    Tuple { env: sccEnv, localEnv: sccLocalEnv, metas: sccMetas } st1 =
      foldl allocInit (Tuple { env: ctx.env, localEnv: Map.empty, metas: Map.empty } (emptyUnifyStateWith ctx.groundMemo)) decls
    sccCtx = ctx { env = sccEnv, localEnv = sccLocalEnv }

  Tuple checkedItems st2 <- checkDeclGroup sccCtx sigSchemes sccMetas decls st1

  finalRes <- foldl
    (\acc item -> case acc of
      Left err -> Left err
      Right st ->
        case Map.lookup item.name sigSchemes of
          Just explicitScheme -> do
            let
              givens =
                Array.mapWithIndex
                  (\i c ->
                    let
                      dAnn =
                        if ctx.skipExprTypes then emptyAnn item.span
                        else typedAnn item.span (CFAdt c.classFqn (map (tyToCoreFnWith ctx.newtypesCF emptySubst Map.empty) c.args)) Nothing
                    in { constraint: c, expr: Var dAnn (Qualified Nothing ("dict_" <> show i)) }
                  )
                  explicitScheme.constraints
            stImp <- improveConstraints item.span ctx.allClassesByFqn givens ctx.instances (collectTExprConstraints st2.subst item.expr) st2
            let
              solvedTy = applySubst stImp.subst item.ty
              wildMetas = freeMetas stImp.subst solvedTy
              genWild =
                if Array.null wildMetas then
                  { scheme: explicitScheme { ty = solvedTy }, metaNames: Map.empty }
                else
                  let g = generalizeWithConstraints Set.empty stImp.subst solvedTy explicitScheme.constraints
                  in
                    { scheme: explicitScheme { vars = explicitScheme.vars <> g.scheme.vars, ty = g.scheme.ty }
                    , metaNames: g.metaNames
                    }
              mMemo = if ctx.skipExprTypes then ctx.sizeMemo else ctx.perf.newPtrMemo 128
              expandedGivens = prepareExpandedGivens ctx.skipExprTypes ctx.newtypesCF item.span stImp.subst genWild.metaNames ctx.allClassesByFqn givens
              zctx =
                { subst: stImp.subst
                , nextMeta: stImp.nextMeta
                , metaNames: genWild.metaNames
                , classMap: ctx.allClassesByFqn
                , givens
                , expandedGivens
                , instances: ctx.instances
                , forbidNames: sccForbid
                , newtypesCF: ctx.newtypesCF
                , newPtrMemo: ctx.perf.newPtrMemo
                , tyMemo: mMemo
                , sizeMemo: ctx.sizeMemo
                , groundMemo: ctx.groundMemo
                , skipExprTypes: ctx.skipExprTypes
                }
            Tuple coreBody cache' <- zonkExpr zctx item.expr st.cache
            let
              finalScheme = genWild.scheme
              coreExpr =
                wrapConstraintLambdasWith ctx.skipExprTypes ctx.newtypesCF "dict_" item.span finalScheme.constraints
                  (\_ -> tyToCoreFnMemoWithSize (Just ctx.sizeMemo) (Just mMemo) ctx.newtypesCF stImp.subst genWild.metaNames finalScheme.ty)
                  coreBody
              ann =
                if ctx.skipExprTypes then
                  { sourceSpan: item.span, meta: Nothing, typ: partialOnlySchemeCfTy finalScheme, usage: Nothing }
                else
                  typedAnn item.span (schemeToCoreFnMemoWithSize (Just ctx.sizeMemo) (Just mMemo) ctx.newtypesCF stImp.subst genWild.metaNames finalScheme) Nothing
              binding =
                { scheme: finalScheme
                , qualified: Qualified (Just ctx.modName) item.name
                , meta: Nothing
                }
              env' = Map.insert item.name binding st.env
              qEnv' = qInsert ctx.modName item.name binding st.qEnv
            Right { env: env', qEnv: qEnv', coreItems: Array.snoc st.coreItems { ann, ident: item.name, expr: coreExpr }, cache: cache' }
          Nothing -> do
            let rawCs = collectTExprConstraints st2.subst item.expr
            stImp <- improveConstraints item.span ctx.allClassesByFqn [] ctx.instances rawCs st2
            let
              csSub = map (\c -> c { args = map (applySubst stImp.subst) c.args }) rawCs
              gen = generalizeWithConstraints Set.empty stImp.subst item.ty csSub
              metaToRigid = metaNamesToRigid gen.metaNames
              csRigid = map (\c -> c { args = map (applySubst metaToRigid) c.args }) csSub
              quantSet = Set.fromFoldable gen.scheme.vars
              residual0 =
                selectResidualConstraints item.span stImp.subst gen.metaNames ctx.allClassesByFqn ctx.instances sccForbid quantSet csRigid
              residual1 = simplifyConstraints item.span ctx.allClassesByFqn residual0
              mMemo = if ctx.skipExprTypes then ctx.sizeMemo else ctx.perf.newPtrMemo 128
              givens =
                Array.mapWithIndex
                  (\i c ->
                    let
                      dAnn =
                        if ctx.skipExprTypes then emptyAnn item.span
                        else typedAnn item.span (CFAdt c.classFqn (map (tyToCoreFnWith ctx.newtypesCF emptySubst Map.empty) c.args)) Nothing
                    in { constraint: c, expr: Var dAnn (Qualified Nothing ("dict_" <> show i)) }
                  )
                  residual1
              expandedGivens = prepareExpandedGivens ctx.skipExprTypes ctx.newtypesCF item.span stImp.subst gen.metaNames ctx.allClassesByFqn givens
              zctx =
                { subst: stImp.subst
                , nextMeta: stImp.nextMeta
                , metaNames: gen.metaNames
                , classMap: ctx.allClassesByFqn
                , givens
                , expandedGivens
                , instances: ctx.instances
                , forbidNames: sccForbid
                , newtypesCF: ctx.newtypesCF
                , newPtrMemo: ctx.perf.newPtrMemo
                , tyMemo: mMemo
                , sizeMemo: ctx.sizeMemo
                , groundMemo: ctx.groundMemo
                , skipExprTypes: ctx.skipExprTypes
                }
            Tuple coreBody0 cache' <- zonkExpr zctx item.expr st.cache
            let
              needsPartial =
                not (Array.any (\c -> c.classFqn == [ "Prim", "Partial" ]) residual1)
                  && ctx.checkPartialExpr coreBody0
              finalConstraints =
                if needsPartial then
                  Array.snoc residual1 { classFqn: [ "Prim", "Partial" ], args: [] }
                else
                  residual1
              finalScheme = gen.scheme { constraints = finalConstraints }
              dictVars =
                Array.mapWithIndex
                  (\i c ->
                    let
                      dAnn =
                        if ctx.skipExprTypes then emptyAnn item.span
                        else typedAnn item.span (CFAdt c.classFqn (map (tyToCoreFnWith ctx.newtypesCF emptySubst Map.empty) c.args)) Nothing
                    in Var dAnn (Qualified Nothing ("dict_" <> show i))
                  )
                  finalConstraints
              coreBody =
                if isRec && not (Array.null dictVars) then
                  applyDictsToSelfRef ctx.modName item.name dictVars coreBody0
                else
                  coreBody0
              coreExpr =
                wrapConstraintLambdasWith ctx.skipExprTypes ctx.newtypesCF "dict_" item.span finalConstraints
                  (\_ -> tyToCoreFnMemoWithSize (Just ctx.sizeMemo) (Just mMemo) ctx.newtypesCF stImp.subst gen.metaNames finalScheme.ty)
                  coreBody
              ann =
                if ctx.skipExprTypes then
                  { sourceSpan: item.span, meta: Nothing, typ: partialOnlySchemeCfTy finalScheme, usage: Nothing }
                else
                  typedAnn item.span (schemeToCoreFnMemoWithSize (Just ctx.sizeMemo) (Just mMemo) ctx.newtypesCF stImp.subst gen.metaNames finalScheme) Nothing
              binding =
                { scheme: finalScheme
                , qualified: Qualified (Just ctx.modName) item.name
                , meta: Nothing
                }
              env' = Map.insert item.name binding st.env
              qEnv' = qInsert ctx.modName item.name binding st.qEnv
            Right { env: env', qEnv: qEnv', coreItems: Array.snoc st.coreItems { ann, ident: item.name, expr: coreExpr }, cache: cache' }
    )
    (Right { env: ctx.env, qEnv: ctx.qEnv, coreItems: [], cache: cache0 })
    checkedItems

  let
    finalBind =
      if isRec then
        Rec finalRes.coreItems
      else
        case Array.head finalRes.coreItems of
          Just b -> NonRec b.ann b.ident b.expr
          Nothing -> Rec []

  Right (Tuple3 finalBind (ctx { env = finalRes.env, qEnv = finalRes.qEnv, localEnv = Map.empty }) finalRes.cache)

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
            let Tuple expectedTy st1 = instantiateWildcards scheme.ty st
            Tuple e st2 <- checkExpr ctx d.span surfaceExpr expectedTy st1
            Right (Tuple3 e expectedTy st2)
          Nothing -> do
            Tuple3 e t st1 <- inferExpr ctx surfaceExpr st
            st2 <- case Map.lookup d.name sccMetas of
              Just m -> unify d.span m t st1
              Nothing -> Right st1
            Right (Tuple3 e t st2)
      Right (Tuple (Array.snoc items { name: d.name, span: d.span, expr: checkedExpr, ty: inferredTy }) st')

-- | Expression type inference.
inferExpr :: CheckCtx -> SurfaceExpr -> UnifyState -> Either String (Tuple3 TExpr Ty UnifyState)
inferExpr ctx expr st0 = case expr of
  ExprInt span n ->
    Right (Tuple3 (TLiteral { span, ty: TInt, meta: Nothing } (IntLiteral n)) TInt st0)
  ExprNumber span n ->
    Right (Tuple3 (TLiteral { span, ty: TNumber, meta: Nothing } (NumberLiteral n)) TNumber st0)
  ExprString span s ->
    Right (Tuple3 (TLiteral { span, ty: TString, meta: Nothing } (StringLiteral s)) TString st0)
  ExprChar span c ->
    Right (Tuple3 (TLiteral { span, ty: TChar, meta: Nothing } (CharLiteral c)) TChar st0)
  ExprBool span b ->
    Right (Tuple3 (TLiteral { span, ty: TBoolean, meta: Nothing } (BooleanLiteral b)) TBoolean st0)
  ExprWildcard span ->
    Left (typeErr span "unexpected wildcard `_` in expression")
  ExprNegate span inner ->
    inferExpr ctx (ExprApp span (ExprVar span Nothing "negate") inner) st0
  ExprAdo span _ _ _ ->
    Left (typeErr span "internal error: ExprAdo was not desugared")
  ExprArray span elems -> do
    let Tuple elemTy st1 = freshMeta st0
    Tuple coreElems st2 <- inferArrayElems ctx span elemTy elems st1
    let arrTy = TArray elemTy
    Right (Tuple3 (TLiteral { span, ty: arrTy, meta: Nothing } (ArrayLiteral coreElems)) arrTy st2)
  ExprRecord span fields -> do
    Tuple { coreFields, rowFields } st1 <- inferRecordFields ctx fields st0
    let recTy = TRecord (TRow rowFields Nothing)
    Right (Tuple3 (TLiteral { span, ty: recTy, meta: Nothing } (ObjectLiteral coreFields)) recTy st1)
  ExprRecordUpdate span baseExpr updates -> do
    Tuple3 baseCore baseTy st1 <- inferExpr ctx baseExpr st0
    Tuple { coreFields, rowFields } st2 <- inferRecordFields ctx updates st1
    let
      Tuple oldRowFields st3 =
        foldl
          (\(Tuple acc st) (Tuple lbl _) ->
            let Tuple m st' = freshMeta st
            in Tuple (Array.snoc acc (Tuple lbl m)) st'
          )
          (Tuple [] st2)
          rowFields
      Tuple tailTy st4 = freshMeta st3
      expectedBaseTy = TRecord (TRow oldRowFields (Just tailTy))
      resultRecTy = TRecord (TRow rowFields (Just tailTy))
    st5 <- unify span baseTy expectedBaseTy st4
    Right (Tuple3 (TObjectUpdate { span, ty: resultRecTy, meta: Nothing } baseCore coreFields) resultRecTy st5)
  ExprAccess span recExpr field -> do
    Tuple3 recCore recTy st1 <- inferExpr ctx recExpr st0
    let
      Tuple fieldTy st2 = freshMeta st1
      Tuple tailTy st3 = freshMeta st2
      expectedRecTy = TRecord (TRow [ Tuple field fieldTy ] (Just tailTy))
    st4 <- unify span recTy expectedRecTy st3
    Right (Tuple3 (TAccessor { span, ty: fieldTy, meta: Nothing } field recCore) fieldTy st4)
  ExprVar span mMod name ->
    case lookupVar ctx mMod name of
      Nothing ->
        let full = case mMod of
              Nothing -> name
              Just mn -> intercalate "." mn <> "." <> name
        in Left (typeErr span ("unknown identifier: " <> full))
      Just info ->
        let
          Tuple inst st1 = instantiate info.scheme st0
          baseTy = if Array.null inst.constraints then inst.ty else TConstrained inst.constraints inst.ty
          ann = { span, ty: baseTy, meta: info.meta }
          baseNode =
            if Array.null inst.typeArgs then TVar ann info.qualified
            else TInstVar ann info.qualified info.scheme inst.typeArgs
          withDicts =
            applyDictApps span inst.ty baseNode inst.constraints
        in
          Right (Tuple3 withDicts inst.ty st1)
  ExprCtor span mMod name ->
    case lookupCtor ctx mMod name of
      Nothing ->
        let full = case mMod of
              Nothing -> name
              Just mn -> intercalate "." mn <> "." <> name
        in Left (typeErr span ("unknown constructor: " <> full))
      Just info ->
        let
          Tuple inst st1 = instantiate info.scheme st0
          meta =
            if info.isNewtype then Just IsNewtype
            else Just (IsConstructor info.ctorType info.fieldNames)
          ann = { span, ty: inst.ty, meta }
          node =
            if Array.null inst.typeArgs || Array.null info.fieldNames then
              TVar ann info.ctorName
            else
              TInstVar ann info.ctorName info.scheme inst.typeArgs
        in
          Right (Tuple3 node inst.ty st1)
  ExprApp span fnExpr argExpr -> do
    let preFnMeta = st0.nextMeta
    Tuple3 fnCore0 fnTy0 st1 <- inferExpr ctx fnExpr st0
    -- Instantiate any Rank-N leading `forall` / `C =>` on the callee expression itself
    let Tuple3 fnCore fnTy st1b = instantiateRankNWith span fnCore0 fnTy0 st1
    case walk st1b.subst fnTy of
      TFunc expectedArgTy retTy ->
        let
          expHead = walk st1b.subst expectedArgTy
          expIsPoly = isPolyHead expHead
          expArg = if expIsPoly then applySubst st1b.subst expHead else expHead
          isLamArg = case argExpr of
            ExprLam _ _ _ -> true
            _ -> false
          isFuncExp = case expArg of
            TFunc _ _ -> true
            _ -> false
          -- Metas created solely while instantiating `fnExpr` that do not appear
          -- in `retTy`, `fnCore`'s constraints, or prior argument expressions
          -- (e.g. `b` in `mutate :: forall a b. (forall r. STObject r a -> ST r b) -> Object a -> Object a`)
          -- are existentially confined to this rank-N argument and cannot escape.
          phantomFnMetas =
            if not expIsPoly || st1b.nextMeta <= preFnMeta then Set.empty
            else
              let
                retMs = Set.fromFoldable (freeMetas st1b.subst retTy)
                csMs =
                  foldl
                    (\s c -> foldl (\s2 a -> Set.union s2 (Set.fromFoldable (freeMetas st1b.subst a))) s c.args)
                    retMs
                    (collectTExprConstraints st1b.subst fnCore)
                liveMs = collectFnAppArgMetas st1b.subst fnCore csMs
                go m acc =
                  if m >= st1b.nextMeta then acc
                  else
                    let acc' = if Set.member m liveMs then acc else Set.insert m acc
                    in go (m + 1) acc'
              in
                go preFnMeta Set.empty
        in
          if isLamArg && (expIsPoly || isFuncExp) then do
            Tuple argCore st2 <- checkExprWithSkip phantomFnMetas ctx span argExpr expArg st1b
            Right (Tuple3 (TAppExpr { span, ty: retTy, meta: Nothing } fnCore argCore) retTy st2)
          else if not expIsPoly then do
            Tuple3 argCore0 argTy0 st2 <- inferExpr ctx argExpr st1b
            let Tuple3 argCore argTy st2b = instantiateRankNWith span argCore0 argTy0 st2
            st3 <- unify span argTy expectedArgTy st2b
            Right (Tuple3 (TAppExpr { span, ty: retTy, meta: Nothing } fnCore argCore) retTy st3)
          else do
            Tuple argCore st2 <- checkExprWithSkip phantomFnMetas ctx span argExpr expArg st1b
            Right (Tuple3 (TAppExpr { span, ty: retTy, meta: Nothing } fnCore argCore) retTy st2)
      _ -> do
        Tuple3 argCore argTy st2 <- inferExpr ctx argExpr st1b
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
  ExprTyped span inner tyExpr -> do
    let tctx = ctxToTypeLower ctx
    expectedTy0 <- lowerTypeExpr tctx Set.empty Set.empty tyExpr
    let Tuple expectedTy st0b = instantiateWildcards expectedTy0 st0
    case expectedTy of
      TForall _ _ _ -> do
        let
          peelForalls acc = case _ of
            TForall vs _ innerTy -> peelForalls (acc <> vs) innerTy
            t -> Tuple acc t
          Tuple vs innerTy = peelForalls [] expectedTy
          metaCutoff = st0b.nextMeta
          Tuple3 sub skInner st1 = skolemizeWithMap vs innerTy st0b
          ctx' = ctx { scopedTyVars = Map.union sub ctx.scopedTyVars }
        Tuple innerCore st2 <- checkExpr ctx' span inner skInner st1
        _ <- checkSkolemEscapeWith span (skMapToOrig sub) metaCutoff Set.empty st0b.subst st2.subst
        Right (Tuple3 innerCore expectedTy st2)
      _ -> do
        Tuple innerCore st1 <- checkExpr ctx span inner expectedTy st0b
        Right (Tuple3 innerCore expectedTy st1)
  ExprOpChain span _ _ ->
    Left (typeErr span "internal error: unresolved operator chain reached typechecker")
  ExprDo span _ _ ->
    Left (typeErr span "internal error: undesugared do-block reached typechecker")
  ExprTypeApp span fnExpr tyExpr -> do
    let
      unwindVta e acc = case e of
        ExprTypeApp _ inner t -> unwindVta inner (Array.cons t acc)
        _ -> Tuple e acc
      Tuple baseFn tyExprs = unwindVta fnExpr [ tyExpr ]
      tctx = ctxToTypeLower ctx
    rawTys <- traverseEither (lowerTypeExpr tctx Set.empty Set.empty) tyExprs
    let Tuple loweredTys st0b = instantiateWildcardsList rawTys st0
    case baseFn of
      ExprVar vsp mMod name ->
        case lookupVar ctx mMod name of
          Nothing ->
            let full = case mMod of
                  Nothing -> name
                  Just mn -> intercalate "." mn <> "." <> name
            in Left (typeErr vsp ("unknown identifier: " <> full))
          Just info ->
            let
              Tuple inst st1 = instantiateWithArgs info.scheme loweredTys st0b
            in
              if inst.consumed < Array.length loweredTys then
                Left (typeErr span ("cannot apply visible type argument to " <> name <> ": no matching visible forall binder"))
              else
                let
                  baseTy = if Array.null inst.constraints then inst.ty else TConstrained inst.constraints inst.ty
                  ann = { span, ty: baseTy, meta: info.meta }
                  baseNode =
                    if Array.null inst.typeArgs then TVar ann info.qualified
                    else TInstVar ann info.qualified info.scheme inst.typeArgs
                  withDicts =
                    applyDictApps span inst.ty baseNode inst.constraints
                in
                  Right (Tuple3 withDicts inst.ty st1)
      ExprCtor csp mMod name ->
        case lookupCtor ctx mMod name of
          Nothing ->
            let full = case mMod of
                  Nothing -> name
                  Just mn -> intercalate "." mn <> "." <> name
            in Left (typeErr csp ("unknown constructor: " <> full))
          Just info ->
            let
              Tuple inst st1 = instantiateWithArgs info.scheme loweredTys st0b
            in
              if inst.consumed < Array.length loweredTys then
                Left (typeErr span ("cannot apply visible type argument to " <> name <> ": no matching visible forall binder"))
              else
                let
                  meta =
                    if info.isNewtype then Just IsNewtype
                    else Just (IsConstructor info.ctorType info.fieldNames)
                  ann = { span, ty: inst.ty, meta }
                  node =
                    if Array.null inst.typeArgs || Array.null info.fieldNames then
                      TVar ann info.ctorName
                    else
                      TInstVar ann info.ctorName info.scheme inst.typeArgs
                in
                  Right (Tuple3 node inst.ty st1)
      _ -> do
        Tuple3 baseCore baseTy st1 <- inferExpr ctx baseFn st0b
        let walked = walk st1.subst baseTy
        case walked of
          TAny -> Right (Tuple3 baseCore TAny st1)
          _ ->
            let sc = flattenTopScheme walked
            in
              if Array.null sc.vars then
                Left (typeErr span ("cannot apply visible type argument to non-polymorphic type " <> showTy st1.subst walked))
              else
                let Tuple inst st2 = instantiateWithArgs sc loweredTys st1
                in
                  if inst.consumed < Array.length loweredTys then
                    Left (typeErr span ("cannot apply visible type argument: no matching visible forall binder"))
                  else
                    let withDicts = applyDictApps span inst.ty baseCore inst.constraints
                    in Right (Tuple3 withDicts inst.ty st2)

instantiateWildcards :: Ty -> UnifyState -> Tuple Ty UnifyState
instantiateWildcards ty st0 = case ty of
  TAny -> freshMeta st0
  TArray t ->
    let Tuple t' st1 = instantiateWildcards t st0
    in Tuple (TArray t') st1
  TFunc a b ->
    let
      Tuple a' st1 = instantiateWildcards a st0
      Tuple b' st2 = instantiateWildcards b st1
    in Tuple (TFunc a' b') st2
  TAdt fqn args ->
    let Tuple args' st1 = instantiateWildcardsList args st0
    in Tuple (mkAdtApp fqn args') st1
  TApp c args ->
    let
      Tuple c' st1 = instantiateWildcards c st0
      Tuple args' st2 = instantiateWildcardsList args st1
    in Tuple (TApp c' args') st2
  TRecord r ->
    let Tuple r' st1 = instantiateWildcards r st0
    in Tuple (TRecord r') st1
  TRow fs mTail ->
    let
      Tuple fs' st1 =
        foldl
          (\(Tuple acc st) (Tuple k v) ->
            let Tuple v' st' = instantiateWildcards v st
            in Tuple (Array.snoc acc (Tuple k v')) st'
          )
          (Tuple [] st0)
          fs
      Tuple mTail' st2 = case mTail of
        Nothing -> Tuple Nothing st1
        Just tl ->
          let Tuple tl' st' = instantiateWildcards tl st1
          in Tuple (Just tl') st'
    in Tuple (TRow fs' mTail') st2
  TForall vs vis body ->
    let Tuple body' st1 = instantiateWildcards body st0
    in Tuple (TForall vs vis body') st1
  TConstrained cs body ->
    let
      Tuple cs' st1 =
        foldl
          (\(Tuple acc st) c ->
            let Tuple args' st' = instantiateWildcardsList c.args st
            in Tuple (Array.snoc acc (c { args = args' })) st'
          )
          (Tuple [] st0)
          cs
      Tuple body' st2 = instantiateWildcards body st1
    in Tuple (TConstrained cs' body') st2
  other -> Tuple other st0

instantiateWildcardsList :: Array Ty -> UnifyState -> Tuple (Array Ty) UnifyState
instantiateWildcardsList xs st0 =
  foldl
    (\(Tuple acc st) t ->
      let Tuple t' st' = instantiateWildcards t st
      in Tuple (Array.snoc acc t') st'
    )
    (Tuple [] st0)
    xs

-- | Apply resolved dictionary placeholders left-to-right, preserving the exact
-- | remaining `TConstrained` wrapper on every intermediate application node so
-- | CSE-hoisted partial dictionary applications retain accurate TAST signatures.
applyDictApps :: SourceSpan -> Ty -> TExpr -> Array TyConstraint -> TExpr
applyDictApps span finalTy baseNode constraints =
  go 0 baseNode
  where
  go i acc = case Array.index constraints i of
    Nothing -> acc
    Just c ->
      let
        rem = Array.drop (i + 1) constraints
        stepTy = if Array.null rem then finalTy else TConstrained rem finalTy
        stepAnn = { span, ty: stepTy, meta: Nothing }
      in
        go (i + 1) (TDictApp stepAnn acc c)

isPolyHead :: Ty -> Boolean
isPolyHead = case _ of
  TForall _ _ _ -> true
  TConstrained _ _ -> true
  _ -> false

walkPolyHead :: Subst -> Ty -> Ty
walkPolyHead subst ty0 =
  let h = walk subst ty0
  in if isPolyHead h then applySubst subst h else h

instantiateRankNWith :: SourceSpan -> TExpr -> Ty -> UnifyState -> Tuple3 TExpr Ty UnifyState
instantiateRankNWith span expr0 ty0 st0 =
  let headTy = walk st0.subst ty0
  in
    if not (isPolyHead headTy) then
      Tuple3 expr0 headTy st0
    else
      instantiateRankN span expr0 (applySubst st0.subst headTy) st0

instantiateRankN :: SourceSpan -> TExpr -> Ty -> UnifyState -> Tuple3 TExpr Ty UnifyState
instantiateRankN span expr0 ty0 st0 =
  let
    sc = flattenTopScheme ty0
  in
    if Array.null sc.vars && Array.null sc.constraints then
      Tuple3 expr0 ty0 st0
    else
      let
        Tuple inst st1 = instantiate sc st0
        withDicts = applyDictApps span inst.ty expr0 inst.constraints
      in
        Tuple3 withDicts inst.ty st1

-- | Collect meta variables appearing in prior argument sub-expressions of a
-- | callee spine `fnCore` (excluding the callee's own function type).
collectFnAppArgMetas :: Subst -> TExpr -> Set Int -> Set Int
collectFnAppArgMetas subst e acc = case e of
  TAppExpr _ f a ->
    collectFnAppArgMetas subst f (Set.union acc (Set.fromFoldable (freeMetas subst (texprTy a))))
  TAbsDicts _ _ inner -> collectFnAppArgMetas subst inner acc
  TDictApp _ inner _ -> collectFnAppArgMetas subst inner acc
  _ -> acc

-- | Bidirectional type checking: pushes expected Rank-N / function types into lambdas and `let` bodies.
checkExpr :: CheckCtx -> SourceSpan -> SurfaceExpr -> Ty -> UnifyState -> Either String (Tuple TExpr UnifyState)
checkExpr ctx span expr expectedTy0 st0 = checkExprWithSkip Set.empty ctx span expr expectedTy0 st0

checkExprWithSkip :: Set Int -> CheckCtx -> SourceSpan -> SurfaceExpr -> Ty -> UnifyState -> Either String (Tuple TExpr UnifyState)
checkExprWithSkip skipMetas ctx span expr expectedTy0 st0 =
  let
    expectedTy = walkPolyHead st0.subst expectedTy0
  in
    case expr of
      ExprLam lamSp params body ->
        checkLamWithSkip skipMetas ctx lamSp params body expectedTy st0
      ExprLet letSp binds body ->
        checkLetWithSkip skipMetas ctx letSp binds body expectedTy st0
      _ ->
        let
          expIsPoly = isPolyHead expectedTy
        in
          if not expIsPoly then
            case expr of
              ExprVar varSp mMod name ->
                -- Match PureScript's `Subsumption.subsumes'`: checking a bare Var
                -- against a monomorphic expected type instantiates its quantifiers
                -- and applies class dicts without wrapping in `TypeApp`.
                case lookupVar ctx mMod name of
                  Nothing -> do
                    Tuple3 e0 _ st1 <- inferExpr ctx expr st0
                    Right (Tuple e0 st1)
                  Just info -> do
                    let
                      Tuple inst st1 = instantiate info.scheme st0
                      baseTy = if Array.null inst.constraints then inst.ty else TConstrained inst.constraints inst.ty
                      ann = { span: varSp, ty: baseTy, meta: info.meta }
                      baseNode = TVar ann info.qualified
                      withDicts = applyDictApps varSp inst.ty baseNode inst.constraints
                      Tuple3 e1 t1 st1b = instantiateRankNWith span withDicts inst.ty st1
                    st2 <- unify span t1 expectedTy st1b
                    Right (Tuple e1 st2)
              _ -> do
                Tuple3 e0 t0 st1 <- inferExpr ctx expr st0
                let Tuple3 e1 t1 st1b = instantiateRankNWith span e0 t0 st1
                st2 <- unify span t1 expectedTy st1b
                Right (Tuple e1 st2)
          else do
            let
              metaCutoff = st0.nextMeta
              expSc = flattenTopScheme expectedTy
              Tuple { skToOrig, skBody, skCs } st0b =
                if Array.null expSc.vars then Tuple { skToOrig: Map.empty, skBody: expSc.ty, skCs: expSc.constraints } st0
                else
                  let
                    step (Tuple acc st) v =
                      case freshName (v <> "$sk") st of
                        Tuple sk st' ->
                          Tuple
                            { sub: Map.insert v (TRigid sk) acc.sub
                            , orig: Map.insert sk v acc.orig
                            }
                            st'
                    Tuple res st' = foldl step (Tuple { sub: Map.empty, orig: Map.empty } st0) expSc.vars
                  in
                    Tuple
                      { skToOrig: res.orig
                      , skBody: substRigid res.sub expSc.ty
                      , skCs: map (substRigidConstraint res.sub) expSc.constraints
                      }
                      st'
            Tuple3 e0 t0 st1 <- inferExpr ctx expr st0b
            let
              t1 = walkPolyHead st1.subst t0
              tIsPoly = isPolyHead t1
              isMeta = case t1 of
                TMeta _ -> true
                _ -> false
              hasC = not (Array.null expSc.constraints) && not (Array.null (collectTExprConstraints st1.subst e0))
            if tIsPoly || (isMeta && not hasC) then do
              st2 <- unifyWithSkip span skipMetas t1 expectedTy st1
              _ <- checkSkolemEscapeWith span skToOrig metaCutoff skipMetas st0.subst st2.subst
              Right (Tuple e0 st2)
            else do
              st2 <- unify span t1 skBody st1
              _ <- checkSkolemEscapeWith span skToOrig metaCutoff skipMetas st0.subst st2.subst
              let
                eOut =
                  if Array.null skCs then e0
                  else TAbsDicts { span, ty: expectedTy, meta: Nothing } skCs e0
              Right (Tuple eOut st2)

skolemizeWithMap :: Array String -> Ty -> UnifyState -> Tuple3 (Map String Ty) Ty UnifyState
skolemizeWithMap vs body st0 =
  let
    step (Tuple m st) v =
      case freshName (v <> "$sk") st of
        Tuple sk st' -> Tuple (Map.insert v (TRigid sk) m) st'
    Tuple sub st1 = foldl step (Tuple Map.empty st0) vs
  in
    Tuple3 sub (substRigid sub body) st1

skMapToOrig :: Map String Ty -> Map String String
skMapToOrig sub =
  foldl
    (\acc (Tuple orig ty) -> case ty of
      TRigid sk -> Map.insert sk orig acc
      _ -> acc
    )
    Map.empty
    (Map.toUnfoldable sub :: Array (Tuple String Ty))

checkLam
  :: CheckCtx
  -> SourceSpan
  -> Array SurfaceBinder
  -> SurfaceExpr
  -> Ty
  -> UnifyState
  -> Either String (Tuple TExpr UnifyState)
checkLam ctx span params body expectedTy0 st0 = checkLamWithSkip Set.empty ctx span params body expectedTy0 st0

checkLamWithSkip
  :: Set Int
  -> CheckCtx
  -> SourceSpan
  -> Array SurfaceBinder
  -> SurfaceExpr
  -> Ty
  -> UnifyState
  -> Either String (Tuple TExpr UnifyState)
checkLamWithSkip skipMetas ctx span params body expectedTy0 st0 =
  let
    expectedTy = walkPolyHead st0.subst expectedTy0
  in
    case expectedTy of
      TForall vs _ innerTy ->
        let
          metaCutoff = st0.nextMeta
          Tuple3 sub skInner st1 = skolemizeWithMap vs innerTy st0
        in do
          Tuple res st2 <- checkLamWithSkip Set.empty ctx span params body skInner st1
          _ <- checkSkolemEscapeWith span (skMapToOrig sub) metaCutoff skipMetas st0.subst st2.subst
          Right (Tuple res st2)
      TConstrained cs innerTy -> do
        Tuple innerCore st1 <- checkLamWithSkip skipMetas ctx span params body innerTy st0
        Right (Tuple (TAbsDicts { span, ty: expectedTy, meta: Nothing } cs innerCore) st1)
      _ ->
        if Array.null params then
          checkExpr ctx span body expectedTy st0
        else
          checkLamRun ctx span params body expectedTy [] [] [] Set.empty st0

checkLamRun
  :: CheckCtx
  -> SourceSpan
  -> Array SurfaceBinder
  -> SurfaceExpr
  -> Ty
  -> Array { argName :: String, fnTy :: Ty }
  -> Array TExpr
  -> Array TBinder
  -> Set String
  -> UnifyState
  -> Either String (Tuple TExpr UnifyState)
checkLamRun ctx span remParams body curTy0 absSteps scruts binders patBound st0 =
  let
    curTy = walkPolyHead st0.subst curTy0
    wrapBody innerCore innerTy =
      let
        withCase =
          if Array.null scruts then innerCore
          else TCase { span, ty: innerTy, meta: Nothing } scruts [ TCaseAlt binders innerCore ]
      in
        foldr
          (\step acc -> TAbs { span, ty: step.fnTy, meta: Nothing } step.argName acc)
          withCase
          absSteps
  in
    case Array.uncons remParams of
      Nothing -> do
        Tuple bodyCore st1 <- checkLam ctx span [] body curTy st0
        Right (Tuple (wrapBody bodyCore curTy) st1)
      Just { head: pat, tail: rest } ->
        case curTy of
          TFunc paramTy retTy ->
            case pat of
              PatVar _ name | not (Set.member name patBound) ->
                let ctx' = insertLocal name { scheme: monoScheme paramTy, qualified: Qualified Nothing name, meta: Nothing } ctx
                in checkLamRun ctx' span rest body retTy (Array.snoc absSteps { argName: name, fnTy: curTy }) scruts binders patBound st0
              PatWildcard _ ->
                let Tuple argName st1 = freshName "_unused" st0
                in checkLamRun ctx span rest body retTy (Array.snoc absSteps { argName, fnTy: curTy }) scruts binders patBound st1
              _ -> do
                let Tuple argName st1 = freshName "_arg" st0
                Tuple3 binderCore newBinds st2 <- checkBinder ctx pat paramTy Map.empty st1
                let
                  scrutVar = TVar { span, ty: paramTy, meta: Nothing } (Qualified Nothing argName)
                  patBound' = foldl (\s k -> Set.insert k s) patBound (Array.fromFoldable (Map.keys newBinds))
                checkLamRun
                  (extendLocal newBinds ctx)
                  span
                  rest
                  body
                  retTy
                  (Array.snoc absSteps { argName, fnTy: curTy })
                  (Array.snoc scruts scrutVar)
                  (Array.snoc binders binderCore)
                  patBound'
                  st2
          TForall _ _ _ -> do
            Tuple bodyCore st1 <- checkLam ctx span remParams body curTy st0
            Right (Tuple (wrapBody bodyCore curTy) st1)
          TConstrained _ _ -> do
            Tuple bodyCore st1 <- checkLam ctx span remParams body curTy st0
            Right (Tuple (wrapBody bodyCore curTy) st1)
          _ -> do
            Tuple3 lamCore lamTy st1 <- inferLam ctx span remParams body st0
            st2 <- unify span lamTy curTy st1
            Right (Tuple (wrapBody lamCore curTy) st2)

checkLetWithSkip
  :: Set Int
  -> CheckCtx
  -> SourceSpan
  -> Array LetBinding
  -> SurfaceExpr
  -> Ty
  -> UnifyState
  -> Either String (Tuple TExpr UnifyState)
checkLetWithSkip skipMetas ctx span binds body expectedTy0 st0 =
  let
    expectedTy = walkPolyHead st0.subst expectedTy0
  in
    case expectedTy of
      TForall vs _ innerTy ->
        let
          metaCutoff = st0.nextMeta
          Tuple3 sub skInner st1 = skolemizeWithMap vs innerTy st0
        in do
          Tuple res st2 <- checkLetWithSkip Set.empty ctx span binds body skInner st1
          _ <- checkSkolemEscapeWith span (skMapToOrig sub) metaCutoff skipMetas st0.subst st2.subst
          Right (Tuple res st2)
      TConstrained cs innerTy -> do
        Tuple innerCore st1 <- checkLetWithSkip skipMetas ctx span binds body innerTy st0
        Right (Tuple (TAbsDicts { span, ty: expectedTy, meta: Nothing } cs innerCore) st1)
      _ ->
        let chunks = groupLetChunks binds
        in checkLetChunks ctx span chunks body expectedTy st0

checkLetChunks
  :: CheckCtx
  -> SourceSpan
  -> Array LetChunk
  -> SurfaceExpr
  -> Ty
  -> UnifyState
  -> Either String (Tuple TExpr UnifyState)
checkLetChunks ctx span chunks body expectedTy st0 =
  case Array.uncons chunks of
    Nothing -> checkExpr ctx span body expectedTy st0
    Just { head: chunk, tail: rest } -> case chunk of
      ChunkVals vals -> do
        let
          bindMap = foldl (\m b -> Map.insert b.name b m) Map.empty vals
          depNodes = map (\b -> { name: b.name, deps: freeVarsExpr Set.empty (wrapLetVal b) }) vals
          sccs = computeSCCs depNodes
        Tuple3 coreBinds ctx' st1 <- checkLocalSCCs ctx bindMap sccs st0
        Tuple bodyCore st2 <- checkLetChunks ctx' span rest body expectedTy st1
        Right (Tuple (TLet { span, ty: expectedTy, meta: Nothing } coreBinds bodyCore) st2)
      ChunkPat sp pat rhs -> do
        Tuple3 rhsCore rhsTy st1 <- inferExpr ctx rhs st0
        Tuple3 patCore newBinds st2 <- checkBinder ctx pat rhsTy Map.empty st1
        Tuple bodyCore st3 <- checkLetChunks (extendLocal newBinds ctx) span rest body expectedTy st2
        Right (Tuple (TCase { span: sp, ty: expectedTy, meta: Nothing } [ rhsCore ] [ TCaseAlt [ patCore ] bodyCore ]) st3)

lookupVar :: CheckCtx -> Maybe ModuleName -> String -> Maybe VarBinding
lookupVar ctx mMod name = case mMod of
  Nothing -> Map.lookup name ctx.env
  Just mn ->
    case qLookup mn name ctx.qEnv of
      Just b -> Just b
      Nothing ->
        if mn == ctx.modName && not (Map.member name ctx.localEnv) then Map.lookup name ctx.env
        else Nothing

lookupCtor :: CheckCtx -> Maybe ModuleName -> String -> Maybe CtorInfo
lookupCtor ctx mMod name = case mMod of
  Nothing -> Map.lookup name ctx.ctors
  Just mn ->
    case qLookup mn name ctx.qCtors of
      Just c -> Just c
      Nothing ->
        if mn == ctx.modName then Map.lookup name ctx.ctors
        else Nothing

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
  if Array.null params then
    inferExpr ctx body st0
  else
    inferLamRun ctx span params body [] [] [] Set.empty st0

inferLamRun
  :: CheckCtx
  -> SourceSpan
  -> Array SurfaceBinder
  -> SurfaceExpr
  -> Array { argName :: String, paramTy :: Ty }
  -> Array TExpr
  -> Array TBinder
  -> Set String
  -> UnifyState
  -> Either String (Tuple3 TExpr Ty UnifyState)
inferLamRun ctx span remParams body absSteps scruts binders patBound st0 =
  case Array.uncons remParams of
    Nothing -> do
      Tuple3 bodyCore bodyTy st1 <- inferExpr ctx body st0
      let
        withCase =
          if Array.null scruts then bodyCore
          else TCase { span, ty: bodyTy, meta: Nothing } scruts [ TCaseAlt binders bodyCore ]
        Tuple finalCore finalTy =
          foldr
            (\step (Tuple accCore accTy) ->
              let fnTy = TFunc step.paramTy accTy
              in Tuple (TAbs { span, ty: fnTy, meta: Nothing } step.argName accCore) fnTy
            )
            (Tuple withCase bodyTy)
            absSteps
      Right (Tuple3 finalCore finalTy st1)
    Just { head: pat, tail: rest } ->
      case pat of
        PatVar _ name | not (Set.member name patBound) ->
          let
            Tuple paramTy st1 = freshMeta st0
            ctx' = insertLocal name { scheme: monoScheme paramTy, qualified: Qualified Nothing name, meta: Nothing } ctx
          in
            inferLamRun ctx' span rest body (Array.snoc absSteps { argName: name, paramTy }) scruts binders patBound st1
        PatTyped _ (PatVar _ name) tyExpr | not (Set.member name patBound) -> do
          let tctx = ctxToTypeLower ctx
          annTy0 <- lowerTypeExpr tctx Set.empty Set.empty tyExpr
          let
            Tuple paramTy st1 = instantiateWildcards annTy0 st0
            ctx' = insertLocal name { scheme: monoScheme paramTy, qualified: Qualified Nothing name, meta: Nothing } ctx
          inferLamRun ctx' span rest body (Array.snoc absSteps { argName: name, paramTy }) scruts binders patBound st1
        PatWildcard _ ->
          let
            Tuple paramTy st1 = freshMeta st0
            Tuple argName st2 = freshName "_unused" st1
          in
            inferLamRun ctx span rest body (Array.snoc absSteps { argName, paramTy }) scruts binders patBound st2
        _ -> do
          let
            Tuple paramTy st1 = freshMeta st0
            Tuple argName st2 = freshName "_arg" st1
          Tuple3 binderCore newBinds st3 <- checkBinder ctx pat paramTy Map.empty st2
          let
            scrutVar = TVar { span, ty: paramTy, meta: Nothing } (Qualified Nothing argName)
            patBound' = foldl (\s k -> Set.insert k s) patBound (Array.fromFoldable (Map.keys newBinds))
          inferLamRun
            (extendLocal newBinds ctx)
            span
            rest
            body
            (Array.snoc absSteps { argName, paramTy })
            (Array.snoc scruts scrutVar)
            (Array.snoc binders binderCore)
            patBound'
            st3

type LetValInfo =
  { span :: SourceSpan
  , name :: String
  , params :: Array SurfaceBinder
  , sig :: Maybe TypeExpr
  , value :: SurfaceExpr
  }

data LetChunk
  = ChunkVals (Array LetValInfo)
  | ChunkPat SourceSpan SurfaceBinder SurfaceExpr

groupLetChunks :: Array LetBinding -> Array LetChunk
groupLetChunks binds =
  let
    step acc = case _ of
      LetVal lv -> acc { pendingVals = Array.snoc acc.pendingVals lv }
      LetPat sp pat val ->
        let
          chunks1 =
            if Array.null acc.pendingVals then acc.chunks
            else Array.snoc acc.chunks (ChunkVals acc.pendingVals)
        in
          { chunks: Array.snoc chunks1 (ChunkPat sp pat val), pendingVals: [] }
    res = foldl step { chunks: [], pendingVals: [] } binds
  in
    if Array.null res.pendingVals then res.chunks
    else Array.snoc res.chunks (ChunkVals res.pendingVals)

inferLet
  :: CheckCtx
  -> SourceSpan
  -> Array LetBinding
  -> SurfaceExpr
  -> UnifyState
  -> Either String (Tuple3 TExpr Ty UnifyState)
inferLet ctx span binds body st0 =
  inferLetChunks ctx span (groupLetChunks binds) body st0

inferLetChunks
  :: CheckCtx
  -> SourceSpan
  -> Array LetChunk
  -> SurfaceExpr
  -> UnifyState
  -> Either String (Tuple3 TExpr Ty UnifyState)
inferLetChunks ctx span chunks body st0 =
  case Array.uncons chunks of
    Nothing -> inferExpr ctx body st0
    Just { head: chunk, tail: rest } -> case chunk of
      ChunkVals vals -> do
        let
          bindMap = foldl (\m b -> Map.insert b.name b m) Map.empty vals
          depNodes = map (\b -> { name: b.name, deps: freeVarsExpr Set.empty (wrapLetVal b) }) vals
          sccs = computeSCCs depNodes
        Tuple3 coreBinds ctx' st1 <- checkLocalSCCs ctx bindMap sccs st0
        Tuple3 bodyCore bodyTy st2 <- inferLetChunks ctx' span rest body st1
        Right (Tuple3 (TLet { span, ty: bodyTy, meta: Nothing } coreBinds bodyCore) bodyTy st2)
      ChunkPat sp pat rhs -> do
        Tuple3 rhsCore rhsTy st1 <- inferExpr ctx rhs st0
        Tuple3 patCore newBinds st2 <- checkBinder ctx pat rhsTy Map.empty st1
        Tuple3 bodyCore bodyTy st3 <- inferLetChunks (extendLocal newBinds ctx) span rest body st2
        Right (Tuple3 (TCase { span: sp, ty: bodyTy, meta: Nothing } [ rhsCore ] [ TCaseAlt [ patCore ] bodyCore ]) bodyTy st3)

wrapLetVal :: LetValInfo -> SurfaceExpr
wrapLetVal b =
  if Array.null b.params then b.value
  else ExprLam b.span b.params b.value

checkLocalSCCs
  :: CheckCtx
  -> Map String LetValInfo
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
  -> Map String LetValInfo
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
    tctx = ctxToTypeLower ctx
  lbs <- traverseEither (\n -> case Map.lookup n bindMap of
    Nothing -> Left ("internal error: missing local binding " <> n)
    Just lb -> Right lb) names

  localSigsRaw <- foldl
    (\acc lb -> case acc of
      Left err -> Left err
      Right m -> case lb.sig of
        Nothing -> Right m
        Just tyExpr -> do
          sc <- lowerTypeToScheme tctx tyExpr
          Right (Map.insert lb.name sc m)
    )
    (Right Map.empty)
    lbs

  let
    instantiateSchemeWildcards sc st =
      let
        Tuple ty' st1 = instantiateWildcards sc.ty st
        Tuple cs' st2 =
          foldl
            (\(Tuple acc stA) c ->
              let Tuple args' stB = instantiateWildcardsList c.args stA
              in Tuple (Array.snoc acc (c { args = args' })) stB
            )
            (Tuple [] st1)
            sc.constraints
      in
        Tuple (sc { ty = ty', constraints = cs' }) st2
    freshenLocalScheme sc st =
      if Array.null sc.vars then
        Tuple { scheme: sc, sub: Map.empty } st
      else
        let
          step (Tuple acc stA) v =
            case freshName (v <> "$l") stA of
              Tuple v' stB ->
                Tuple
                  { vars: Array.snoc acc.vars v'
                  , sub: Map.insert v (TRigid v') acc.sub
                  }
                  stB
          Tuple { vars, sub } st1 = foldl step (Tuple { vars: [], sub: Map.empty } st) sc.vars
          sc' =
            { vars
            , visibleVars: sc.visibleVars
            , constraints: map (substRigidConstraint sub) sc.constraints
            , ty: substRigid sub sc.ty
            }
        in
          Tuple { scheme: sc', sub } st1
    Tuple { localSigs, localSigSubs } st0w =
      foldl
        (\(Tuple acc st) lb -> case Map.lookup lb.name localSigsRaw of
          Nothing -> Tuple acc st
          Just sc ->
            let
              Tuple sc1 st1 = instantiateSchemeWildcards sc st
              Tuple { scheme: sc2, sub } st2 = freshenLocalScheme sc1 st1
            in
              Tuple
                { localSigs: Map.insert lb.name sc2 acc.localSigs
                , localSigSubs: Map.insert lb.name sub acc.localSigSubs
                }
                st2
        )
        (Tuple { localSigs: Map.empty, localSigSubs: Map.empty } st0)
        lbs
    allocLocal (Tuple { env, localEnv, metas } st) lb =
      case Map.lookup lb.name localSigs of
        Just sc ->
          let binding = { scheme: sc, qualified: Qualified Nothing lb.name, meta: Nothing }
          in Tuple { env: Map.insert lb.name binding env, localEnv: Map.insert lb.name binding localEnv, metas } st
        Nothing ->
          case freshMeta st of
            Tuple m st' ->
              let binding = { scheme: monoScheme m, qualified: Qualified Nothing lb.name, meta: Nothing }
              in
                Tuple
                  { env: Map.insert lb.name binding env
                  , localEnv: Map.insert lb.name binding localEnv
                  , metas: Map.insert lb.name m metas
                  }
                  st'
    Tuple { env: sccEnv, localEnv: sccLocalEnv, metas: sccMetas } st1 =
      foldl allocLocal (Tuple { env: ctx.env, localEnv: ctx.localEnv, metas: Map.empty } st0w) lbs
    sccCtx = ctx { env = sccEnv, localEnv = sccLocalEnv }

  Tuple items st2 <- foldl
    (\acc lb -> case acc of
      Left err -> Left err
      Right (Tuple xs st) -> do
        Tuple3 ce finalTy stB <- case Map.lookup lb.name localSigs of
          Just sc -> do
            let
              expected =
                if Array.null sc.constraints then sc.ty
                else TConstrained sc.constraints sc.ty
              lbCtx = case Map.lookup lb.name localSigSubs of
                Just sub | Map.size sub > 0 -> sccCtx { scopedTyVars = Map.union sub sccCtx.scopedTyVars }
                _ -> sccCtx
            Tuple ce' stU <- checkExpr lbCtx lb.span (wrapLetVal lb) expected st
            stImp <-
              if Array.null sc.vars && Array.null sc.constraints then
                Right stU
              else
                let
                  bindCs = collectTExprConstraints stU.subst ce'
                in
                  if Array.null bindCs then
                    Right stU
                  else
                    let
                      localGivens =
                        map
                          (\c -> { constraint: c, expr: Var (emptyAnn lb.span) (Qualified Nothing "") })
                          sc.constraints
                    in
                      improveConstraints lb.span ctx.allClassesByFqn localGivens ctx.instances bindCs stU
            Right (Tuple3 ce' sc.ty stImp)
          Nothing ->
            case Tuple (not isRec && Array.null lb.params) lb.value of
              Tuple true (ExprVar varSp mMod vName)
                | Just info <- lookupVar sccCtx mMod vName
                , not (Array.null info.scheme.vars) || not (Array.null info.scheme.constraints) ->
                  let
                    sc = info.scheme
                    baseTy = if Array.null sc.constraints then sc.ty else TConstrained sc.constraints sc.ty
                    ann = { span: varSp, ty: baseTy, meta: info.meta }
                    baseNode =
                      if Array.null sc.vars then TVar ann info.qualified
                      else TInstVar ann info.qualified sc (map TRigid sc.vars)
                    applied = applyDictApps varSp sc.ty baseNode sc.constraints
                    ce' =
                      if Array.null sc.constraints then applied
                      else TAbsDicts { span: varSp, ty: baseTy, meta: Nothing } sc.constraints applied
                  in
                    Right (Tuple3 ce' sc.ty st)
              _ -> do
                Tuple3 ce' ty stA <- inferExpr sccCtx (wrapLetVal lb) st
                stU <- case Map.lookup lb.name sccMetas of
                  Just m -> unify lb.span m ty stA
                  Nothing -> Right stA
                Right (Tuple3 ce' ty stU)
        let
          aliasSc = case Map.lookup lb.name localSigs of
            Just _ -> Nothing
            Nothing ->
              case Tuple (not isRec && Array.null lb.params) lb.value of
                Tuple true (ExprVar _ mMod vName)
                  | Just info <- lookupVar sccCtx mMod vName
                  , not (Array.null info.scheme.vars) || not (Array.null info.scheme.constraints) ->
                    Just info.scheme
                _ -> Nothing
        Right (Tuple (Array.snoc xs { lb, expr: ce, ty: finalTy, aliasSc }) stB)
    )
    (Right (Tuple [] st1))
    lbs

  let
    itemsNeedGen =
      Array.any
        (\it -> case Map.lookup it.lb.name localSigs of
          Just explicitSc -> not (Array.null (freeMetas st2.subst explicitSc.ty))
          Nothing -> false
        )
        items
    applyExplicitSc envMetas sc =
      let
        solvedTy = applySubst st2.subst sc.ty
        solvedCs = map (\c -> c { args = map (applySubst st2.subst) c.args }) sc.constraints
        wildMetas = freeMetas st2.subst solvedTy
      in
        if Array.null wildMetas then
          { scheme: sc { ty = solvedTy, constraints = solvedCs }, metaNames: Map.empty }
        else
          let g = generalizeLocalWithConstraints envMetas st2.subst solvedTy solvedCs
          in
            { scheme: sc { vars = sc.vars <> g.scheme.vars, ty = g.scheme.ty, constraints = solvedCs }
            , metaNames: g.metaNames
            }
    -- Match PureScript (`purs` / MonoLocalBinds): unannotated local `let`/`where`
    -- bindings are NOT generalized (except bare polymorphic variable aliases), so
    -- their unification metas remain bound in the enclosing scope and any rank-N
    -- skolem (such as an `ST` region) unifying with them is caught as an escape.
    envMetasForWild = if itemsNeedGen then collectEnvMetas st2.subst ctx.localEnv else Set.empty
    genItems =
      map
        (\item ->
          case Map.lookup item.lb.name localSigs of
            Just explicitSc ->
              let r = applyExplicitSc envMetasForWild explicitSc
              in { item, scheme: r.scheme, metaNames: r.metaNames }
            Nothing ->
              case item.aliasSc of
                Just sc -> { item, scheme: sc, metaNames: Map.empty }
                Nothing -> { item, scheme: monoScheme (applySubst st2.subst item.ty), metaNames: Map.empty }
        )
        items
    outCtx =
      foldl
        (\c gi ->
          insertLocal gi.item.lb.name
            { scheme: gi.scheme
            , qualified: Qualified Nothing gi.item.lb.name
            , meta: Nothing
            }
            c
        )
        ctx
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

  Right (Tuple3 tBind outCtx st2)

insertLocal :: String -> VarBinding -> CheckCtx -> CheckCtx
insertLocal name binding ctx =
  ctx
    { env = Map.insert name binding ctx.env
    , localEnv = Map.insert name binding ctx.localEnv
    }

extendLocal :: Map String VarBinding -> CheckCtx -> CheckCtx
extendLocal newBinds ctx =
  ctx
    { env = Map.union newBinds ctx.env
    , localEnv = Map.union newBinds ctx.localEnv
    }

collectEnvMetas :: Subst -> Map String VarBinding -> Set Int
collectEnvMetas subst env =
  foldl
    (\acc (Tuple _ binding) ->
      foldl (\s m -> Set.insert m s) acc (freeMetas subst binding.scheme.ty)
    )
    Set.empty
    (Map.toUnfoldable env :: Array (Tuple String VarBinding))

metaNamesToRigid :: Map Int String -> Map Int Ty
metaNamesToRigid ns =
  foldl (\m (Tuple k v) -> Map.insert k (TRigid v) m) Map.empty (Map.toUnfoldable ns :: Array (Tuple Int String))

collectTExprConstraints :: Subst -> TExpr -> Array TyConstraint
collectTExprConstraints subst expr0 = finishBuf (go emptyBuf expr0)
  where
  go acc = case _ of
    TVar _ _ -> acc
    TInstVar _ _ _ _ -> acc
    TDictApp _ inner c -> go (pushBuf acc c) inner
    TAbsDicts _ absCs inner ->
      let
        innerCs = finishBuf (go emptyBuf inner)
      in
        if Array.null innerCs then acc
        else
          let boundSet = Set.fromFoldable (map (showConstraint subst) absCs)
          in foldl (\b c -> if Set.member (showConstraint subst c) boundSet then b else pushBuf b c) acc innerCs
    TLiteral _ lit -> case lit of
      ArrayLiteral xs -> foldl go acc xs
      ObjectLiteral fs -> foldl (\b (Tuple _ v) -> go b v) acc fs
      _ -> acc
    TAccessor _ _ e -> go acc e
    TObjectUpdate _ e fs -> foldl (\b (Tuple _ v) -> go b v) (go acc e) fs
    TAbs _ _ b -> go acc b
    TAppExpr _ f x -> go (go acc f) x
    TCase _ scs alts -> foldl goAlt (foldl go acc scs) alts
    TLet _ bs b -> go (foldl goBind acc bs) b
  goAlt acc = case _ of
    TCaseAlt _ b -> go acc b
    TCaseAltGuarded _ gs -> foldl (\b (Tuple g e) -> go (go b g) e) acc gs
  goBind acc = case _ of
    TNonRec _ mScheme localMetas _ e ->
      appendFiltered mScheme localMetas acc e
    TRec xs ->
      foldl (\b x -> appendFiltered x.scheme x.metaNames b x.expr) acc xs
  appendFiltered mScheme localMetas acc e =
    let
      hasLocal = Map.size localMetas > 0
      hasVars = case mScheme of
        Just sc -> not (Array.null sc.vars)
        Nothing -> false
      hasCs = case mScheme of
        Just sc -> not (Array.null sc.constraints)
        Nothing -> false
    in
      if not hasLocal && not hasVars && not hasCs then
        go acc e
      else
        let
          cs = finishBuf (go emptyBuf e)
        in
          if Array.null cs then acc
          else
            let
              localVars = case mScheme of
                Just sc -> Set.fromFoldable sc.vars
                Nothing -> Set.empty
              localCs = case mScheme of
                Just sc -> Set.fromFoldable (map (showConstraint emptySubst) sc.constraints)
                Nothing -> Set.empty
              metaToRigid = metaNamesToRigid localMetas
              isCaptured c =
                let
                  subArgs = map (applySubst subst) c.args
                  rigidC = c { args = map (applySubst metaToRigid) subArgs }
                in
                  Set.member (showConstraint emptySubst rigidC) localCs
                    || Array.any (\a ->
                         (hasLocal && Array.any (\m -> Map.member m localMetas) (freeMetas subst a))
                           || Array.any (\v -> Set.member v localVars) (Array.fromFoldable (freeRigidVars a))
                       ) subArgs
            in
              foldl (\b c -> if isCaptured c then b else pushBuf b c) acc cs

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
          Tuple3 bCores newBinds stA <- checkBinders ctx (Array.zip br.binders scTys) Map.empty st
          let branchCtx = extendLocal newBinds ctx
          case br.body of
            Just bodyExpr -> do
              Tuple3 bodyCore bodyTy stB <- inferExpr branchCtx bodyExpr stA
              stC <- unify br.span resTy bodyTy stB
              Right (Tuple (Array.snoc alts (TCaseAlt bCores bodyCore)) stC)
            Nothing -> do
              Tuple coreGuards stB <- foldl
                (\gAcc (Tuple gExpr eExpr) -> case gAcc of
                  Left err -> Left err
                  Right (Tuple gs stG) -> do
                    Tuple3 gCore gTy stG1 <- inferExpr branchCtx gExpr stG
                    stG2 <- unify br.span gTy TBoolean stG1
                    Tuple3 eCore eTy stG3 <- inferExpr branchCtx eExpr stG2
                    stG4 <- unify br.span resTy eTy stG3
                    Right (Tuple (Array.snoc gs (Tuple gCore eCore)) stG4)
                )
                (Right (Tuple [] stA))
                br.guards
              Right (Tuple (Array.snoc alts (TCaseAltGuarded bCores coreGuards)) stB)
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
  PatNumber sp n -> do
    st1 <- unify sp expectedTy TNumber st0
    Right (Tuple3 (TLiteralBinder { span: sp, ty: TNumber, meta: Nothing } (NumberLiteral n)) env st1)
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
  PatArray sp elemPats -> do
    let Tuple elemTy st1 = freshMeta st0
    st2 <- unify sp expectedTy (TArray elemTy) st1
    Tuple3 elemCores env' st3 <- checkBinders ctx (map (\p -> Tuple p elemTy) elemPats) env st2
    Right (Tuple3 (TLiteralBinder { span: sp, ty: expectedTy, meta: Nothing } (ArrayLiteral elemCores)) env' st3)
  PatRecord sp fieldPats -> do
    let
      allocField (Tuple acc st) (Tuple k p) =
        case freshMeta st of
          Tuple fTy st' ->
            Tuple
              { rowFields: Array.snoc acc.rowFields (Tuple k fTy)
              , patPairs: Array.snoc acc.patPairs { label: k, pat: p, ty: fTy }
              }
              st'
      Tuple alloc st1 = foldl allocField (Tuple { rowFields: [], patPairs: [] } st0) fieldPats
      Tuple tailTy st2 = freshMeta st1
    st3 <- unify sp expectedTy (TRecord (TRow alloc.rowFields (Just tailTy))) st2
    Tuple3 coreFields env' st4 <- foldl
      (\acc item -> case acc of
        Left err -> Left err
        Right (Tuple3 fs e st) -> do
          Tuple3 b e' st' <- checkBinder ctx item.pat item.ty e st
          Right (Tuple3 (Array.snoc fs (Tuple item.label b)) e' st')
      )
      (Right (Tuple3 [] env st3))
      alloc.patPairs
    Right (Tuple3 (TLiteralBinder { span: sp, ty: expectedTy, meta: Nothing } (ObjectLiteral coreFields)) env' st4)
  PatCtor sp mMod ctorName subBinders ->
    case lookupCtor ctx mMod ctorName of
      Nothing -> Left (typeErr sp ("unknown constructor in pattern: " <> ctorName))
      Just info ->
        if Array.length subBinders /= Array.length info.fieldTypes then
          Left (typeErr sp ("constructor " <> ctorName <> " expects " <> show (Array.length info.fieldTypes) <> " argument(s)"))
        else do
          let
            step (Tuple m st) v =
              case freshMeta st of
                Tuple meta st' -> Tuple (Map.insert v meta m) st'
            Tuple varMap st1 = foldl step (Tuple Map.empty st0) info.typeVars
            instResTy = substRigid varMap info.resultType
            instFieldTys = map (substRigid varMap) info.fieldTypes
          st2 <- unify sp expectedTy instResTy st1
          Tuple3 subCores env' st3 <- checkBinders ctx (Array.zip subBinders instFieldTys) env st2
          let
            meta =
              if info.isNewtype then Just IsNewtype
              else Just (IsConstructor info.ctorType info.fieldNames)
            ann = { span: sp, ty: expectedTy, meta }
          Right (Tuple3 (TConstructorBinder ann info.typeName info.ctorName subCores) env' st3)
  PatOpChain sp _ _ ->
    Left (typeErr sp "internal error: PatOpChain was not desugared")
  PatTyped sp inner tyExpr -> do
    let tctx = ctxToTypeLower ctx
    annTy0 <- lowerTypeExpr tctx Set.empty Set.empty tyExpr
    let Tuple annTy st0b = instantiateWildcards annTy0 st0
    st1 <- unify sp expectedTy annTy st0b
    checkBinder ctx inner annTy env st1

stripExprTypeApps :: Expr -> Expr
stripExprTypeApps = case _ of
  TypeApp _ e _ -> stripExprTypeApps e
  other -> other

-- | Zonking + Dictionary Resolution: converts `TExpr` into final `tcorefn` `Expr`,
-- | threading `DictCache` to hoist and memoize reusable ground dictionaries.
zonkExpr :: ZonkCtx -> TExpr -> DictCache -> Either String (Tuple Expr DictCache)
zonkExpr zctx = go
  where
  tyConv :: Ty -> CoreFnType
  tyConv = tyToCoreFnMemoWithSize (Just zctx.sizeMemo) (Just zctx.tyMemo) zctx.newtypesCF zctx.subst zctx.metaNames

  zAnn :: TAnn -> Ann
  zAnn a =
    if zctx.skipExprTypes then metaAnn a.span a.meta
    else typedAnn a.span (tyConv a.ty) a.meta

  isPgFailIdent :: String -> Boolean
  isPgFailIdent name =
    case SCU.charAt 0 name of
      Just '$' -> SCU.take 8 name == "$pgfail_" || SCU.take 8 name == "$pgnext_"
      _ -> false

  go expr cache = case expr of
    TVar ann q@(Qualified Nothing name) | isPgFailIdent name ->
      Right (Tuple (Var (emptyAnn ann.span) q) cache)
    TVar ann q ->
      Right (Tuple (Var (zAnn ann) q) cache)
    TInstVar ann q@(Qualified Nothing name) _ _ | isPgFailIdent name ->
      Right (Tuple (Var (emptyAnn ann.span) q) cache)
    TInstVar ann q scheme typeArgs ->
      if zctx.skipExprTypes then
        Right (Tuple (Var (zAnn ann) q) cache)
      else
        Right (Tuple (zonkInstVar tyConv zctx.subst ann q scheme typeArgs) cache)
    TDictApp ann inner constraint -> do
      Tuple innerCore cache1 <- go inner cache
      Tuple dictExpr cache2 <- solveConstraintCachedExpanded ann.span zctx.subst zctx.metaNames zctx.classMap zctx.expandedGivens zctx.instances zctx.forbidNames constraint cache1
      let appAnn = if zctx.skipExprTypes then metaAnn ann.span (Just IsSyntheticApp) else typedAnn ann.span (tyConv ann.ty) (Just IsSyntheticApp)
      Right (Tuple (App appAnn innerCore dictExpr) cache2)
    TAbsDicts ann cs inner -> do
      let
        dictPrefix = "$rdict_" <> show (Array.length zctx.givens) <> "_"
        resolvedCs = map (\c -> c { args = map (applySubst zctx.subst) c.args }) cs
        localGivens =
          Array.mapWithIndex
            (\i c ->
              let
                dName = dictPrefix <> show i
                dAnn =
                  if zctx.skipExprTypes then emptyAnn ann.span
                  else typedAnn ann.span (CFAdt c.classFqn (map tyConv c.args)) Nothing
              in
                { constraint: c
                , expr: Var dAnn (Qualified Nothing dName)
                }
            )
            resolvedCs
        nextGivens = localGivens <> zctx.givens
        innerCs = collectTExprConstraints zctx.subst inner
      stImp <-
        if Array.null innerCs then
          Right { subst: zctx.subst, nextMeta: zctx.nextMeta, groundMemo: zctx.groundMemo }
        else
          improveConstraints ann.span zctx.classMap nextGivens zctx.instances innerCs { subst: zctx.subst, nextMeta: zctx.nextMeta, groundMemo: zctx.groundMemo }
      let
        substChanged = Map.size stImp.subst /= Map.size zctx.subst
        nextMemo = if substChanged && not zctx.skipExprTypes then zctx.newPtrMemo 64 else zctx.tyMemo
        nextExpanded =
          if substChanged then
            prepareExpandedGivens zctx.skipExprTypes zctx.newtypesCF ann.span stImp.subst zctx.metaNames zctx.classMap nextGivens
          else
            prepareExpandedGivens zctx.skipExprTypes zctx.newtypesCF ann.span stImp.subst zctx.metaNames zctx.classMap localGivens <> zctx.expandedGivens
      Tuple innerCore cache1 <- zonkExpr (zctx { subst = stImp.subst, nextMeta = stImp.nextMeta, givens = nextGivens, expandedGivens = nextExpanded, tyMemo = nextMemo }) inner cache
      let
        mkInnerCfTy _ =
          if substChanged then
            tyToCoreFnMemoWithSize (Just zctx.sizeMemo) (Just nextMemo) zctx.newtypesCF stImp.subst zctx.metaNames (flattenTopScheme ann.ty).ty
          else
            tyConv (flattenTopScheme ann.ty).ty
      Right (Tuple (wrapConstraintLambdasWith zctx.skipExprTypes zctx.newtypesCF dictPrefix ann.span resolvedCs mkInnerCfTy innerCore) cache1)
    TLiteral ann lit -> do
      Tuple lit' cache1 <- traverseLitState go lit cache
      Right (Tuple (Literal (zAnn ann) lit') cache1)
    TAccessor ann field e -> do
      Tuple e' cache1 <- go e cache
      Right (Tuple (Accessor (zAnn ann) field e') cache1)
    TObjectUpdate ann base updates -> do
      Tuple base' cache1 <- go base cache
      Tuple updates' cache2 <- traverseStateEither (\(Tuple k v) c -> do
        Tuple v' c' <- go v c
        Right (Tuple (Tuple k v') c')) updates cache1
      let
        copyKeys =
          if zctx.skipExprTypes then Nothing
          else
            let updatedKeys = Set.fromFoldable (map (\(Tuple k _) -> k) updates)
            in case applySubst zctx.subst ann.ty of
              TRecord (TRow allFields Nothing) ->
                Just (Array.mapMaybe (\(Tuple k _) -> if Set.member k updatedKeys then Nothing else Just k) allFields)
              _ -> Nothing
      Right (Tuple (ObjectUpdate (zAnn ann) base' copyKeys updates') cache2)
    TAbs ann param body -> do
      Tuple body' cache1 <- go body cache
      Right (Tuple (Abs (zAnn ann) param body') cache1)
    TAppExpr ann fn arg -> do
      Tuple fn' cache1 <- go fn cache
      Tuple arg' cache2 <- go arg cache1
      case fn' of
        App _ innerFn x ->
          case stripExprTypeApps innerFn of
            Var _ (Qualified (Just [ "Data", "Function" ]) "apply") ->
              Right (Tuple (App (zAnn ann) x arg') cache2)
            Var _ (Qualified (Just [ "Data", "Function" ]) "applyFlipped") ->
              Right (Tuple (App (zAnn ann) arg' x) cache2)
            _ -> Right (Tuple (App (zAnn ann) fn' arg') cache2)
        _ -> Right (Tuple (App (zAnn ann) fn' arg') cache2)
    TCase ann scs alts -> do
      Tuple scs' cache1 <- traverseStateEither go scs cache
      Tuple alts' cache2 <- traverseStateEither zonkAlt alts cache1
      let
        scsFinal =
          if zctx.skipExprTypes then
            Array.zipWith (\orig scr -> setExprAnnTyp (scrutineeShallowCfTy zctx.subst orig) scr) scs scs'
          else
            scs'
      Right (Tuple (Case (zAnn ann) scsFinal alts') cache2)
    TLet ann binds body -> do
      Tuple binds' cache1 <- traverseStateEither zonkBind binds cache
      Tuple body' cache2 <- go body cache1
      Right (Tuple (Let (zAnn ann) binds' body') cache2)

  zonkBindItem ann mScheme localMetas isPgFail e cache = do
    let
      hasLocal = Map.size localMetas > 0
      hasLocalVars = case mScheme of
        Just sc -> not (Array.null sc.vars)
        Nothing -> false
      needsLocalImprove =
        (hasLocal || hasLocalVars) && case e of
          TAbsDicts _ _ _ -> false
          _ -> true
    stImp <-
      if needsLocalImprove then
        let bindCs = collectTExprConstraints zctx.subst e
        in
          if Array.null bindCs then
            Right { subst: zctx.subst, nextMeta: zctx.nextMeta, groundMemo: zctx.groundMemo }
          else
            improveConstraints ann.span zctx.classMap zctx.givens zctx.instances bindCs { subst: zctx.subst, nextMeta: zctx.nextMeta, groundMemo: zctx.groundMemo }
      else
        Right { subst: zctx.subst, nextMeta: zctx.nextMeta, groundMemo: zctx.groundMemo }
    let
      substChanged = Map.size stImp.subst /= Map.size zctx.subst
      needNewCtx = hasLocal || substChanged
      merged = if hasLocal then Map.union localMetas zctx.metaNames else zctx.metaNames
      nextMemo = if needNewCtx && not zctx.skipExprTypes then zctx.newPtrMemo 8 else zctx.tyMemo
      bindAnn =
        if isPgFail then
          emptyAnn ann.span
        else if zctx.skipExprTypes then
          let
            mPartial = case mScheme of
              Just sc -> partialOnlySchemeCfTy sc
              Nothing -> partialOnlyTyCfTy stImp.subst ann.ty
          in
            { sourceSpan: ann.span, meta: ann.meta, typ: mPartial, usage: Nothing }
        else if needNewCtx then
          case mScheme of
            Just sc -> typedAnn ann.span (schemeToCoreFnMemoWithSize (Just zctx.sizeMemo) (Just nextMemo) zctx.newtypesCF stImp.subst merged sc) ann.meta
            Nothing -> typedAnn ann.span (tyToCoreFnMemoWithSize (Just zctx.sizeMemo) (Just nextMemo) zctx.newtypesCF stImp.subst merged ann.ty) ann.meta
        else
          case mScheme of
            Just sc -> typedAnn ann.span (schemeToCoreFnWithConv tyConv sc) ann.meta
            Nothing -> typedAnn ann.span (tyConv ann.ty) ann.meta
    Tuple e' cache1 <-
      if needNewCtx then
        let
          nextExpanded =
            if Array.null zctx.givens then []
            else prepareExpandedGivens zctx.skipExprTypes zctx.newtypesCF ann.span stImp.subst merged zctx.classMap zctx.givens
        in
          zonkExpr (zctx { subst = stImp.subst, nextMeta = stImp.nextMeta, metaNames = merged, expandedGivens = nextExpanded, tyMemo = nextMemo }) e cache
      else
        go e cache
    Right (Tuple { bindAnn, expr: e' } cache1)

  zonkBind tb cache = case tb of
    TNonRec ann mScheme localMetas ident e -> do
      Tuple res cache1 <- zonkBindItem ann mScheme localMetas (isPgFailIdent ident) e cache
      Right (Tuple (NonRec res.bindAnn ident res.expr) cache1)
    TRec bs -> do
      Tuple bs' cache1 <- traverseStateEither
        (\b c -> do
          Tuple res c' <- zonkBindItem b.ann b.scheme b.metaNames false b.expr c
          Right (Tuple { ann: res.bindAnn, ident: b.ident, expr: res.expr } c')
        )
        bs
        cache
      Right (Tuple (Rec bs') cache1)

  zonkAlt alt cache = case alt of
    TCaseAlt binders body -> do
      Tuple body' cache1 <- go body cache
      Right (Tuple (CaseAlternative (map zonkBinder binders) (Right body')) cache1)
    TCaseAltGuarded binders guards -> do
      Tuple guards' cache1 <- traverseStateEither (\(Tuple g e) c -> do
        Tuple g' c1 <- go g c
        Tuple e' c2 <- go e c1
        Right (Tuple (Tuple g' e') c2)) guards cache
      Right (Tuple (CaseAlternative (map zonkBinder binders) (Left guards')) cache1)

  zonkBinder = case _ of
    TNullBinder ann -> NullBinder (zAnn ann)
    TVarBinder ann ident -> VarBinder (zAnn ann) ident
    TLiteralBinder ann lit -> LiteralBinder (zAnn ann) (mapLit zonkBinder lit)
    TConstructorBinder ann tn cn bs -> ConstructorBinder (zAnn ann) tn cn (map zonkBinder bs)
    TNamedBinder ann ident b -> NamedBinder (zAnn ann) ident (zonkBinder b)

schemeToCoreFnWithConv :: (Ty -> CoreFnType) -> Scheme -> CoreFnType
schemeToCoreFnWithConv tyConv scheme =
  let
    body0 = tyConv scheme.ty
    body1 =
      if Array.null scheme.constraints then body0
      else CFConstrainedType (map (\c -> Tuple c.classFqn (map tyConv c.args)) scheme.constraints) body0
  in
    if Array.null scheme.vars then body1
    else CFForAll scheme.vars body1

zonkInstVar :: (Ty -> CoreFnType) -> Subst -> TAnn -> Qualified String -> Scheme -> Array Ty -> Expr
zonkInstVar tyConv subst ann q scheme typeArgs =
  let
    baseType = schemeToCoreFnWithConv tyConv scheme
    baseVar = Var (typedAnn ann.span baseType ann.meta) q
    pairs = Array.zip scheme.vars typeArgs
    step state (Tuple varName argTy) =
      let
        resolvedArg = derefMeta subst argTy
        cfArg = tyConv resolvedArg
        subMap' = Map.insert varName resolvedArg state.subMap
        rhsRigids' = Set.union state.rhsRigids (freeRigidVars resolvedArg)
        remVars = Array.drop (state.idx + 1) scheme.vars
        stepScheme =
          if Array.null remVars || not (Array.any (\v -> Set.member v rhsRigids') remVars) then
            { vars: remVars
            , visibleVars: []
            , constraints: map (substRigidConstraint subMap') scheme.constraints
            , ty: substRigid subMap' scheme.ty
            }
          else
            let
              constraintRigids = foldl (\s c -> foldl (\s2 a -> Set.union s2 (freeRigidVars a)) s c.args) Set.empty scheme.constraints
              avoid0 = Set.union rhsRigids' (Set.union (Set.union (freeRigidVars scheme.ty) constraintRigids) (Set.fromFoldable scheme.vars))
              pickFresh base avoid = goN 1
                where
                goN n =
                  let cand = base <> "$" <> show n
                  in if Set.member cand avoid then goN (n + 1) else cand
              renamed =
                foldl
                  (\acc v ->
                    if Set.member v rhsRigids' then
                      let v' = pickFresh v acc.avoid
                      in
                        { avoid: Set.insert v' acc.avoid
                        , vs: Array.snoc acc.vs v'
                        , sub: Map.insert v (TRigid v') acc.sub
                        }
                    else
                      acc { vs = Array.snoc acc.vs v }
                  )
                  { avoid: avoid0, vs: [], sub: subMap' }
                  remVars
            in
              { vars: renamed.vs
              , visibleVars: []
              , constraints: map (substRigidConstraint renamed.sub) scheme.constraints
              , ty: substRigid renamed.sub scheme.ty
              }
        stepTy = schemeToCoreFnWithConv tyConv stepScheme
        wrapped = TypeApp (typedAnn ann.span stepTy Nothing) state.expr cfArg
      in
        { idx: state.idx + 1, subMap: subMap', rhsRigids: rhsRigids', expr: wrapped }
    final = foldl step { idx: 0, subMap: Map.empty, rhsRigids: Set.empty, expr: baseVar } pairs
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

traverseStateEither :: forall e s a b. (a -> s -> Either e (Tuple b s)) -> Array a -> s -> Either e (Tuple (Array b) s)
traverseStateEither f xs s0 =
  case
    foldl
      (\acc x -> case acc of
        Left err -> Left err
        Right (Tuple ys s) -> case f x s of
          Left err -> Left err
          Right (Tuple y s') -> Right (Tuple (pushBuf ys y) s')
      )
      (Right (Tuple emptyBuf s0))
      xs
  of
    Left err -> Left err
    Right (Tuple ys s) -> Right (Tuple (finishBuf ys) s)

traverseLitState :: forall e s a b. (a -> s -> Either e (Tuple b s)) -> Literal a -> s -> Either e (Tuple (Literal b) s)
traverseLitState f lit s = case lit of
  IntLiteral n -> Right (Tuple (IntLiteral n) s)
  NumberLiteral n -> Right (Tuple (NumberLiteral n) s)
  StringLiteral str -> Right (Tuple (StringLiteral str) s)
  CharLiteral c -> Right (Tuple (CharLiteral c) s)
  BooleanLiteral b -> Right (Tuple (BooleanLiteral b) s)
  ArrayLiteral xs -> do
    Tuple xs' s' <- traverseStateEither f xs s
    Right (Tuple (ArrayLiteral xs') s')
  ObjectLiteral fs -> do
    Tuple fs' s' <- traverseStateEither (\(Tuple k v) st -> do
      Tuple v' st' <- f v st
      Right (Tuple (Tuple k v') st')) fs s
    Right (Tuple (ObjectLiteral fs') s')

-- | Lower surface `TypeExpr` into `Scheme` / `Ty` (resolving imports & expanding synonyms).
lowerTypeToScheme :: TypeLowerCtx -> TypeExpr -> Either String Scheme
lowerTypeToScheme tctx tyExpr = do
  rawTy <- lowerTypeExpr tctx Set.empty Set.empty tyExpr
  Right (flattenTopScheme rawTy)

allVisibleIndices :: Array String -> Array Int
allVisibleIndices vars = Array.mapWithIndex (\i _ -> i) vars

collectVisibleIndices :: Array TypeVarBinder -> Array Int
collectVisibleIndices binders =
  Array.mapMaybe (\(Tuple i b) -> if b.visible then Just i else Nothing) (Array.mapWithIndex Tuple binders)

flattenTopScheme :: Ty -> Scheme
flattenTopScheme = go [] [] []
  where
  go vs vis cs = case _ of
    TForall vs' vis' body ->
      let
        off = Array.length vs
        visShifted =
          if Array.null vis' then vis
          else if off == 0 then vis'
          else vis <> map (\i -> i + off) vis'
      in go (vs <> vs') visShifted cs body
    TConstrained cs' body -> go vs vis (cs <> cs') body
    other -> { vars: vs, visibleVars: vis, constraints: cs, ty: other }

stripForalls :: TypeExpr -> Tuple (Array String) TypeExpr
stripForalls = case _ of
  TyForall _ vs body ->
    let Tuple more inner = stripForalls body
    in Tuple (map _.name vs <> more) inner
  other -> Tuple [] other

stripConstraints :: TypeExpr -> Tuple (Array ConstraintExpr) TypeExpr
stripConstraints = case _ of
  TyConstrained _ cs body ->
    let Tuple more inner = stripConstraints body
    in Tuple (cs <> more) inner
  other -> Tuple [] other

lowerConstraintExpr :: TypeLowerCtx -> Set String -> Set String -> ConstraintExpr -> Either String TyConstraint
lowerConstraintExpr tctx visited rigids c = do
  cls <- lookupClass tctx c.span c.classMod c.className
  if Array.length c.args /= Array.length cls.typeVars then
    Left (typeErr c.span ("class " <> c.className <> " expects " <> show (Array.length cls.typeVars) <> " type argument(s)"))
  else do
    argTys <- traverseEither (lowerTypeExpr tctx visited rigids) c.args
    Right { classFqn: cls.fqn, args: argTys }

lookupClass :: TypeLowerCtx -> SourceSpan -> Maybe ModuleName -> String -> Either String ClassInfo
lookupClass tctx span mMod name = case mMod of
  Nothing -> case Map.lookup name tctx.classes of
    Just cls -> Right cls
    Nothing -> Left (typeErr span ("unknown type class: " <> name))
  Just mn -> case qLookup mn name tctx.qClasses of
    Just cls -> Right cls
    Nothing ->
      if mn == tctx.modName then
        case Map.lookup name tctx.classes of
          Just cls -> Right cls
          Nothing -> Left (typeErr span ("unknown type class: " <> modNameKey mn <> "." <> name))
      else
        Left (typeErr span ("unknown type class: " <> modNameKey mn <> "." <> name))

lowerTypeExpr :: TypeLowerCtx -> Set String -> Set String -> TypeExpr -> Either String Ty
lowerTypeExpr tctx visited rigids = go
  where
  go = case _ of
    TyForall _ binders body -> do
      let
        vs = map _.name binders
        vis = collectVisibleIndices binders
        rigids' = Set.union rigids (Set.fromFoldable vs)
      bodyTy <- lowerTypeExpr tctx visited rigids' body
      Right (TForall vs vis bodyTy)
    TyConstrained _ rawCs body -> do
      cs <- traverseEither (lowerConstraintExpr tctx visited rigids) rawCs
      bodyTy <- go body
      Right (TConstrained cs bodyTy)
    TyVar _ v ->
      if Set.member v rigids then Right (TRigid v)
      else case Map.lookup v tctx.scopedTyVars of
        Just ty -> Right ty
        Nothing -> Right (TRigid v)
    TyString _ s ->
      Right (TAdt [ "Prim", "Symbol", s ] [])
    TyInt _ digits ->
      Right (TAdt [ "Prim", "Int", digits ] [])
    TyWildcard _ ->
      Right TAny
    TyKinded _ inner _ ->
      go inner
    TyOp sp lhs mMod op rhs ->
      go (resolveTypeOpChain tctx (TyOp sp lhs mMod op rhs))
    TyRow _ fields mTail -> do
      fs <- traverseEither (\(Tuple k t) -> map (Tuple k) (go t)) fields
      tl <- case mTail of
        Nothing -> Right Nothing
        Just t -> map Just (go t)
      Right (case tl of
        Just (TRow more deep) -> TRow (fs <> more) deep
        Just t | Array.null fs -> t
        _ -> TRow fs tl)
    TyCon sp mMod name ->
      case lookupSyn tctx mMod name of
        Just syn -> expandLoweredSyn sp name syn []
        Nothing -> case mMod of
          Nothing -> case Map.lookup name tctx.rawLocalSyns of
            Just raw -> expandRawSyn sp name raw []
            Nothing -> Right (resolveTypeCon tctx mMod name [])
          Just _ -> Right (resolveTypeCon tctx mMod name [])
    TyArrow _ a b -> do
      aTy <- go a
      bTy <- go b
      Right (TFunc aTy bTy)
    TyRecord _ fields mTail -> do
      fs <- traverseEither (\(Tuple k t) -> map (Tuple k) (go t)) fields
      tl <- case mTail of
        Nothing -> Right Nothing
        Just t -> map Just (go t)
      Right (TRecord (case tl of
        Just (TRow more deep) -> TRow (fs <> more) deep
        Just t | Array.null fs -> t
        _ -> TRow fs tl))
    TyApp sp f x -> do
      let Tuple headTy args = unwindTypeApp f [ x ]
      case headTy of
        TyCon _ mMod name ->
          case lookupSyn tctx mMod name of
            Just syn -> expandLoweredSyn sp name syn args
            Nothing -> case mMod of
              Nothing -> case Map.lookup name tctx.rawLocalSyns of
                Just raw -> expandRawSyn sp name raw args
                Nothing -> do
                  argTys <- traverseEither go args
                  case name of
                    "Array" ->
                      case argTys of
                        [ e ] -> Right (TArray e)
                        _ -> Left (typeErr sp "Array expects 1 type argument")
                    _ -> Right (resolveTypeCon tctx Nothing name argTys)
              Just _ -> do
                argTys <- traverseEither go args
                Right (resolveTypeCon tctx mMod name argTys)
        _ -> do
          hTy <- go headTy
          argTys <- traverseEither go args
          Right (TApp hTy argTys)

  etaReduceSyn :: Array String -> Ty -> Int -> Maybe { vars :: Array String, bodyTy :: Ty }
  etaReduceSyn vars bodyTy targetLen =
    if Array.length vars <= targetLen then Just { vars, bodyTy }
    else case Array.unsnoc vars of
      Nothing -> Nothing
      Just { init: restVars, last: lastVar } -> case bodyTy of
        TAdt fqn args -> case Array.unsnoc args of
          Just { init: initArgs, last: TRigid v }
            | v == lastVar && not (Set.member lastVar (freeRigidVars (TAdt fqn initArgs))) ->
                etaReduceSyn restVars (TAdt fqn initArgs) targetLen
          _ -> Nothing
        TApp h args -> case Array.unsnoc args of
          Just { init: initArgs, last: TRigid v } ->
            let reduced = if Array.null initArgs then h else TApp h initArgs
            in
              if v == lastVar && not (Set.member lastVar (freeRigidVars reduced)) then
                etaReduceSyn restVars reduced targetLen
              else Nothing
          _ -> Nothing
        TRecord (TRigid v) | v == lastVar ->
          etaReduceSyn restVars (TAdt [ "Prim", "Record" ] []) targetLen
        TArray (TRigid v) | v == lastVar ->
          etaReduceSyn restVars (TAdt [ "Prim", "Array" ] []) targetLen
        TFunc a (TRigid v) | v == lastVar && not (Set.member lastVar (freeRigidVars a)) ->
          etaReduceSyn restVars (TAdt [ "Prim", "Function" ] [ a ]) targetLen
        _ -> Nothing

  expandLoweredSyn sp name syn argExprs =
    let
      nVars0 = Array.length syn.vars
      mEff =
        if Array.length argExprs < nVars0 then
          etaReduceSyn syn.vars syn.bodyTy (Array.length argExprs)
        else
          Just { vars: syn.vars, bodyTy: syn.bodyTy }
    in
      case mEff of
        Nothing ->
          Left (typeErr sp ("type synonym " <> name <> " expects " <> show nVars0 <> " argument(s)"))
        Just eff ->
          let
            nVars = Array.length eff.vars
            argExprMap = foldl (\m (Tuple v e) -> Map.insert v e m) Map.empty (Array.zip eff.vars (Array.take nVars argExprs))
            extraExprs = Array.drop nVars argExprs
          in
            case tryHigherOrderSynExpr sp argExprMap eff.bodyTy of
              Just reducedExpr ->
                go (foldl (TyApp sp) reducedExpr extraExprs)
              Nothing ->
                case traverseEither go argExprs of
                  Right argTys ->
                    let
                      sub = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip eff.vars (Array.take nVars argTys))
                      expanded = substRigid sub eff.bodyTy
                      extra = Array.drop nVars argTys
                    in
                      Right (applyExtraTyArgs expanded extra)
                  Left _ -> do
                    expanded <- substHigherOrderTy sp argExprMap eff.bodyTy
                    extra <- traverseEither go extraExprs
                    Right (applyExtraTyArgs expanded extra)

  -- | Hygienically substitute `TypeExpr` synonym arguments (which may themselves be
  -- | partially-applied type synonyms like `PureRewrite e` inside `OnPureScript (PureRewrite e)`)
  -- | into an already-lowered synonym body `Ty`, preserving all resolved `fqn`s.
  substHigherOrderTy :: SourceSpan -> Map String TypeExpr -> Ty -> Either String Ty
  substHigherOrderTy sp argMap = goSub argMap
    where
    goSub am = case _ of
      TRigid v -> case Map.lookup v am of
        Just expr -> go expr
        Nothing -> Right (TRigid v)
      TArray t -> map TArray (goSub am t)
      TAdt fqn args -> map (mkAdtApp fqn) (traverseEither (goSub am) args)
      TApp (TRigid v) args -> do
        args' <- traverseEither (goSub am) args
        case Map.lookup v am of
          Just expr -> lowerExprWithExtraTys sp expr args'
          Nothing -> Right (TApp (TRigid v) args')
      TApp h args -> do
        h' <- goSub am h
        args' <- traverseEither (goSub am) args
        Right (applyExtraTyArgs h' args')
      TFunc a b -> do
        a' <- goSub am a
        b' <- goSub am b
        Right (TFunc a' b')
      TRecord r -> map TRecord (goSub am r)
      TRow fs mTail -> do
        fs' <- traverseEither (\(Tuple k v) -> map (Tuple k) (goSub am v)) fs
        mTail' <- case mTail of
          Nothing -> Right Nothing
          Just tl -> map Just (goSub am tl)
        Right (TRow fs' mTail')
      TForall vs vis b ->
        let am' = foldl (\m v -> Map.delete v m) am vs
        in map (TForall vs vis) (goSub am' b)
      TConstrained cs b -> do
        cs' <- traverseEither (\c -> map (\as -> c { args = as }) (traverseEither (goSub am) c.args)) cs
        b' <- goSub am b
        Right (TConstrained cs' b')
      other -> Right other

  lowerExprWithExtraTys :: SourceSpan -> TypeExpr -> Array Ty -> Either String Ty
  lowerExprWithExtraTys sp expr extraTys =
    let
      Tuple headTy exprArgs = unwindTypeApp expr []
    in
      case headTy of
        TyCon _ mMod name ->
          case lookupSyn tctx mMod name of
            Just syn -> expandLoweredSynWithTys sp name syn exprArgs extraTys
            Nothing -> case mMod of
              Nothing -> case Map.lookup name tctx.rawLocalSyns of
                Just raw -> expandRawSynWithTys sp name raw exprArgs extraTys
                Nothing -> do
                  argTys <- traverseEither go exprArgs
                  let allArgs = argTys <> extraTys
                  case name of
                    "Array" -> case allArgs of
                      [ e ] -> Right (TArray e)
                      _ -> Left (typeErr sp "Array expects 1 type argument")
                    _ -> Right (resolveTypeCon tctx Nothing name allArgs)
              Just _ -> do
                argTys <- traverseEither go exprArgs
                Right (resolveTypeCon tctx mMod name (argTys <> extraTys))
        _ -> do
          hTy <- go expr
          Right (applyExtraTyArgs hTy extraTys)

  expandLoweredSynWithTys :: SourceSpan -> String -> TypeSynInfo -> Array TypeExpr -> Array Ty -> Either String Ty
  expandLoweredSynWithTys sp name syn exprArgs extraTys = do
    argTys <- traverseEither go exprArgs
    let
      allArgs = argTys <> extraTys
      nVars0 = Array.length syn.vars
      mEff =
        if Array.length allArgs < nVars0 then
          etaReduceSyn syn.vars syn.bodyTy (Array.length allArgs)
        else
          Just { vars: syn.vars, bodyTy: syn.bodyTy }
    case mEff of
      Nothing ->
        Left (typeErr sp ("type synonym " <> name <> " expects " <> show nVars0 <> " argument(s)"))
      Just eff ->
        let
          nVars = Array.length eff.vars
          sub = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip eff.vars (Array.take nVars allArgs))
          expanded = substRigid sub eff.bodyTy
          remArgs = Array.drop nVars allArgs
        in
          Right (applyExtraTyArgs expanded remArgs)

  expandRawSynWithTys :: SourceSpan -> String -> { vars :: Array String, body :: TypeExpr } -> Array TypeExpr -> Array Ty -> Either String Ty
  expandRawSynWithTys sp name raw exprArgs extraTys =
    if Set.member name visited then
      Left (typeErr sp ("cyclic type synonym: " <> name))
    else do
      argTys <- traverseEither go exprArgs
      let
        allArgs = argTys <> extraTys
        nVars = Array.length raw.vars
      if Array.length allArgs < nVars then
        Left (typeErr sp ("type synonym " <> name <> " expects " <> show nVars <> " argument(s)"))
      else do
        bodyTy <- lowerTypeExpr tctx (Set.insert name visited) (Set.union rigids (Set.fromFoldable raw.vars)) raw.body
        let
          sub = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip raw.vars (Array.take nVars allArgs))
          expanded = substRigid sub bodyTy
          remArgs = Array.drop nVars allArgs
        Right (applyExtraTyArgs expanded remArgs)

  tryHigherOrderSynExpr :: SourceSpan -> Map String TypeExpr -> Ty -> Maybe TypeExpr
  tryHigherOrderSynExpr sp argMap = case _ of
    TRigid v -> Map.lookup v argMap
    TApp h args -> do
      hExpr <- tryHigherOrderSynExpr sp argMap h
      argExprs' <- traverseMaybe (tryHigherOrderSynExpr sp argMap) args
      Just (foldl (TyApp sp) hExpr argExprs')
    _ -> Nothing

  traverseMaybe :: forall a b. (a -> Maybe b) -> Array a -> Maybe (Array b)
  traverseMaybe f xs =
    map finishBuf
      (foldl
        (\acc x -> case acc of
          Nothing -> Nothing
          Just ys -> case f x of
            Nothing -> Nothing
            Just y -> Just (pushBuf ys y)
        )
        (Just emptyBuf)
        xs
      )

  expandRawSyn sp name raw argExprs =
    let nVars = Array.length raw.vars
    in
      if Set.member name visited then
        Left (typeErr sp ("cyclic type synonym: " <> name))
      else if Array.length argExprs < nVars then
        Left (typeErr sp ("type synonym " <> name <> " expects " <> show nVars <> " argument(s)"))
      else do
        bodyTy <- lowerTypeExpr tctx (Set.insert name visited) (Set.union rigids (Set.fromFoldable raw.vars)) raw.body
        case traverseEither go argExprs of
          Right argTys ->
            let
              sub = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip raw.vars (Array.take nVars argTys))
              expanded = substRigid sub bodyTy
              extra = Array.drop nVars argTys
            in
              Right (applyExtraTyArgs expanded extra)
          Left _ -> do
            let
              argExprMap = foldl (\m (Tuple v e) -> Map.insert v e m) Map.empty (Array.zip raw.vars (Array.take nVars argExprs))
              extraExprs = Array.drop nVars argExprs
            expanded <- substHigherOrderTy sp argExprMap bodyTy
            extra <- traverseEither go extraExprs
            Right (applyExtraTyArgs expanded extra)

  applyExtraTyArgs :: Ty -> Array Ty -> Ty
  applyExtraTyArgs ty extra =
    if Array.null extra then ty
    else case ty of
      TAdt fqn prefix -> mkAdtApp fqn (prefix <> extra)
      TApp c prefix -> TApp c (prefix <> extra)
      other -> TApp other extra

lookupSyn :: TypeLowerCtx -> Maybe ModuleName -> String -> Maybe TypeSynInfo
lookupSyn tctx mMod name = case mMod of
  Nothing -> Map.lookup name tctx.syns
  Just mn ->
    case qLookup mn name tctx.qSyns of
      Just s -> Just s
      Nothing -> if mn == tctx.modName then Map.lookup name tctx.syns else Nothing

resolveTypeCon :: TypeLowerCtx -> Maybe ModuleName -> String -> Array Ty -> Ty
resolveTypeCon tctx mMod name args = case mMod of
  Nothing ->
    if Array.null args then
      case name of
        "Int" -> TInt
        "Number" -> TNumber
        "String" -> TString
        "Boolean" -> TBoolean
        "Char" -> TChar
        "Unit" -> TUnit
        "Effect" -> TAdt [ "Effect", "Effect" ] []
        "Array" -> TAdt [ "Prim", "Array" ] []
        "Record" -> TAdt [ "Prim", "Record" ] []
        "Function" -> TAdt [ "Prim", "Function" ] []
        other -> case Map.lookup other tctx.types of
          Just fqn -> mkAdtApp fqn []
          Nothing -> TAdt (Array.snoc tctx.modName other) []
    else
      case name of
        "Effect" -> TAdt [ "Effect", "Effect" ] args
        "Array" -> mkAdtApp [ "Prim", "Array" ] args
        "Record" -> mkAdtApp [ "Prim", "Record" ] args
        "Function" -> mkAdtApp [ "Prim", "Function" ] args
        other -> case Map.lookup other tctx.types of
          Just fqn -> mkAdtApp fqn args
          Nothing -> TAdt (Array.snoc tctx.modName other) args
  Just mn ->
    case qLookup mn name tctx.qTypes of
      Just fqn -> mkAdtApp fqn args
      Nothing -> mkAdtApp (Array.snoc mn name) args

unwindTypeApp :: TypeExpr -> Array TypeExpr -> Tuple TypeExpr (Array TypeExpr)
unwindTypeApp ty acc = case ty of
  TyApp _ f x -> unwindTypeApp f (Array.cons x acc)
  _ -> Tuple ty acc

nubStrings :: Array String -> Array String
nubStrings xs =
  finishBuf
    (foldl
      (\acc s ->
        if Set.member s acc.seen then acc
        else { seen: Set.insert s acc.seen, out: pushBuf acc.out s }
      )
      { seen: Set.empty, out: emptyBuf }
      xs
    ).out

qualifiedIdent :: Qualified String -> String
qualifiedIdent (Qualified _ s) = s

typeErr :: SourceSpan -> String -> String
typeErr sp msg =
  sp.name <> ":" <> show sp.start.line <> ":" <> show sp.start.column <> ": type error: " <> msg

traverseEither :: forall e a b. (a -> Either e b) -> Array a -> Either e (Array b)
traverseEither f xs =
  map finishBuf
    (foldl
      (\acc x -> case acc of
        Left err -> Left err
        Right ys -> case f x of
          Left err -> Left err
          Right y -> Right (pushBuf ys y)
      )
      (Right emptyBuf)
      xs
    )
