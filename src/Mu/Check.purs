module Mu.Check
  ( CheckOutput
  , checkModule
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
import Data.Tuple (Tuple(..))
import Mu.Check.SCC (SCC(..), computeSCCs, freeVarsExpr)
import Mu.CoreFn.Types (Ann, Bind(..), Binder(..), CaseAlternative(..), ClassDecl, ConstructorType(..), CoreFnType(..), DataConstructor, DataDecl, Expr(..), Literal(..), Meta(..), Module, ModuleName, Qualified(..), SourceSpan, emptyAnn, typedAnn)
import Mu.Module.Interface (ClassInfo, CtorInfo, InstanceInfo, ModuleInterface, OpInfo, TypeSynInfo, VarBinding)
import Mu.Syntax.Ast (Associativity, CaseBranch, ClassMemberDecl, ConstraintExpr, DataCtorDecl, Decl(..), ExportItem(..), ImportDecl, ImportItem(..), InstanceMethodDecl, LetBinding(..), SurfaceBinder(..), SurfaceExpr(..), SurfaceModule, TypeExpr(..))
import Mu.Syntax.Desugar (desugarExpr, desugarLetBinding)
import Mu.Type.Entailment (GivenDict, solveConstraint)
import Mu.Type.Types (TyConstraint, Scheme, Subst, Ty(..), applySubst, emptySubst, freeMetas, freeRigidVars, monoScheme, schemeToCoreFn, substRigid, substRigidConstraint, tyToCoreFn)
import Mu.Type.Unify (UnifyState, emptyUnifyState, freshMeta, freshName, generalize, instantiate, unify)

type CheckOutput =
  { coreModule :: Module
  , interface :: ModuleInterface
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
  , name :: String
  , constraints :: Array ConstraintExpr
  , classMod :: Maybe ModuleName
  , className :: String
  , args :: Array TypeExpr
  , methods :: Array InstanceMethodDecl
  }

type CheckCtx =
  { modName :: ModuleName
  , types :: Map String (Array String)
  , qTypes :: Map (Tuple ModuleName String) (Array String)
  , syns :: Map String TypeSynInfo
  , qSyns :: Map (Tuple ModuleName String) TypeSynInfo
  , ctors :: Map String CtorInfo
  , qCtors :: Map (Tuple ModuleName String) CtorInfo
  , env :: Map String VarBinding
  , qEnv :: Map (Tuple ModuleName String) VarBinding
  , classes :: Map String ClassInfo
  , qClasses :: Map (Tuple ModuleName String) ClassInfo
  , allClassesByFqn :: Map (Array String) ClassInfo
  , instances :: Array InstanceInfo
  }

type ZonkCtx =
  { subst :: Subst
  , metaNames :: Map Int String
  , classMap :: Map (Array String) ClassInfo
  , givens :: Array GivenDict
  , instances :: Array InstanceInfo
  }

-- | Full Milestone-2 module checker:
-- | Multi-module imports/exports, operators, record updates, `newtype`, guarded `case`,
-- | `do` notation, type classes (`classDecls`, `ConstrainedType`, dictionary passing),
-- | Hindley-Milner + row polymorphism + TAST v3 `TypeApp`.
checkModule :: Map ModuleName ModuleInterface -> String -> SurfaceModule -> Either String CheckOutput
checkModule depIfaces modulePath surf = do
  -- Pass 0: resolve imports from compiled dependencies
  imported <- resolveImports depIfaces surf.imports

  -- Pass 1: collect local declarations
  let
    foreignDataNames = Array.mapMaybe extractForeignData surf.decls
    synDeclsRaw = Array.mapMaybe extractTypeSyn surf.decls
    dataDeclsRaw = Array.mapMaybe extractData surf.decls
    newtypeDeclsRaw = Array.mapMaybe extractNewtype surf.decls
    classDeclsRaw = Array.mapMaybe extractClass surf.decls
    explicitInstDeclsRaw = Array.mapMaybe extractInstance surf.decls
    deriveDeclsRaw = Array.mapMaybe extractDerive surf.decls
    fixityDeclsRaw = Array.mapMaybe extractFixity surf.decls
    foreignDeclsRaw = Array.mapMaybe extractForeign surf.decls
    sigRawMap = foldl collectSig Map.empty surf.decls
    valueDeclsRaw = Array.mapMaybe extractValue surf.decls

  derivedInstDeclsRaw <- traverseEither (expandDeriveDecl dataDeclsRaw newtypeDeclsRaw) deriveDeclsRaw
  let instanceDeclsRaw = explicitInstDeclsRaw <> derivedInstDeclsRaw

  -- Register local type names and synonyms so mutually referring types resolve cleanly
  let
    localTypes0 =
      foldl (\m n -> Map.insert n (Array.snoc surf.name n) m) Map.empty foreignDataNames
    localTypes1 =
      foldl (\m d -> Map.insert d.name (Array.snoc surf.name d.name) m) localTypes0 dataDeclsRaw
    localTypes2 =
      foldl (\m nt -> Map.insert nt.name (Array.snoc surf.name nt.name) m) localTypes1 newtypeDeclsRaw
    localSyns =
      foldl (\m s -> Map.insert s.name { modName: surf.name, vars: s.vars, body: s.body } m) Map.empty synDeclsRaw

    typesMap = Map.union localTypes2 imported.types
    synsMap = Map.union localSyns imported.syns
    typeCtx =
      { modName: surf.name
      , types: typesMap
      , qTypes: imported.qTypes
      , syns: synsMap
      , qSyns: imported.qSyns
      , classes: imported.classes
      , qClasses: imported.qClasses
      }

  -- Lower ADTs & newtypes -> DataDecls, Constructor Binds, CtorInfos
  adtResults <- traverseEither (lowerDataDecl typeCtx) dataDeclsRaw
  ntResults <- traverseEither (lowerNewtypeDecl typeCtx) newtypeDeclsRaw

  let
    coreDataDecls :: Array DataDecl
    coreDataDecls = map (\r -> r.dataDecl) adtResults <> map (\r -> r.dataDecl) ntResults

    ctorBinds :: Array Bind
    ctorBinds = Array.concatMap (\r -> r.ctorBinds) adtResults <> map (\r -> r.ctorBind) ntResults

    localCtorInfos :: Array CtorInfo
    localCtorInfos = Array.concatMap (\r -> r.ctorInfos) adtResults <> map (\r -> r.ctorInfo) ntResults

    localTypeCtors :: Map String (Array String)
    localTypeCtors =
      foldl (\m r -> Map.insert r.dataDecl.name (map (\c -> c.name) r.dataDecl.constructors) m)
        (foldl (\m r -> Map.insert r.dataDecl.name [ r.dataDecl.name ] m) Map.empty ntResults)
        adtResults
    -- Fix newtype ctor name mapping
    localTypeCtorsExact =
      foldl (\m r -> Map.insert r.dataDecl.name (map (\c -> c.name) r.dataDecl.constructors) m)
        localTypeCtors
        ntResults

    localCtorMap = foldl (\m c -> Map.insert (qualifiedIdent c.ctorName) c m) Map.empty localCtorInfos
    ctorsMap = Map.union localCtorMap imported.ctors

  -- Lower class declarations (two-step so local superclasses can reference local classes)
  let
    localClassStubs =
      foldl
        (\m c ->
          Map.insert c.name
            { fqn: Array.snoc surf.name c.name
            , modName: surf.name
            , name: c.name
            , dictCtorName: c.name <> "$Dict"
            , typeVars: c.vars
            , superclasses: []
            , methods: []
            }
            m
        )
        Map.empty
        classDeclsRaw
    typeCtxWithStubs = typeCtx { classes = Map.union localClassStubs imported.classes }

  classResults <- traverseEither (lowerClassDecl typeCtxWithStubs) classDeclsRaw
  let
    coreClassDecls :: Array ClassDecl
    coreClassDecls = map (\r -> r.classDecl) classResults

    classBinds :: Array Bind
    classBinds = Array.concatMap (\r -> r.binds) classResults

    localClassInfos :: Array ClassInfo
    localClassInfos = map (\r -> r.info) classResults

    localClassMap = foldl (\m c -> Map.insert c.name c m) Map.empty localClassInfos
    classesMap = Map.union localClassMap imported.classes
    allClassesByFqn = foldl (\m c -> Map.insert c.fqn c m) imported.allClassesByFqn localClassInfos

    classMethodBindings :: Map String VarBinding
    classMethodBindings = foldl (\m r -> Map.union r.methodBindings m) Map.empty classResults

    typeCtxFull = typeCtx { classes = classesMap }

  -- Lower foreign imports
  foreignEntries <- traverseEither (lowerForeign typeCtxFull) foreignDeclsRaw
  let
    foreignBindings = foldl (insertForeignBinding surf.name) Map.empty foreignEntries

  -- Lower explicit top-level type signatures
  sigSchemes <- lowerSigMap typeCtxFull sigRawMap

  -- Pre-register local instance headers so value decls and recursive instances can resolve them
  instPairs <- traverseEither (lowerInstanceHeader typeCtxFull) instanceDeclsRaw
  let
    localInstances :: Array InstanceInfo
    localInstances = map (\p -> p.info) instPairs
    allInstances = localInstances <> imported.instances

    instVarBindings :: Map String VarBinding
    instVarBindings =
      foldl
        (\m inst ->
          let
            scheme =
              { vars: inst.typeVars
              , constraints: inst.constraints
              , ty: TAdt inst.classFqn inst.args
              }
          in
            Map.insert inst.name
              { scheme
              , qualified: Qualified (Just surf.name) inst.name
              , meta: Nothing
              }
              m
        )
        Map.empty
        localInstances

  -- Assemble value environment (local overrides imported)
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
            (Map.union instVarBindings
              (Map.union ctorVarBindings imported.env))))

  -- Build operator fixity table (local fixities override imported)
  localOps <- buildLocalOps surf.name envBase imported.qEnv fixityDeclsRaw
  let
    opsMap = Map.union localOps imported.ops
    hasDiscard = Map.member "discard" envBase

  -- Pass 2: desugar operators and `do` notation in all value decls and instance methods
  desugaredVals <- traverseEither (desugarValueDecl opsMap hasDiscard) valueDeclsRaw
  desugaredInsts <- traverseEither
    (\p -> do
      ms' <- traverseEither (desugarInstMethod opsMap hasDiscard) p.raw.methods
      Right (p { raw = p.raw { methods = ms' } })
    )
    instPairs

  let
    baseCtx :: CheckCtx
    baseCtx =
      { modName: surf.name
      , types: typesMap
      , qTypes: imported.qTypes
      , syns: synsMap
      , qSyns: imported.qSyns
      , ctors: ctorsMap
      , qCtors: imported.qCtors
      , env: envBase
      , qEnv: imported.qEnv
      , classes: classesMap
      , qClasses: imported.qClasses
      , allClassesByFqn
      , instances: allInstances
      }

  -- Pass 3: compute topological SCCs and typecheck top-level value declarations
  let
    valMap = foldl (\m v -> Map.insert v.name v m) Map.empty desugaredVals
    depNodes = map (\v -> { name: v.name, deps: freeVarsValueDecl v }) desugaredVals
    sccs = computeSCCs depNodes

  Tuple valueBinds ctxAfterVals <- checkTopSCCs baseCtx sigSchemes valMap sccs

  -- Pass 4: typecheck instance declarations and build dictionary records + superclass thunks
  instBinds <- traverseEither (checkInstanceDecl ctxAfterVals) desugaredInsts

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
        (Map.union classMethodBindings (Map.union foreignBindings instVarBindings))
        desugaredVals

    exported =
      buildExports
        surf.name
        surf.exports
        depIfaces
        localValueBindings
        localCtorMap
        localTypes2
        localTypeCtorsExact
        localSyns
        localClassMap
        localInstances
        localOps

    allDecls = classBinds <> ctorBinds <> instBinds <> valueBinds
    imports =
      [ Tuple (emptyAnn surf.span) [ "Prim" ] ]
        <> map (\imp -> Tuple (emptyAnn imp.span) imp.moduleName) surf.imports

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
      , builtWith: "0.15.17"
      }

  Right { coreModule, interface: exported.interface }

-- | Import resolution.
type ImportedEnv =
  { types :: Map String (Array String)
  , qTypes :: Map (Tuple ModuleName String) (Array String)
  , syns :: Map String TypeSynInfo
  , qSyns :: Map (Tuple ModuleName String) TypeSynInfo
  , ctors :: Map String CtorInfo
  , qCtors :: Map (Tuple ModuleName String) CtorInfo
  , env :: Map String VarBinding
  , qEnv :: Map (Tuple ModuleName String) VarBinding
  , classes :: Map String ClassInfo
  , qClasses :: Map (Tuple ModuleName String) ClassInfo
  , allClassesByFqn :: Map (Array String) ClassInfo
  , instances :: Array InstanceInfo
  , ops :: Map String OpInfo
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
  }

resolveImports :: Map ModuleName ModuleInterface -> Array ImportDecl -> Either String ImportedEnv
resolveImports depIfaces imports =
  let
    -- Collect all known classes across all dependency interfaces for transitive superclass expansion
    allClasses0 =
      foldl
        (\acc iface ->
          foldl (\m c -> Map.insert c.fqn c m) acc (Array.fromFoldable (Map.values iface.classes))
        )
        Map.empty
        (Array.fromFoldable (Map.values depIfaces))
    init0 = emptyImportedEnv { allClassesByFqn = allClasses0 }
  in
    foldl step (Right init0) imports
  where
  step acc imp = case acc of
    Left err -> Left err
    Right ie ->
      if imp.moduleName == [ "Prim" ] then
        Right ie
      else
        case Map.lookup imp.moduleName depIfaces of
          Nothing ->
            -- Allow standalone single-file examples importing built-in Effect/Data.Unit
            if imp.moduleName == [ "Effect" ] || imp.moduleName == [ "Data", "Unit" ] then
              Right ie
            else
              Left (typeErr imp.span ("unknown imported module: " <> intercalate "." imp.moduleName))
          Just iface ->
            Right (applyImport imp iface ie)

applyImport :: ImportDecl -> ModuleInterface -> ImportedEnv -> ImportedEnv
applyImport imp iface ie =
  let
    -- Instances are always imported transitively when a module is imported
    ieWithInsts = ie { instances = ie.instances <> iface.instances }
    filtered = filterInterface imp.hiding imp.items iface
    -- Ensure every imported operator's underlying target binding is reachable by qualified lookup
    opTargetQEnv =
      foldl
        (\m o -> Map.insert (Tuple o.targetMod o.targetName) o.targetBinding m)
        ieWithInsts.qEnv
        (Array.fromFoldable (Map.values filtered.operators))
  in
    case imp.alias of
      Just aliasMod ->
        ieWithInsts
          { qEnv = foldl (\m (Tuple k v) -> Map.insert (Tuple aliasMod k) v m) opTargetQEnv (Map.toUnfoldable filtered.values :: Array (Tuple String VarBinding))
          , qCtors = foldl (\m (Tuple k v) -> Map.insert (Tuple aliasMod k) v m) ieWithInsts.qCtors (Map.toUnfoldable filtered.ctors :: Array (Tuple String CtorInfo))
          , qTypes = foldl (\m (Tuple k v) -> Map.insert (Tuple aliasMod k) v m) ieWithInsts.qTypes (Map.toUnfoldable filtered.types :: Array (Tuple String (Array String)))
          , qSyns = foldl (\m (Tuple k v) -> Map.insert (Tuple aliasMod k) v m) ieWithInsts.qSyns (Map.toUnfoldable filtered.syns :: Array (Tuple String TypeSynInfo))
          , qClasses = foldl (\m (Tuple k v) -> Map.insert (Tuple aliasMod k) v m) ieWithInsts.qClasses (Map.toUnfoldable filtered.classes :: Array (Tuple String ClassInfo))
          , ops = Map.union filtered.operators ieWithInsts.ops
          }
      Nothing ->
        let modKey = imp.moduleName
        in
          ieWithInsts
            { env = Map.union filtered.values ieWithInsts.env
            , qEnv = foldl (\m (Tuple k v) -> Map.insert (Tuple modKey k) v m) opTargetQEnv (Map.toUnfoldable filtered.values :: Array (Tuple String VarBinding))
            , ctors = Map.union filtered.ctors ieWithInsts.ctors
            , qCtors = foldl (\m (Tuple k v) -> Map.insert (Tuple modKey k) v m) ieWithInsts.qCtors (Map.toUnfoldable filtered.ctors :: Array (Tuple String CtorInfo))
            , types = Map.union filtered.types ieWithInsts.types
            , qTypes = foldl (\m (Tuple k v) -> Map.insert (Tuple modKey k) v m) ieWithInsts.qTypes (Map.toUnfoldable filtered.types :: Array (Tuple String (Array String)))
            , syns = Map.union filtered.syns ieWithInsts.syns
            , qSyns = foldl (\m (Tuple k v) -> Map.insert (Tuple modKey k) v m) ieWithInsts.qSyns (Map.toUnfoldable filtered.syns :: Array (Tuple String TypeSynInfo))
            , classes = Map.union filtered.classes ieWithInsts.classes
            , qClasses = foldl (\m (Tuple k v) -> Map.insert (Tuple modKey k) v m) ieWithInsts.qClasses (Map.toUnfoldable filtered.classes :: Array (Tuple String ClassInfo))
            , ops = Map.union filtered.operators ieWithInsts.ops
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
  -> Map ModuleName ModuleInterface
  -> Map String VarBinding
  -> Map String CtorInfo
  -> Map String (Array String)
  -> Map String (Array String)
  -> Map String TypeSynInfo
  -> Map String ClassInfo
  -> Array InstanceInfo
  -> Map String OpInfo
  -> { exportNames :: Array String, reExports :: Array (Tuple ModuleName (Array String)), interface :: ModuleInterface }
buildExports modName mExports depIfaces vals ctors types typeCtors syns classes instances ops =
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
          step acc = case _ of
            ExportValue name ->
              case Map.lookup name vals of
                Just b -> acc { values = Map.insert name b acc.values, names = Array.snoc acc.names name }
                Nothing -> acc
            ExportOp op ->
              case Map.lookup op ops of
                Just o -> acc { operators = Map.insert op o acc.operators }
                Nothing -> acc
            ExportClass name ->
              case Map.lookup name classes of
                Just cls -> acc { classes = Map.insert name cls acc.classes }
                Nothing -> acc
            ExportModule targetMod ->
              case Map.lookup targetMod depIfaces of
                Nothing -> acc
                Just iface ->
                  let
                    reExpNames =
                      nubStrings
                        (Array.fromFoldable (Map.keys iface.values)
                          <> Array.fromFoldable (Map.keys iface.ctors))
                  in
                    acc
                      { values = Map.union iface.values acc.values
                      , ctors = Map.union iface.ctors acc.ctors
                      , types = Map.union iface.types acc.types
                      , typeCtors = Map.union iface.typeCtors acc.typeCtors
                      , syns = Map.union iface.syns acc.syns
                      , classes = Map.union iface.classes acc.classes
                      , instances = acc.instances <> iface.instances
                      , operators = Map.union iface.operators acc.operators
                      , reExports = Array.snoc acc.reExports (Tuple targetMod reExpNames)
                      }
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
              { values: Map.empty, ctors: Map.empty, types: Map.empty, typeCtors, syns: Map.empty, classes: Map.empty, instances, operators: Map.empty, names: [], reExports: [] }
              items
          valsWithInsts =
            foldl
              (\m inst -> case Map.lookup inst.name vals of
                Just b -> Map.insert inst.name b m
                Nothing -> m
              )
              res.values
              instances
        in
          { exportNames: nubStrings (res.names <> instNames)
          , reExports: res.reExports
          , interface:
              { moduleName: modName
              , values: valsWithInsts
              , ctors: res.ctors
              , types: res.types
              , typeCtors: res.typeCtors
              , syns: res.syns
              , classes: res.classes
              , instances: res.instances
              , operators: res.operators
              }
          }

-- | Declaration extractors.

extractForeignData :: Decl -> Maybe String
extractForeignData = case _ of
  DeclForeignData _ name -> Just name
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

extractClass :: Decl -> Maybe { span :: SourceSpan, supers :: Array ConstraintExpr, name :: String, vars :: Array String, members :: Array ClassMemberDecl }
extractClass = case _ of
  DeclClass span supers name vars members -> Just { span, supers, name, vars, members }
  _ -> Nothing

extractInstance :: Decl -> Maybe RawInstanceDecl
extractInstance = case _ of
  DeclInstance span name constraints classMod className args methods ->
    Just { span, name, constraints, classMod, className, args, methods }
  _ -> Nothing

type RawDeriveDecl =
  { span :: SourceSpan
  , name :: String
  , constraints :: Array ConstraintExpr
  , classMod :: Maybe ModuleName
  , className :: String
  , args :: Array TypeExpr
  }

extractDerive :: Decl -> Maybe RawDeriveDecl
extractDerive = case _ of
  DeclDerive span name constraints classMod className args ->
    Just { span, name, constraints, classMod, className, args }
  _ -> Nothing

-- | Expand `derive instance Eq/Ord` into a regular `RawInstanceDecl` using the
-- | constructors of the local `data` or `newtype` declaration.
expandDeriveDecl
  :: Array { span :: SourceSpan, name :: String, vars :: Array String, ctors :: Array DataCtorDecl }
  -> Array { span :: SourceSpan, name :: String, vars :: Array String, ctorName :: String, field :: TypeExpr }
  -> RawDeriveDecl
  -> Either String RawInstanceDecl
expandDeriveDecl dataDecls ntDecls drv = do
  headTy <- case drv.args of
    [ single ] -> Right single
    _ -> Left (typeErr drv.span ("derive instance " <> drv.className <> " expects exactly 1 type argument"))
  let Tuple baseTy _ = unwindTypeApp headTy []
  typeName <- case baseTy of
    TyCon _ Nothing n -> Right n
    _ -> Left (typeErr drv.span ("derive instance " <> drv.className <> " requires a local data/newtype declaration"))
  ctors <- case Array.find (\d -> d.name == typeName) dataDecls of
    Just d -> Right (map (\c -> { name: c.name, arity: Array.length c.fields }) d.ctors)
    Nothing -> case Array.find (\nt -> nt.name == typeName) ntDecls of
      Just nt -> Right [ { name: nt.ctorName, arity: 1 } ]
      Nothing -> Left (typeErr drv.span ("cannot derive " <> drv.className <> " for unknown local type: " <> typeName))
  methods <- case drv.className of
    "Eq" -> Right [ deriveEqMethod drv.span ctors ]
    "Ord" -> Right [ deriveOrdMethod drv.span ctors ]
    other -> Left (typeErr drv.span ("unsupported derive instance class: " <> other))
  Right
    { span: drv.span
    , name: drv.name
    , constraints: drv.constraints
    , classMod: drv.classMod
    , className: drv.className
    , args: drv.args
    , methods
    }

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
            (\a b -> ExprApp sp (ExprApp sp (ExprVar sp Nothing "eq") (ExprVar sp Nothing a)) (ExprVar sp Nothing b))
            lhsVars
            rhsVars
        body = case Array.uncons comparisons of
          Nothing -> ExprBool sp true
          Just { head: first, tail: rest } ->
            foldl (\acc cmp -> ExprApp sp (ExprApp sp (ExprVar sp Nothing "conj") acc) cmp) first rest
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
              let cmp = ExprApp sp (ExprApp sp (ExprVar sp Nothing "compare") (ExprVar sp Nothing a)) (ExprVar sp Nothing b)
              in
                ExprCase sp [ cmp ]
                  [ { span: sp, binders: [ PatCtor sp Nothing "EQ" [] ], guards: [], body: Just rest }
                  , { span: sp, binders: [ PatVar sp "$ord" ], guards: [], body: Just (ExprVar sp Nothing "$ord") }
                  ]
            )
            (ExprCtor sp Nothing "EQ")
            (Array.zip lhsVars rhsVars)
        sameBr = { span: sp, binders: [ lhsPat, rhsPat ], guards: [], body: Just lexBody }
      in
        if idx + 1 < total then
          [ sameBr
          , { span: sp, binders: [ wildPat, PatWildcard sp ], guards: [], body: Just (ExprCtor sp Nothing "LT") }
          , { span: sp, binders: [ PatWildcard sp, wildPat ], guards: [], body: Just (ExprCtor sp Nothing "GT") }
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
  DeclFixity span assoc prec targetMod targetName op ->
    Just { span, assoc, prec, targetMod, targetName, op }
  _ -> Nothing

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
  -> Map (Tuple ModuleName String) VarBinding
  -> Array { span :: SourceSpan, assoc :: Associativity, prec :: Int, targetMod :: Maybe ModuleName, targetName :: String, op :: String }
  -> Either String (Map String OpInfo)
buildLocalOps modName env qEnv fixities =
  foldl step (Right Map.empty) fixities
  where
  step acc f = case acc of
    Left err -> Left err
    Right m -> do
      binding <- case f.targetMod of
        Just mn ->
          case Map.lookup (Tuple mn f.targetName) qEnv of
            Just b -> Right b
            Nothing -> Left (typeErr f.span ("unknown fixity target: " <> intercalate "." mn <> "." <> f.targetName))
        Nothing ->
          case Map.lookup f.targetName env of
            Just b -> Right b
            Nothing -> Left (typeErr f.span ("unknown fixity target: " <> f.targetName))
      let
        targetMod = case binding.qualified of
          Qualified (Just actualMod) _ -> actualMod
          Qualified Nothing _ -> modName
      Right (Map.insert f.op { assoc: f.assoc, prec: f.prec, targetMod, targetName: f.targetName, targetBinding: binding } m)

desugarValueDecl :: Map String OpInfo -> Boolean -> ValueDeclInfo -> Either String ValueDeclInfo
desugarValueDecl ops hasDiscard v = do
  body' <- desugarExpr ops hasDiscard v.body
  where' <- traverseEither (desugarLetBinding ops hasDiscard) v.whereBinds
  Right (v { body = body', whereBinds = where' })

desugarInstMethod :: Map String OpInfo -> Boolean -> InstanceMethodDecl -> Either String InstanceMethodDecl
desugarInstMethod ops hasDiscard m = do
  body' <- desugarExpr ops hasDiscard m.body
  where' <- traverseEither (desugarLetBinding ops hasDiscard) m.whereBinds
  Right (m { body = body', whereBinds = where' })

-- | Type lowering context.
type TypeLowerCtx =
  { modName :: ModuleName
  , types :: Map String (Array String)
  , qTypes :: Map (Tuple ModuleName String) (Array String)
  , syns :: Map String TypeSynInfo
  , qSyns :: Map (Tuple ModuleName String) TypeSynInfo
  , classes :: Map String ClassInfo
  , qClasses :: Map (Tuple ModuleName String) ClassInfo
  }

-- | Lower `data` declaration.
lowerDataDecl
  :: TypeLowerCtx
  -> { span :: SourceSpan, name :: String, vars :: Array String, ctors :: Array DataCtorDecl }
  -> Either String { dataDecl :: DataDecl, ctorBinds :: Array Bind, ctorInfos :: Array CtorInfo }
lowerDataDecl tctx decl = do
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
      scheme = { vars: decl.vars, constraints: [], ty: ctorTy }
      coreTy = schemeToCoreFn emptySubst Map.empty scheme
      coreFields = map (tyToCoreFn emptySubst Map.empty) fieldTys
      ann = typedAnn decl.span coreTy Nothing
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

-- | Lower `newtype` declaration (emits DataDecl + IsNewtype identity constructor).
lowerNewtypeDecl
  :: TypeLowerCtx
  -> { span :: SourceSpan, name :: String, vars :: Array String, ctorName :: String, field :: TypeExpr }
  -> Either String { dataDecl :: DataDecl, ctorBind :: Bind, ctorInfo :: CtorInfo }
lowerNewtypeDecl tctx decl = do
  let
    resTy = TAdt (Array.snoc tctx.modName decl.name) (map TRigid decl.vars)
    rigids = Set.fromFoldable decl.vars
  fieldTy <- lowerTypeExpr tctx Set.empty rigids decl.field
  let
    ctorTy = TFunc fieldTy resTy
    scheme = { vars: decl.vars, constraints: [], ty: ctorTy }
    coreTy = schemeToCoreFn emptySubst Map.empty scheme
    coreField = tyToCoreFn emptySubst Map.empty fieldTy
    ann = typedAnn decl.span coreTy Nothing
    absExpr = Abs (typedAnn decl.span coreTy (Just IsNewtype)) "x" (Var (emptyAnn decl.span) (Qualified Nothing "x"))
    ctorBind = NonRec ann decl.ctorName absExpr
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
    dataDecl :: DataDecl
    dataDecl =
      { name: decl.name
      , typeVars: decl.vars
      , constructors: [ { name: decl.ctorName, fields: [ coreField ] } ]
      }
  Right { dataDecl, ctorBind, ctorInfo }

-- | Lower `class` declaration into `ClassDecl`, `<Class>$Dict`, and method accessors.
lowerClassDecl
  :: TypeLowerCtx
  -> { span :: SourceSpan, supers :: Array ConstraintExpr, name :: String, vars :: Array String, members :: Array ClassMemberDecl }
  -> Either String { classDecl :: ClassDecl, binds :: Array Bind, info :: ClassInfo, methodBindings :: Map String VarBinding }
lowerClassDecl tctx decl = do
  let
    rigids = Set.fromFoldable decl.vars
    classFqn = Array.snoc tctx.modName decl.name
    dictCtorName = decl.name <> "$Dict"
  superCs <- traverseEither (lowerConstraintExpr tctx Set.empty rigids) decl.supers
  memberPairs <- traverseEither
    (\m -> do
      let Tuple mVars mBody = stripForalls m.ty
      let allRigids = Set.union rigids (Set.fromFoldable mVars)
      ty <- lowerTypeExpr tctx Set.empty allRigids mBody
      Right { span: m.span, name: m.name, mVars, ty }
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
      , superclasses: superCs
      , methods: map (\m -> Tuple m.name m.ty) memberPairs
      }

    classDecl :: ClassDecl
    classDecl =
      { name: decl.name
      , typeVars: decl.vars
      , superclasses: map (\c -> Tuple c.classFqn (map (tyToCoreFn emptySubst Map.empty) c.args)) superCs
      , methods: map (\m ->
          let base = tyToCoreFn emptySubst Map.empty m.ty
              mCf = if Array.null m.mVars then base else CFForAll m.mVars base
          in Tuple m.name mCf) memberPairs
      }

    -- Build `<Class>$Dict :: forall vars. { methods..., Super0 :: Unit -> Super ... } -> Class vars`
    methodRowFields = map (\m ->
      let base = tyToCoreFn emptySubst Map.empty m.ty
          mCf = if Array.null m.mVars then base else CFForAll m.mVars base
      in Tuple m.name mCf) memberPairs
    superRowFields =
      Array.mapWithIndex
        (\idx sc ->
          let
            sname = case Array.last sc.classFqn of
              Just s -> s <> show idx
              Nothing -> "Super" <> show idx
            sTy = CFFunc [ CFUnit ] (CFAdt sc.classFqn (map (tyToCoreFn emptySubst Map.empty) sc.args))
          in
            Tuple sname sTy
        )
        superCs
    dictRecTy = CFRecord (CFRow (methodRowFields <> superRowFields) Nothing)
    dictAdtTy = CFAdt classFqn (map CFTypeVar decl.vars)
    dictFnTy = CFFunc [ dictRecTy ] dictAdtTy
    dictCtorFullTy = if Array.null decl.vars then dictFnTy else CFForAll decl.vars dictFnTy

    dictBind :: Bind
    dictBind =
      NonRec
        (typedAnn decl.span dictCtorFullTy (Just IsTypeClassConstructor))
        dictCtorName
        (Abs (typedAnn decl.span dictCtorFullTy (Just IsNewtype)) "x" (Var (emptyAnn decl.span) (Qualified Nothing "x")))

    selfConstraint :: TyConstraint
    selfConstraint = { classFqn, args: map TRigid decl.vars }

    -- Build each method accessor `myEq :: forall a. MyEq a => a -> a -> Boolean`
    mkMethodBind m =
      let
        scheme :: Scheme
        scheme = { vars: decl.vars <> m.mVars, constraints: [ selfConstraint ], ty: m.ty }
        fullCoreTy = schemeToCoreFn emptySubst Map.empty scheme
        methodCoreTy = tyToCoreFn emptySubst Map.empty m.ty
        dictQ = Qualified (Just tctx.modName) dictCtorName
        body =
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
      in
        { bind: NonRec (typedAnn m.span fullCoreTy Nothing) m.name body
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
      info :: InstanceInfo
      info =
        { modName: tctx.modName
        , name: raw.name
        , classFqn: cls.fqn
        , typeVars: allRigids
        , constraints: cs
        , args: argTys
        }
    Right { raw, info, cls }

-- | Check an instance declaration, emitting its dictionary constructor application + superclass thunks.
checkInstanceDecl
  :: CheckCtx
  -> { raw :: RawInstanceDecl, info :: InstanceInfo, cls :: ClassInfo }
  -> Either String Bind
checkInstanceDecl ctx { raw, info, cls } = do
  let
    varMap = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip cls.typeVars info.args)
    instHeadTy = TAdt cls.fqn info.args
    instScheme :: Scheme
    instScheme = { vars: info.typeVars, constraints: info.constraints, ty: instHeadTy }
    instCoreTy = schemeToCoreFn emptySubst Map.empty instScheme

    -- Given dictionaries for this instance's constraints
    givens :: Array GivenDict
    givens =
      Array.mapWithIndex
        (\i c ->
          let
            dName = "dict_" <> show i
            dTy = CFAdt c.classFqn (map (tyToCoreFn emptySubst Map.empty) c.args)
          in
            { constraint: c
            , expr: Var (typedAnn raw.span dTy Nothing) (Qualified Nothing dName)
            }
        )
        info.constraints

    zctx :: ZonkCtx
    zctx =
      { subst: emptySubst
      , metaNames: Map.empty
      , classMap: ctx.allClassesByFqn
      , givens
      , instances: ctx.instances
      }

  -- Check every required method of the class
  let methodImplMap = foldl (\m im -> Map.insert im.name im m) Map.empty raw.methods
  methodCoreFields <- traverseEither
    (\(Tuple mName mRawTy) ->
      case Map.lookup mName methodImplMap of
        Nothing ->
          Left (typeErr raw.span ("missing method `" <> mName <> "` in instance " <> raw.name))
        Just impl -> do
          let
            expectedTy = substRigid varMap mRawTy
            wrapped = wrapInstMethod impl
          Tuple3 tExpr inferredTy st1 <- inferExpr ctx wrapped emptyUnifyState
          st2 <- unify impl.span inferredTy expectedTy st1
          coreE <- zonkExpr (zctx { subst = st2.subst }) tExpr
          Right (Tuple mName coreE)
    )
    cls.methods

  -- Resolve every superclass dictionary and wrap in `\$__unused -> superDict`
  superCoreFields <- traverseEither
    (\(Tuple idx sc) -> do
      let
        instSuper = substRigidConstraint varMap sc
        superShort = case Array.last sc.classFqn of
          Just s -> s
          Nothing -> "Super"
        fieldName = superShort <> show idx
        superDictCfTy = CFAdt instSuper.classFqn (map (tyToCoreFn emptySubst Map.empty) instSuper.args)
        thunkTy = CFFunc [ CFUnit ] superDictCfTy
      superExpr <- solveConstraint raw.span emptySubst Map.empty ctx.allClassesByFqn givens ctx.instances instSuper
      let thunk = Abs (typedAnn raw.span thunkTy Nothing) "$__unused" superExpr
      Right (Tuple fieldName thunk)
    )
    (Array.mapWithIndex Tuple cls.superclasses)

  -- Build `App (TypeApp... (Var Mod.Class$Dict) info.args...) (ObjectLiteral fields)`
  let
    methodRowFields =
      map (\(Tuple mName mRawTy) -> Tuple mName (tyToCoreFn emptySubst Map.empty (substRigid varMap mRawTy))) cls.methods
    superRowFields =
      Array.mapWithIndex
        (\idx sc ->
          let
            instSuper = substRigidConstraint varMap sc
            sname = case Array.last sc.classFqn of
              Just s -> s <> show idx
              Nothing -> "Super" <> show idx
            sTy = CFFunc [ CFUnit ] (CFAdt instSuper.classFqn (map (tyToCoreFn emptySubst Map.empty) instSuper.args))
          in
            Tuple sname sTy
        )
        cls.superclasses
    dictRecTy = CFRecord (CFRow (methodRowFields <> superRowFields) Nothing)
    instHeadCfTy = tyToCoreFn emptySubst Map.empty instHeadTy

    dictCtorBaseTy =
      let
        rawMethodRows = map (\(Tuple mName mRawTy) -> Tuple mName (tyToCoreFn emptySubst Map.empty mRawTy)) cls.methods
        rawSuperRows =
          Array.mapWithIndex
            (\idx sc ->
              let
                sname = case Array.last sc.classFqn of
                  Just s -> s <> show idx
                  Nothing -> "Super" <> show idx
                sTy = CFFunc [ CFUnit ] (CFAdt sc.classFqn (map (tyToCoreFn emptySubst Map.empty) sc.args))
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
          let cfArg = tyToCoreFn emptySubst Map.empty argTy
          in TypeApp (typedAnn raw.span (CFFunc [ dictRecTy ] instHeadCfTy) Nothing) e cfArg
        )
        dictCtorVar
        info.args

    objLit = Literal (typedAnn raw.span dictRecTy Nothing) (ObjectLiteral (methodCoreFields <> superCoreFields))
    dictExpr = App (typedAnn raw.span instHeadCfTy Nothing) dictCtorApplied objLit

    -- Wrap in leading dictionary lambdas `Abs "dict_0" ...`
    fullExpr = wrapConstraintLambdas raw.span info.constraints instHeadCfTy dictExpr
    bindAnn = typedAnn raw.span instCoreTy Nothing

  -- Use `Rec` if the instance references itself (e.g. `Eq (List a)`), else `NonRec`
  if exprMentionsIdent ctx.modName raw.name fullExpr then
    Right (Rec [ { ann: bindAnn, ident: raw.name, expr: fullExpr } ])
  else
    Right (NonRec bindAnn raw.name fullExpr)

wrapInstMethod :: InstanceMethodDecl -> SurfaceExpr
wrapInstMethod m =
  let
    withWhere =
      if Array.null m.whereBinds then m.body
      else ExprLet m.span m.whereBinds m.body
  in
    if Array.null m.params then withWhere
    else ExprLam m.span m.params withWhere

wrapConstraintLambdas :: SourceSpan -> Array TyConstraint -> CoreFnType -> Expr -> Expr
wrapConstraintLambdas span cs bodyCfTy bodyExpr =
  go 0 cs
  where
  go idx rem = case Array.uncons rem of
    Nothing -> bodyExpr
    Just { head: _, tail: rest } ->
      let
        dName = "dict_" <> show idx
        stepTy =
          CFConstrainedType
            (map (\c -> Tuple c.classFqn (map (tyToCoreFn emptySubst Map.empty) c.args)) rem)
            bodyCfTy
      in
        Abs (typedAnn span stepTy Nothing) dName (go (idx + 1) rest)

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

lowerForeign
  :: TypeLowerCtx
  -> { span :: SourceSpan, name :: String, ty :: TypeExpr }
  -> Either String { name :: String, scheme :: Scheme, ann :: Ann }
lowerForeign tctx decl = do
  scheme <- lowerTypeToScheme tctx decl.ty
  let coreTy = schemeToCoreFn emptySubst Map.empty scheme
  Right
    { name: decl.name
    , scheme
    , ann: typedAnn decl.span coreTy (Just IsForeign)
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

freeVarsValueDecl :: ValueDeclInfo -> Set String
freeVarsValueDecl v = freeVarsExpr Set.empty (wrapDeclExpr v)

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
                    let dTy = CFAdt c.classFqn (map (tyToCoreFn emptySubst Map.empty) c.args)
                    in { constraint: c, expr: Var (typedAnn item.span dTy Nothing) (Qualified Nothing ("dict_" <> show i)) }
                  )
                  explicitScheme.constraints
              zctx =
                { subst: st2.subst
                , metaNames: Map.empty
                , classMap: ctx.allClassesByFqn
                , givens
                , instances: ctx.instances
                }
            coreBody <- zonkExpr zctx item.expr
            let
              bodyCfTy = tyToCoreFn st2.subst Map.empty explicitScheme.ty
              coreExpr = wrapConstraintLambdas item.span explicitScheme.constraints bodyCfTy coreBody
              coreTy = schemeToCoreFn st2.subst Map.empty explicitScheme
              ann = typedAnn item.span coreTy Nothing
              env' = Map.insert item.name
                { scheme: explicitScheme
                , qualified: Qualified (Just ctx.modName) item.name
                , meta: Nothing
                }
                st.env
            Right { env: env', coreItems: Array.snoc st.coreItems { ann, ident: item.name, expr: coreExpr } }
          Nothing -> do
            let
              gen = generalize Set.empty st2.subst item.ty
              zctx =
                { subst: st2.subst
                , metaNames: gen.metaNames
                , classMap: ctx.allClassesByFqn
                , givens: []
                , instances: ctx.instances
                }
            coreExpr <- zonkExpr zctx item.expr
            let
              coreTy = schemeToCoreFn st2.subst gen.metaNames gen.scheme
              ann = typedAnn item.span coreTy Nothing
              env' = Map.insert item.name
                { scheme: gen.scheme
                , qualified: Qualified (Just ctx.modName) item.name
                , meta: Nothing
                }
                st.env
            Right { env: env', coreItems: Array.snoc st.coreItems { ann, ident: item.name, expr: coreExpr } }
    )
    (Right { env: ctx.env, coreItems: [] })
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

-- | Expression type inference.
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
  ExprRecordUpdate span baseExpr updates -> do
    Tuple3 baseCore baseTy st1 <- inferExpr ctx baseExpr st0
    Tuple { coreFields, rowFields } st2 <- inferRecordFields ctx updates st1
    let
      Tuple tailTy st3 = freshMeta st2
      expectedRecTy = TRecord (TRow rowFields (Just tailTy))
    st4 <- unify span baseTy expectedRecTy st3
    Right (Tuple3 (TObjectUpdate { span, ty: baseTy, meta: Nothing } baseCore coreFields) baseTy st4)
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
          ann = { span, ty: inst.ty, meta: info.meta }
          baseNode =
            if Array.null inst.typeArgs then TVar ann info.qualified
            else TInstVar ann info.qualified info.scheme inst.typeArgs
          withDicts =
            foldl (\acc c -> TDictApp ann acc c) baseNode inst.constraints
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
  ExprTyped span inner tyExpr -> do
    let
      tctx =
        { modName: ctx.modName
        , types: ctx.types
        , qTypes: ctx.qTypes
        , syns: ctx.syns
        , qSyns: ctx.qSyns
        , classes: ctx.classes
        , qClasses: ctx.qClasses
        }
    expectedTy <- lowerTypeExpr tctx Set.empty Set.empty tyExpr
    Tuple3 innerCore innerTy st1 <- inferExpr ctx inner st0
    st2 <- unify span innerTy expectedTy st1
    Right (Tuple3 innerCore expectedTy st2)
  ExprOpChain span _ _ ->
    Left (typeErr span "internal error: unresolved operator chain reached typechecker")
  ExprDo span _ ->
    Left (typeErr span "internal error: undesugared do-block reached typechecker")

lookupVar :: CheckCtx -> Maybe ModuleName -> String -> Maybe VarBinding
lookupVar ctx mMod name = case mMod of
  Nothing -> Map.lookup name ctx.env
  Just mn ->
    case Map.lookup (Tuple mn name) ctx.qEnv of
      Just b -> Just b
      Nothing ->
        if mn == ctx.modName then Map.lookup name ctx.env
        else Nothing

lookupCtor :: CheckCtx -> Maybe ModuleName -> String -> Maybe CtorInfo
lookupCtor ctx mMod name = case mMod of
  Nothing -> Map.lookup name ctx.ctors
  Just mn ->
    case Map.lookup (Tuple mn name) ctx.qCtors of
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
        Tuple3 patCore env' st2 <- checkBinder ctx pat rhsTy ctx.env st1
        Tuple3 bodyCore bodyTy st3 <- inferLetChunks (ctx { env = env' }) span rest body st2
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
    tctx =
      { modName: ctx.modName
      , types: ctx.types
      , qTypes: ctx.qTypes
      , syns: ctx.syns
      , qSyns: ctx.qSyns
      , classes: ctx.classes
      , qClasses: ctx.qClasses
      }
  lbs <- traverseEither (\n -> case Map.lookup n bindMap of
    Nothing -> Left ("internal error: missing local binding " <> n)
    Just lb -> Right lb) names

  localSigs <- foldl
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

  Tuple items st2 <- foldl
    (\acc lb -> case acc of
      Left err -> Left err
      Right (Tuple xs st) -> do
        Tuple3 ce ty stA <- inferExpr sccCtx (wrapLetVal lb) st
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
          let branchCtx = ctx { env = branchEnv }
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

-- | Zonking + Dictionary Resolution: converts `TExpr` into final `tcorefn` `Expr`.
zonkExpr :: ZonkCtx -> TExpr -> Either String Expr
zonkExpr zctx = go
  where
  zAnn :: TAnn -> Ann
  zAnn a = typedAnn a.span (tyToCoreFn zctx.subst zctx.metaNames a.ty) a.meta

  go = case _ of
    TVar ann q ->
      Right (Var (zAnn ann) q)
    TInstVar ann q scheme typeArgs ->
      Right (zonkInstVar zctx.subst zctx.metaNames ann q scheme typeArgs)
    TDictApp ann inner constraint -> do
      innerCore <- go inner
      dictExpr <- solveConstraint ann.span zctx.subst zctx.metaNames zctx.classMap zctx.givens zctx.instances constraint
      Right (App (typedAnn ann.span (tyToCoreFn zctx.subst zctx.metaNames ann.ty) (Just IsSyntheticApp)) innerCore dictExpr)
    TLiteral ann lit -> do
      lit' <- traverseLit go lit
      Right (Literal (zAnn ann) lit')
    TAccessor ann field e -> do
      e' <- go e
      Right (Accessor (zAnn ann) field e')
    TObjectUpdate ann base updates -> do
      base' <- go base
      updates' <- traverseEither (\(Tuple k v) -> map (Tuple k) (go v)) updates
      let
        updatedKeys = Set.fromFoldable (map (\(Tuple k _) -> k) updates)
        copyKeys = case applySubst zctx.subst ann.ty of
          TRecord (TRow allFields Nothing) ->
            Just (Array.mapMaybe (\(Tuple k _) -> if Set.member k updatedKeys then Nothing else Just k) allFields)
          _ -> Nothing
      Right (ObjectUpdate (zAnn ann) base' copyKeys updates')
    TAbs ann param body -> do
      body' <- go body
      Right (Abs (zAnn ann) param body')
    TAppExpr ann fn arg -> do
      fn' <- go fn
      arg' <- go arg
      Right (App (zAnn ann) fn' arg')
    TCase ann scs alts -> do
      scs' <- traverseEither go scs
      alts' <- traverseEither zonkAlt alts
      Right (Case (zAnn ann) scs' alts')
    TLet ann binds body -> do
      binds' <- traverseEither zonkBind binds
      body' <- go body
      Right (Let (zAnn ann) binds' body')

  zonkBind = case _ of
    TNonRec ann mScheme localMetas ident e -> do
      let
        merged = Map.union localMetas zctx.metaNames
        bindAnn = case mScheme of
          Just sc -> typedAnn ann.span (schemeToCoreFn zctx.subst merged sc) ann.meta
          Nothing -> typedAnn ann.span (tyToCoreFn zctx.subst merged ann.ty) ann.meta
      e' <- zonkExpr (zctx { metaNames = merged }) e
      Right (NonRec bindAnn ident e')
    TRec bs -> do
      bs' <- traverseEither
        (\b -> do
          let
            merged = Map.union b.metaNames zctx.metaNames
            bindAnn = case b.scheme of
              Just sc -> typedAnn b.ann.span (schemeToCoreFn zctx.subst merged sc) b.ann.meta
              Nothing -> typedAnn b.ann.span (tyToCoreFn zctx.subst merged b.ann.ty) b.ann.meta
          e' <- zonkExpr (zctx { metaNames = merged }) b.expr
          Right { ann: bindAnn, ident: b.ident, expr: e' }
        )
        bs
      Right (Rec bs')

  zonkAlt = case _ of
    TCaseAlt binders body -> do
      body' <- go body
      Right (CaseAlternative (map zonkBinder binders) (Right body'))
    TCaseAltGuarded binders guards -> do
      guards' <- traverseEither (\(Tuple g e) -> do
        g' <- go g
        e' <- go e
        Right (Tuple g' e')) guards
      Right (CaseAlternative (map zonkBinder binders) (Left guards'))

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
            , constraints: map (substRigidConstraint subMap') scheme.constraints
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

traverseLit :: forall e a b. (a -> Either e b) -> Literal a -> Either e (Literal b)
traverseLit f = case _ of
  IntLiteral n -> Right (IntLiteral n)
  NumberLiteral n -> Right (NumberLiteral n)
  StringLiteral s -> Right (StringLiteral s)
  CharLiteral c -> Right (CharLiteral c)
  BooleanLiteral b -> Right (BooleanLiteral b)
  ArrayLiteral xs -> map ArrayLiteral (traverseEither f xs)
  ObjectLiteral fs -> map ObjectLiteral (traverseEither (\(Tuple k v) -> map (Tuple k) (f v)) fs)

-- | Lower surface `TypeExpr` into `Scheme` / `Ty` (resolving imports & expanding synonyms).
lowerTypeToScheme :: TypeLowerCtx -> TypeExpr -> Either String Scheme
lowerTypeToScheme tctx tyExpr = do
  let
    Tuple vars inner0 = stripForalls tyExpr
    Tuple rawCs inner1 = stripConstraints inner0
    rigids = Set.fromFoldable vars
  cs <- traverseEither (lowerConstraintExpr tctx Set.empty rigids) rawCs
  ty <- lowerTypeExpr tctx Set.empty rigids inner1
  Right { vars, constraints: cs, ty }

stripForalls :: TypeExpr -> Tuple (Array String) TypeExpr
stripForalls = case _ of
  TyForall _ vs body ->
    let Tuple more inner = stripForalls body
    in Tuple (vs <> more) inner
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
  Just mn -> case Map.lookup (Tuple mn name) tctx.qClasses of
    Just cls -> Right cls
    Nothing ->
      if mn == tctx.modName then
        case Map.lookup name tctx.classes of
          Just cls -> Right cls
          Nothing -> Left (typeErr span ("unknown type class: " <> intercalate "." mn <> "." <> name))
      else
        Left (typeErr span ("unknown type class: " <> intercalate "." mn <> "." <> name))

lowerTypeExpr :: TypeLowerCtx -> Set String -> Set String -> TypeExpr -> Either String Ty
lowerTypeExpr tctx visited rigids = go
  where
  go = case _ of
    TyForall sp _ _ ->
      Left (typeErr sp "nested rank-N forall is not supported in Milestone 2")
    TyConstrained sp _ _ ->
      Left (typeErr sp "nested constrained type is not supported in Milestone 2")
    TyVar _ v ->
      Right (TRigid v)
    TyCon sp mMod name ->
      case lookupSyn tctx mMod name of
        Just syn -> expandSyn sp name syn []
        Nothing -> Right (resolveTypeCon tctx mMod name [])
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
        TyCon _ mMod name ->
          case lookupSyn tctx mMod name of
            Just syn -> expandSyn sp name syn args
            Nothing -> do
              argTys <- traverseEither go args
              case Tuple mMod name of
                Tuple Nothing "Array" ->
                  case argTys of
                    [ e ] -> Right (TArray e)
                    _ -> Left (typeErr sp "Array expects 1 type argument")
                _ -> Right (resolveTypeCon tctx mMod name argTys)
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
      bodyTy <- lowerTypeExpr (tctx { modName = syn.modName }) (Set.insert name visited) (Set.union rigids (Set.fromFoldable syn.vars)) syn.body
      let sub = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip syn.vars argTys)
      Right (substRigid sub bodyTy)

lookupSyn :: TypeLowerCtx -> Maybe ModuleName -> String -> Maybe TypeSynInfo
lookupSyn tctx mMod name = case mMod of
  Nothing -> Map.lookup name tctx.syns
  Just mn ->
    case Map.lookup (Tuple mn name) tctx.qSyns of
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
        other -> case Map.lookup other tctx.types of
          Just fqn -> TAdt fqn []
          Nothing -> TAdt (Array.snoc tctx.modName other) []
    else
      case name of
        "Effect" -> TAdt [ "Effect", "Effect" ] args
        other -> case Map.lookup other tctx.types of
          Just fqn -> TAdt fqn args
          Nothing -> TAdt (Array.snoc tctx.modName other) args
  Just mn ->
    case Map.lookup (Tuple mn name) tctx.qTypes of
      Just fqn -> TAdt fqn args
      Nothing -> TAdt (Array.snoc mn name) args

unwindTypeApp :: TypeExpr -> Array TypeExpr -> Tuple TypeExpr (Array TypeExpr)
unwindTypeApp ty acc = case ty of
  TyApp _ f x -> unwindTypeApp f (Array.cons x acc)
  _ -> Tuple ty acc

nubStrings :: Array String -> Array String
nubStrings xs =
  (foldl
    (\acc s ->
      if Set.member s acc.seen then acc
      else { seen: Set.insert s acc.seen, out: Array.snoc acc.out s }
    )
    { seen: Set.empty, out: [] }
    xs
  ).out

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
