module Mu.Check.Warnings
  ( checkModuleWarnings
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
import Data.String.CodeUnits as SCU
import Data.Tuple (Tuple(..))
import Mu.CoreFn.Types (Bind(..), Binder(..), CaseAlternative(..), Expr(..), Literal(..), ModuleName, Qualified(..), SourceSpan)
import Mu.CoreFn.Types as CoreFn
import Mu.Diagnostic (Diagnostic, mkWarningAt)
import Mu.Module.Interface (CtorInfo, ModuleInterface)
import Mu.Pure as Pure
import Mu.Syntax.Ast (CaseBranch, ConstraintExpr, Decl(..), DoStmt(..), ExportItem(..), ImportDecl, ImportItem(..), InstanceMethodDecl, LetBinding(..), SurfaceBinder(..), SurfaceExpr(..), SurfaceModule, TypeExpr(..))

modKeyFast :: ModuleName -> String
modKeyFast = case _ of
  [ a ] -> a
  [ a, b ] -> a <> "." <> b
  [ a, b, c ] -> a <> "." <> b <> "." <> c
  xs -> Pure.joinStrings "." xs

setInsert :: String -> Set String -> Set String
setInsert k s = if Set.member k s then s else Set.insert k s

qSetInsert :: String -> String -> Map String (Set String) -> Map String (Set String)
qSetInsert mk n m = case Map.lookup mk m of
  Nothing -> Map.insert mk (Set.singleton n) m
  Just s -> if Set.member n s then m else Map.insert mk (Set.insert n s) m

qSetMember :: String -> String -> Map String (Set String) -> Boolean
qSetMember mk n m = case Map.lookup mk m of
  Nothing -> false
  Just s -> Set.member n s

type UsageAcc =
  { unqualVals :: Set String
  , unqualTypes :: Set String
  , qualMods :: Set String
  , qualNames :: Map String (Set String)
  , reExportMods :: Set String
  , hasImplicitPrelude :: Boolean
  }

emptyUsage :: UsageAcc
emptyUsage =
  { unqualVals: Set.empty
  , unqualTypes: Set.empty
  , qualMods: Set.empty
  , qualNames: Map.empty
  , reExportMods: Set.empty
  , hasImplicitPrelude: false
  }

checkModuleWarnings
  :: ModuleName
  -> String
  -> SurfaceModule
  -> CoreFn.Module
  -> Map String ModuleInterface
  -> Array Diagnostic
checkModuleWarnings modName filePath surf coreMod depIfaces =
  let
    modKey = modKeyFast modName
    Tuple openImpMods explicitImpMods = foldl
      (\(Tuple om em) imp ->
        let mk = modKeyFast imp.moduleName
        in case imp.items of
          Just _ | not imp.hiding -> Tuple om (setInsert mk em)
          _ -> Tuple (setInsert mk om) em
      )
      (Tuple Set.empty Set.empty)
      surf.imports
    coreRefs = collectCoreRefs openImpMods explicitImpMods coreMod
    surfRefs = collectSurfaceRefs surf
    importWarns = checkImports modKey filePath surf.imports depIfaces surfRefs coreRefs
    declWarns = checkDeclsWarnings modKey filePath surf.decls
  in
    importWarns <> declWarns

-- ============================================================================
-- CoreFn reference collection (captures resolved values, ctors & instance dicts)
-- ============================================================================

type CoreRefs =
  { mods :: Set String
  , vals :: Map String (Set String)
  }

collectCoreRefs :: Set String -> Set String -> CoreFn.Module -> CoreRefs
collectCoreRefs openImpMods explicitImpMods cm =
  if Set.isEmpty openImpMods && Set.isEmpty explicitImpMods then
    { mods: Set.empty, vals: Map.empty }
  else
    foldl goBind { mods: Set.empty, vals: Map.empty } cm.decls
  where
  addQual acc = case _ of
    Qualified (Just m) n ->
      let
        mk = modKeyFast m
        needMod = Set.member mk openImpMods && not (Set.member mk acc.mods)
        needVal = Set.member mk explicitImpMods && not (qSetMember mk n acc.vals)
      in
        if not needMod && not needVal then acc
        else
          { mods: if needMod then Set.insert mk acc.mods else acc.mods
          , vals: if needVal then qSetInsert mk n acc.vals else acc.vals
          }
    Qualified Nothing _ -> acc

  goBind acc = case _ of
    NonRec _ _ e -> goExpr acc e
    Rec bs -> foldl (\a b -> goExpr a b.expr) acc bs

  goExpr acc = case _ of
    Var _ q -> addQual acc q
    Literal _ lit -> goLitExpr acc lit
    Abs _ _ body -> goExpr acc body
    App _ f x -> goExpr (goExpr acc f) x
    TypeApp _ f _ -> goExpr acc f
    Accessor _ _ e -> goExpr acc e
    ObjectUpdate _ e _ upds -> foldl (\a (Tuple _ v) -> goExpr a v) (goExpr acc e) upds
    Let _ bs body -> goExpr (foldl goBind acc bs) body
    Case _ scs alts ->
      let acc1 = foldl goExpr acc scs
      in foldl goAlt acc1 alts
    Constructor _ _ _ _ -> acc

  goLitExpr acc = case _ of
    ArrayLiteral xs -> foldl goExpr acc xs
    ObjectLiteral kvs -> foldl (\a (Tuple _ v) -> goExpr a v) acc kvs
    _ -> acc

  goAlt acc (CaseAlternative bs res) =
    let acc1 = foldl goBinder acc bs
    in case res of
      Right e -> goExpr acc1 e
      Left gs -> foldl (\a (Tuple g e) -> goExpr (goExpr a g) e) acc1 gs

  goBinder acc = case _ of
    NullBinder _ -> acc
    VarBinder _ _ -> acc
    LiteralBinder _ lit -> case lit of
      ArrayLiteral bs -> foldl goBinder acc bs
      ObjectLiteral kvs -> foldl (\a (Tuple _ b) -> goBinder a b) acc kvs
      _ -> acc
    ConstructorBinder _ tyQ ctorQ bs ->
      let
        acc1 = addQual (addQual acc tyQ) ctorQ
      in
        foldl goBinder acc1 bs
    NamedBinder _ _ b -> goBinder acc b

-- ============================================================================
-- Surface AST reference collection (types, classes, operators, aliases, exports)
-- ============================================================================

collectSurfaceRefs :: SurfaceModule -> UsageAcc
collectSurfaceRefs surf =
  let
    u0 = case surf.exports of
      Nothing -> emptyUsage
      Just exps -> foldl goExport emptyUsage exps
  in
    foldl goDecl u0 surf.decls
  where
  useVal :: Maybe ModuleName -> String -> UsageAcc -> UsageAcc
  useVal mMod name u = case mMod of
    Nothing ->
      if Set.member name u.unqualVals then u
      else u { unqualVals = Set.insert name u.unqualVals }
    Just m ->
      let
        mk = modKeyFast m
        needMod = not (Set.member mk u.qualMods)
        needName = not (qSetMember mk name u.qualNames)
      in
        if not needMod && not needName then u
        else
          u
            { qualMods = if needMod then Set.insert mk u.qualMods else u.qualMods
            , qualNames = if needName then qSetInsert mk name u.qualNames else u.qualNames
            }

  useType :: Maybe ModuleName -> String -> UsageAcc -> UsageAcc
  useType mMod name u = case mMod of
    Nothing ->
      if Set.member name u.unqualTypes then u
      else u { unqualTypes = Set.insert name u.unqualTypes }
    Just m ->
      let
        mk = modKeyFast m
        needMod = not (Set.member mk u.qualMods)
        needName = not (qSetMember mk name u.qualNames)
      in
        if not needMod && not needName then u
        else
          u
            { qualMods = if needMod then Set.insert mk u.qualMods else u.qualMods
            , qualNames = if needName then qSetInsert mk name u.qualNames else u.qualNames
            }

  goExport u = case _ of
    ExportValue v -> u { unqualVals = setInsert v u.unqualVals }
    ExportOp op -> u { unqualVals = setInsert op u.unqualVals }
    ExportTypeOp op -> u { unqualTypes = setInsert op u.unqualTypes }
    ExportType t mCs ->
      let u1 = u { unqualTypes = setInsert t u.unqualTypes }
      in case mCs of
        Just cs -> foldl (\a c -> a { unqualVals = setInsert c a.unqualVals }) u1 cs
        Nothing -> u1
    ExportClass c -> u { unqualTypes = setInsert c u.unqualTypes }
    ExportModule m ->
      let mk = modKeyFast m
      in u { qualMods = setInsert mk u.qualMods, reExportMods = setInsert mk u.reExportMods }

  goDecl u = case _ of
    DeclForeignImport _ _ ty -> goTy u ty
    DeclForeignData _ _ kindTy -> goTy u kindTy
    DeclKindSig _ _ ty -> goTy u ty
    DeclData _ _ _ ctors -> foldl (\a c -> foldl goTy a c.fields) u ctors
    DeclNewtype _ _ _ _ ty -> goTy u ty
    DeclTypeSynonym _ _ _ ty -> goTy u ty
    DeclClass _ supers _ _ _ members ->
      let u1 = foldl goConstraint u supers
      in foldl (\a m -> goTy a m.ty) u1 members
    DeclInstance _ _ _ cs mMod clsName args methods ->
      let
        u1 = useType mMod clsName (foldl goConstraint u cs)
        u2 = foldl goTy u1 args
      in
        foldl goMethod u2 methods
    DeclDerive _ _ _ cs mMod clsName args ->
      let
        u1 = (useType mMod clsName (foldl goConstraint u cs)) { hasImplicitPrelude = true }
      in
        foldl goTy u1 args
    DeclFixity _ isType _ _ mMod target _ ->
      if isType then useType mMod target u else useVal mMod target u
    DeclTypeSig _ _ ty -> goTy u ty
    DeclValue _ _ params body ws ->
      let
        u1 = foldl goBinder u params
        u2 = goExpr u1 body
      in
        foldl goLet u2 ws

  goMethod u m =
    let
      u1 = foldl goBinder u m.params
      u2 = goExpr u1 m.body
    in
      foldl goLet u2 m.whereBinds

  goConstraint u c =
    foldl goTy (useType c.classMod c.className u) c.args

  goTy u = case _ of
    TyCon _ mMod n -> useType mMod n u
    TyVar _ _ -> u
    TyString _ _ -> u
    TyInt _ _ -> u
    TyWildcard _ -> u
    TyApp _ a b -> goTy (goTy u a) b
    TyOp _ a mMod op b -> goTy (goTy (useType mMod op u) a) b
    TyKinded _ a k -> goTy (goTy u a) k
    TyArrow _ a b -> goTy (goTy u a) b
    TyForall _ _ b -> goTy u b
    TyConstrained _ cs b -> goTy (foldl goConstraint u cs) b
    TyRecord _ fs mTail ->
      let u1 = foldl (\a (Tuple _ t) -> goTy a t) u fs
      in case mTail of
        Nothing -> u1
        Just tl -> goTy u1 tl
    TyRow _ fs mTail ->
      let u1 = foldl (\a (Tuple _ t) -> goTy a t) u fs
      in case mTail of
        Nothing -> u1
        Just tl -> goTy u1 tl

  goBinder u = case _ of
    PatWildcard _ -> u
    PatVar _ _ -> u
    PatInt _ _ -> u
    PatNumber _ _ -> u
    PatString _ _ -> u
    PatChar _ _ -> u
    PatBool _ _ -> u
    PatCtor _ mMod n bs -> foldl goBinder (useVal mMod n u) bs
    PatNamed _ _ b -> goBinder u b
    PatArray _ bs -> foldl goBinder u bs
    PatRecord _ kvs -> foldl (\a (Tuple _ b) -> goBinder a b) u kvs
    PatOpChain _ first segs ->
      foldl (\a s -> goBinder (useVal s.modName s.op a) s.rhs) (goBinder u first) segs
    PatTyped _ b ty -> goTy (goBinder u b) ty

  goLet u = case _ of
    LetVal lv ->
      let
        u1 = case lv.sig of
          Nothing -> u
          Just ty -> goTy u ty
        u2 = foldl goBinder u1 lv.params
      in
        goExpr u2 lv.value
    LetPat _ b e -> goExpr (goBinder u b) e

  goDoStmt u = case _ of
    DoBind _ b e -> goExpr (goBinder u b) e
    DoLet _ bs -> foldl goLet u bs
    DoExpr _ e -> goExpr u e

  goExpr u = case _ of
    ExprInt _ n ->
      if n < 0 then useVal Nothing "negate" (u { hasImplicitPrelude = true }) else u
    ExprNumber _ x ->
      if x < 0.0 then useVal Nothing "negate" (u { hasImplicitPrelude = true }) else u
    ExprString _ _ -> u
    ExprChar _ _ -> u
    ExprBool _ _ -> u
    ExprWildcard _ -> u
    ExprNegate _ e -> goExpr (useVal Nothing "negate" (u { hasImplicitPrelude = true })) e
    ExprArray _ xs -> foldl goExpr u xs
    ExprRecord _ kvs -> foldl (\a (Tuple _ e) -> goExpr a e) u kvs
    ExprRecordUpdate _ e kvs -> foldl (\a (Tuple _ v) -> goExpr a v) (goExpr u e) kvs
    ExprAccess _ e _ -> goExpr u e
    ExprVar _ mMod n -> useVal mMod n u
    ExprCtor _ mMod n -> useVal mMod n u
    ExprApp _ f x -> goExpr (goExpr u f) x
    ExprOpChain _ first segs ->
      foldl
        (\a s ->
          let
            a1 = case s.backtickExpr of
              Just be -> goExpr a be
              Nothing -> useVal s.modName s.op a
          in
            goExpr a1 s.rhs
        )
        (goExpr u first)
        segs
    ExprLam _ bs body -> goExpr (foldl goBinder u bs) body
    ExprLet _ bs body -> goExpr (foldl goLet u bs) body
    ExprDo _ mMod stmts ->
      let
        u1 = case mMod of
          Nothing -> u { hasImplicitPrelude = true }
          Just m -> u { qualMods = setInsert (modKeyFast m) u.qualMods }
        goInit a = case _ of
          DoBind _ b e -> goExpr (goBinder (useVal mMod "bind" a) b) e
          DoLet _ bs -> foldl goLet a bs
          DoExpr _ e -> goExpr (useVal mMod "discard" a) e
      in
        case Array.unsnoc stmts of
          Nothing -> u1
          Just { init, last } -> goDoStmt (foldl goInit u1 init) last
    ExprAdo _ mMod stmts body ->
      let
        u1 = case mMod of
          Nothing -> u { hasImplicitPrelude = true }
          Just m -> u { qualMods = setInsert (modKeyFast m) u.qualMods }
        nBinds = Array.length (Array.filter (\s -> case s of
          DoLet _ _ -> false
          _ -> true) stmts)
        u2 =
          if nBinds == 0 then useVal mMod "pure" u1
          else if nBinds == 1 then useVal mMod "map" u1
          else useVal mMod "apply" (useVal mMod "map" u1)
      in
        goExpr (foldl goDoStmt u2 stmts) body
    ExprIf _ c t f -> goExpr (goExpr (goExpr u c) t) f
    ExprCase _ scs brs -> foldl goBranch (foldl goExpr u scs) brs
    ExprTyped _ e ty -> goTy (goExpr u e) ty
    ExprTypeApp _ e ty -> goTy (goExpr u e) ty

  goBranch u br =
    let
      u1 = foldl goBinder u br.binders
      u2 = foldl (\a (Tuple g e) -> goExpr (goExpr a g) e) u1 br.guards
    in
      case br.body of
        Nothing -> u2
        Just b -> goExpr u2 b

-- ============================================================================
-- Import diagnostics: DuplicateImport, DuplicateSelectiveImport,
--                     UnusedImport, UnusedExplicitImport, UnusedDctorExplicitImport
-- ============================================================================

checkImports
  :: String
  -> String
  -> Array ImportDecl
  -> Map String ModuleInterface
  -> UsageAcc
  -> CoreRefs
  -> Array Diagnostic
checkImports modKey filePath imports depIfaces surfRefs coreRefs =
  (foldl step { seenOpen: Set.empty, warns: [] } imports).warns
  where
  isPrimMod mn = case Array.head mn of
    Just "Prim" -> true
    _ -> false

  step acc imp =
    let
      impNameStr = modKeyFast imp.moduleName
      isOpen = case imp.items of
        Nothing -> true
        Just _ -> imp.hiding
      openKey = impNameStr <> "\x00" <> case imp.alias of
        Nothing -> ""
        Just al -> modKeyFast al
      Tuple seenOpen' dupWarns =
        if isOpen then
          if Set.member openKey acc.seenOpen then
            Tuple acc.seenOpen
              [ mkWarningAt "DuplicateImport" modKey filePath imp.span
                  ("Duplicate import of module " <> impNameStr <> ".")
              ]
          else
            Tuple (Set.insert openKey acc.seenOpen) []
        else
          Tuple acc.seenOpen []
      itemWarns =
        if isPrimMod imp.moduleName then []
        else checkOneImport modKey filePath imp impNameStr depIfaces surfRefs coreRefs
    in
      { seenOpen: seenOpen'
      , warns: acc.warns <> dupWarns <> itemWarns
      }

checkOneImport
  :: String
  -> String
  -> ImportDecl
  -> String
  -> Map String ModuleInterface
  -> UsageAcc
  -> CoreRefs
  -> Array Diagnostic
checkOneImport modKey filePath imp impNameStr depIfaces surfRefs coreRefs =
  let
    isReExported =
      Set.member impNameStr surfRefs.reExportMods
        || case imp.alias of
          Just al -> Set.member (modKeyFast al) surfRefs.reExportMods
          Nothing -> false
  in
    if isReExported then []
    else
      case imp.items of
        Just items | not imp.hiding ->
          checkExplicitList modKey filePath imp impNameStr items depIfaces surfRefs coreRefs
        _ ->
          -- Open or hiding import
          case imp.alias of
            Just al ->
              if Set.member (modKeyFast al) surfRefs.qualMods || Set.member impNameStr coreRefs.mods then
                []
              else
                [ mkWarningAt "UnusedImport" modKey filePath imp.span
                    ("The import of module " <> impNameStr <> " is redundant.")
                ]
            Nothing ->
              if impNameStr == "Prelude" && surfRefs.hasImplicitPrelude then
                []
              else if Set.member impNameStr coreRefs.mods then
                []
              else
                case Map.lookup impNameStr depIfaces of
                  Nothing -> []
                  Just iface ->
                    if anyIfaceItemUsed iface surfRefs then
                      []
                    else
                      [ mkWarningAt "UnusedImport" modKey filePath imp.span
                          ("The import of module " <> impNameStr <> " is redundant.")
                      ]

anyIfaceItemUsed :: ModuleInterface -> UsageAcc -> Boolean
anyIfaceItemUsed iface surfRefs =
  anyKeyIn iface.values surfRefs.unqualVals
    || anyKeyIn iface.ctors surfRefs.unqualVals
    || anyKeyIn iface.operators surfRefs.unqualVals
    || anyKeyIn iface.types surfRefs.unqualTypes
    || anyKeyIn iface.syns surfRefs.unqualTypes
    || anyKeyIn iface.classes surfRefs.unqualTypes
  where
  anyKeyIn :: forall v. Map String v -> Set String -> Boolean
  anyKeyIn m s =
    Array.any (\(Tuple k _) -> Set.member k s) (Map.toUnfoldable m :: Array (Tuple String v))

checkExplicitList
  :: String
  -> String
  -> ImportDecl
  -> String
  -> Array ImportItem
  -> Map String ModuleInterface
  -> UsageAcc
  -> CoreRefs
  -> Array Diagnostic
checkExplicitList modKey filePath imp impNameStr items depIfaces surfRefs coreRefs =
  let
    mIface = Map.lookup impNameStr depIfaces
    aliasKey = map modKeyFast imp.alias
    isValUsed n = case aliasKey of
      Nothing ->
        Set.member n surfRefs.unqualVals
          || qSetMember impNameStr n coreRefs.vals
      Just al ->
        qSetMember al n surfRefs.qualNames
          || qSetMember impNameStr n coreRefs.vals
    isTypeUsed n = case aliasKey of
      Nothing -> Set.member n surfRefs.unqualTypes
      Just al -> qSetMember al n surfRefs.qualNames
    ctorsOfType tn = case mIface of
      Nothing -> []
      Just iface ->
        Array.mapMaybe
          (\(Tuple cName cInfo) ->
            case cInfo.typeName of
              Qualified _ t | t == tn -> Just cName
              _ -> Nothing
          )
          (Map.toUnfoldable iface.ctors :: Array (Tuple String CtorInfo))
    res =
      foldl
        (\acc item ->
          let
            k = importItemKey item
            dupW =
              if Set.member k acc.seen then
                [ mkWarningAt "DuplicateSelectiveImport" modKey filePath imp.span
                    ("Duplicate import of " <> importItemLabel item <> " from " <> impNameStr <> ".")
                ]
              else []
            seen' = Set.insert k acc.seen
            unusedW = case item of
              ImportValue v ->
                if isValUsed v then []
                else
                  [ mkWarningAt "UnusedExplicitImport" modKey filePath imp.span
                      ("The import of value " <> v <> " from module " <> impNameStr <> " is redundant.")
                  ]
              ImportOp op ->
                if isValUsed op then []
                else
                  [ mkWarningAt "UnusedExplicitImport" modKey filePath imp.span
                      ("The import of operator (" <> op <> ") from module " <> impNameStr <> " is redundant.")
                  ]
              ImportTypeOp op ->
                if isTypeUsed op then []
                else
                  [ mkWarningAt "UnusedExplicitImport" modKey filePath imp.span
                      ("The import of type operator (" <> op <> ") from module " <> impNameStr <> " is redundant.")
                  ]
              ImportClass c ->
                if isTypeUsed c then []
                else
                  [ mkWarningAt "UnusedExplicitImport" modKey filePath imp.span
                      ("The import of class " <> c <> " from module " <> impNameStr <> " is redundant.")
                  ]
              ImportType tn Nothing ->
                if isTypeUsed tn then []
                else
                  [ mkWarningAt "UnusedExplicitImport" modKey filePath imp.span
                      ("The import of type " <> tn <> " from module " <> impNameStr <> " is redundant.")
                  ]
              ImportType tn (Just []) ->
                if isTypeUsed tn || Array.any isValUsed (ctorsOfType tn) then []
                else
                  [ mkWarningAt "UnusedExplicitImport" modKey filePath imp.span
                      ("The import of type " <> tn <> "(..) from module " <> impNameStr <> " is redundant.")
                  ]
              ImportType tn (Just cs) ->
                let
                  tUsed = isTypeUsed tn
                  unusedCs = Array.filter (\c -> not (isValUsed c)) cs
                in
                  if not tUsed && Array.length unusedCs == Array.length cs then
                    [ mkWarningAt "UnusedExplicitImport" modKey filePath imp.span
                        ("The import of type " <> tn <> " from module " <> impNameStr <> " is redundant.")
                    ]
                  else
                    map
                      (\c ->
                        mkWarningAt "UnusedDctorExplicitImport" modKey filePath imp.span
                          ("The import of data constructor " <> c <> " of type " <> tn <> " from module " <> impNameStr <> " is redundant.")
                      )
                      unusedCs
          in
            { seen: seen', warns: acc.warns <> dupW <> unusedW }
        )
        { seen: Set.empty, warns: [] }
        items
  in
    res.warns
  where
  importItemKey = case _ of
    ImportValue v -> "v:" <> v
    ImportOp op -> "o:" <> op
    ImportTypeOp op -> "to:" <> op
    ImportType t _ -> "t:" <> t
    ImportClass c -> "c:" <> c

  importItemLabel = case _ of
    ImportValue v -> v
    ImportOp op -> "(" <> op <> ")"
    ImportTypeOp op -> "type (" <> op <> ")"
    ImportType t _ -> t
    ImportClass c -> "class " <> c

-- ============================================================================
-- Local declaration warnings: WildcardInferredType, ShadowedName, UnusedName
-- ============================================================================

isIgnoredBinderName :: String -> Boolean
isIgnoredBinderName name =
  case SCU.charAt 0 name of
    Just '_' -> true
    Just '$' -> true
    Nothing -> true
    _ -> false

checkDeclsWarnings :: String -> String -> Array Decl -> Array Diagnostic
checkDeclsWarnings modKey filePath decls =
  Array.concatMap goDecl decls
  where
  goDecl = case _ of
    DeclForeignImport _ _ ty -> checkTyWildcards ty
    DeclKindSig _ _ ty -> checkTyWildcards ty
    DeclTypeSig _ _ ty -> checkTyWildcards ty
    DeclData _ _ _ ctors -> Array.concatMap (\c -> Array.concatMap checkTyWildcards c.fields) ctors
    DeclNewtype _ _ _ _ ty -> checkTyWildcards ty
    DeclTypeSynonym _ _ _ ty -> checkTyWildcards ty
    DeclClass _ supers _ _ _ members ->
      Array.concatMap checkConstraintWildcards supers
        <> Array.concatMap (\m -> checkTyWildcards m.ty) members
    DeclInstance _ _ _ _ _ _ _ methods ->
      Array.concatMap goMethod methods
    DeclDerive _ _ _ _ _ _ _ ->
      []
    DeclValue _ _ params body ws ->
      checkClause scopeEmpty params body ws
    _ -> []

  goMethod :: InstanceMethodDecl -> Array Diagnostic
  goMethod m = checkClause scopeEmpty m.params m.body m.whereBinds

  checkClause :: Scope -> Array SurfaceBinder -> SurfaceExpr -> Array LetBinding -> Array Diagnostic
  checkClause sc params body ws =
    let
      Tuple sc1 wParams = bindAll sc params
    in
      wParams <> checkLetGroup sc1 ws body

  checkTyWildcards :: TypeExpr -> Array Diagnostic
  checkTyWildcards = case _ of
    TyWildcard sp ->
      [ mkWarningAt "WildcardInferredType" modKey filePath sp
          "Wildcard type definition `_` in type annotation."
      ]
    TyApp _ a b -> checkTyWildcards a <> checkTyWildcards b
    TyOp _ a _ _ b -> checkTyWildcards a <> checkTyWildcards b
    TyKinded _ a k -> checkTyWildcards a <> checkTyWildcards k
    TyArrow _ a b -> checkTyWildcards a <> checkTyWildcards b
    TyForall _ _ b -> checkTyWildcards b
    TyConstrained _ cs b -> Array.concatMap checkConstraintWildcards cs <> checkTyWildcards b
    TyRecord _ fs mTail ->
      Array.concatMap (\(Tuple _ t) -> checkTyWildcards t) fs
        <> case mTail of
          Nothing -> []
          Just tl -> checkTyWildcards tl
    TyRow _ fs mTail ->
      Array.concatMap (\(Tuple _ t) -> checkTyWildcards t) fs
        <> case mTail of
          Nothing -> []
          Just tl -> checkTyWildcards tl
    _ -> []

  checkConstraintWildcards :: ConstraintExpr -> Array Diagnostic
  checkConstraintWildcards c = Array.concatMap checkTyWildcards c.args

  bindName :: Scope -> SourceSpan -> String -> Tuple Scope (Array Diagnostic)
  bindName (Scope s) sp name =
    if isIgnoredBinderName name then
      Tuple (Scope s) []
    else if Set.member name s then
      Tuple (Scope s)
        [ mkWarningAt "ShadowedName" modKey filePath sp
            ("Name " <> name <> " was introduced in an inner scope, shadowing an existing local binding.")
        ]
    else
      Tuple (Scope (Set.insert name s)) []

  bindOne :: Scope -> SurfaceBinder -> Tuple Scope (Array Diagnostic)
  bindOne sc = case _ of
    PatWildcard _ -> Tuple sc []
    PatVar sp n -> bindName sc sp n
    PatInt _ _ -> Tuple sc []
    PatNumber _ _ -> Tuple sc []
    PatString _ _ -> Tuple sc []
    PatChar _ _ -> Tuple sc []
    PatBool _ _ -> Tuple sc []
    PatCtor _ _ _ bs -> bindAll sc bs
    PatNamed sp n b ->
      let
        Tuple sc1 w1 = bindName sc sp n
        Tuple sc2 w2 = bindOne sc1 b
      in
        Tuple sc2 (w1 <> w2)
    PatArray _ bs -> bindAll sc bs
    PatRecord _ kvs ->
      foldl
        (\(Tuple s acc) (Tuple _ b) ->
          let Tuple s' w = bindOne s b
          in Tuple s' (acc <> w)
        )
        (Tuple sc [])
        kvs
    PatOpChain _ first segs ->
      let Tuple sc1 w1 = bindOne sc first
      in
        foldl
          (\(Tuple s acc) seg ->
            let Tuple s' w = bindOne s seg.rhs
            in Tuple s' (acc <> w)
          )
          (Tuple sc1 w1)
          segs
    PatTyped _ b _ -> bindOne sc b

  bindAll :: Scope -> Array SurfaceBinder -> Tuple Scope (Array Diagnostic)
  bindAll sc bs =
    foldl
      (\(Tuple s acc) b ->
        let Tuple s' w = bindOne s b
        in Tuple s' (acc <> w)
      )
      (Tuple sc [])
      bs

  checkLetGroup :: Scope -> Array LetBinding -> SurfaceExpr -> Array Diagnostic
  checkLetGroup sc binds body =
    if Array.null binds then
      checkExpr sc body
    else
      let
        -- Mutually recursive `LetVal` names are visible across the whole group;
        -- `LetPat` bindings are introduced sequentially (as in PureScript).
        Tuple scVals wValShadows =
          foldl
            (\(Tuple s acc) b -> case b of
              LetVal lv ->
                let Tuple s' w = bindName s lv.span lv.name
                in Tuple s' (acc <> w)
              LetPat _ _ _ -> Tuple s acc
            )
            (Tuple sc [])
            binds
        Tuple scFinal wBinds =
          foldl
            (\(Tuple s acc) b -> case b of
              LetVal lv ->
                let
                  Tuple scVal wP = bindAll s lv.params
                in
                  Tuple s (acc <> wP <> checkExpr scVal lv.value)
              LetPat _ pat e ->
                let
                  wE = checkExpr s e
                  Tuple s' wP = bindOne s pat
                in
                  Tuple s' (acc <> wE <> wP)
            )
            (Tuple scVals [])
            binds
        wBody = checkExpr scFinal body
        -- Check UnusedName for LetVal bindings
        bodyRefs = freeUnqualValsExpr body
        wUnused =
          Array.concatMap
            (\b -> case b of
              LetVal lv ->
                if isIgnoredBinderName lv.name then []
                else
                  let
                    usedInBody = Set.member lv.name bodyRefs
                    usedInSiblings =
                      Array.any
                        (\other -> case other of
                          LetVal lv2 ->
                            if lv2.name == lv.name then false
                            else Set.member lv.name (freeUnqualValsExpr lv2.value)
                          LetPat _ _ e -> Set.member lv.name (freeUnqualValsExpr e)
                        )
                        binds
                  in
                    if usedInBody || usedInSiblings then []
                    else
                      [ mkWarningAt "UnusedName" modKey filePath lv.span
                          ("Local binding " <> lv.name <> " is never used.")
                      ]
              LetPat _ _ _ -> []
            )
            binds
      in
        wValShadows <> wBinds <> wBody <> wUnused

  checkExpr :: Scope -> SurfaceExpr -> Array Diagnostic
  checkExpr sc = case _ of
    ExprNegate _ e -> checkExpr sc e
    ExprArray _ xs -> Array.concatMap (checkExpr sc) xs
    ExprRecord _ kvs -> Array.concatMap (\(Tuple _ e) -> checkExpr sc e) kvs
    ExprRecordUpdate _ e kvs -> checkExpr sc e <> Array.concatMap (\(Tuple _ v) -> checkExpr sc v) kvs
    ExprAccess _ e _ -> checkExpr sc e
    ExprApp _ f x -> checkExpr sc f <> checkExpr sc x
    ExprOpChain _ first segs ->
      checkExpr sc first
        <> Array.concatMap
          (\s ->
            (case s.backtickExpr of
              Just be -> checkExpr sc be
              Nothing -> []
            )
              <> checkExpr sc s.rhs
          )
          segs
    ExprLam _ bs body ->
      let Tuple sc1 w = bindAll sc bs
      in w <> checkExpr sc1 body
    ExprLet _ bs body -> checkLetGroup sc bs body
    ExprDo _ _ stmts -> checkDoStmts sc stmts Nothing
    ExprAdo _ _ stmts body -> checkDoStmts sc stmts (Just body)
    ExprIf _ c t f -> checkExpr sc c <> checkExpr sc t <> checkExpr sc f
    ExprCase _ scs brs ->
      Array.concatMap (checkExpr sc) scs <> Array.concatMap (checkBranch sc) brs
    ExprTyped _ e _ -> checkExpr sc e
    ExprTypeApp _ e _ -> checkExpr sc e
    _ -> []

  checkBranch :: Scope -> CaseBranch -> Array Diagnostic
  checkBranch sc br =
    let
      Tuple sc1 wP = bindAll sc br.binders
      wG = Array.concatMap (\(Tuple g e) -> checkExpr sc1 g <> checkExpr sc1 e) br.guards
      wB = case br.body of
        Nothing -> []
        Just b -> checkExpr sc1 b
    in
      wP <> wG <> wB

  checkDoStmts :: Scope -> Array DoStmt -> Maybe SurfaceExpr -> Array Diagnostic
  checkDoStmts sc stmts mTail = case Array.uncons stmts of
    Nothing -> case mTail of
      Nothing -> []
      Just e -> checkExpr sc e
    Just { head: stmt, tail: rest } -> case stmt of
      DoBind _ b e ->
        let
          wE = checkExpr sc e
          Tuple sc1 wB = bindOne sc b
        in
          wE <> wB <> checkDoStmts sc1 rest mTail
      DoLet _ bs ->
        let
          Tuple scVals wS =
            foldl
              (\(Tuple s acc) b -> case b of
                LetVal lv ->
                  let Tuple s' w = bindName s lv.span lv.name
                  in Tuple s' (acc <> w)
                LetPat _ _ _ -> Tuple s acc
              )
              (Tuple sc [])
              bs
          Tuple sc1 wBs =
            foldl
              (\(Tuple s acc) b -> case b of
                LetVal lv ->
                  let Tuple scV wP = bindAll s lv.params
                  in Tuple s (acc <> wP <> checkExpr scV lv.value)
                LetPat _ pat e ->
                  let
                    wE = checkExpr s e
                    Tuple s' wP = bindOne s pat
                  in
                    Tuple s' (acc <> wE <> wP)
              )
              (Tuple scVals [])
              bs
        in
          wS <> wBs <> checkDoStmts sc1 rest mTail
      DoExpr _ e ->
        checkExpr sc e <> checkDoStmts sc rest mTail

newtype Scope = Scope (Set String)

scopeEmpty :: Scope
scopeEmpty = Scope Set.empty

-- ============================================================================
-- Collect all unqualified value/operator references inside a `SurfaceExpr`
-- (used for local `UnusedName` checks).
-- ============================================================================

freeUnqualValsExpr :: SurfaceExpr -> Set String
freeUnqualValsExpr = go Set.empty
  where
  go acc = case _ of
    ExprVar _ Nothing n -> Set.insert n acc
    ExprCtor _ Nothing n -> Set.insert n acc
    ExprNegate _ e -> go acc e
    ExprArray _ xs -> foldl go acc xs
    ExprRecord _ kvs -> foldl (\a (Tuple _ e) -> go a e) acc kvs
    ExprRecordUpdate _ e kvs -> foldl (\a (Tuple _ v) -> go a v) (go acc e) kvs
    ExprAccess _ e _ -> go acc e
    ExprApp _ f x -> go (go acc f) x
    ExprOpChain _ first segs ->
      foldl
        (\a s ->
          let
            a1 = case s.backtickExpr of
              Just be -> go a be
              Nothing -> case s.modName of
                Nothing -> Set.insert s.op a
                Just _ -> a
          in
            go a1 s.rhs
        )
        (go acc first)
        segs
    ExprLam _ _ body -> go acc body
    ExprLet _ bs body -> go (foldl goLet acc bs) body
    ExprDo _ _ stmts -> foldl goStmt acc stmts
    ExprAdo _ _ stmts body -> go (foldl goStmt acc stmts) body
    ExprIf _ c t f -> go (go (go acc c) t) f
    ExprCase _ scs brs -> foldl goBr (foldl go acc scs) brs
    ExprTyped _ e _ -> go acc e
    ExprTypeApp _ e _ -> go acc e
    _ -> acc

  goLet acc = case _ of
    LetVal lv -> go acc lv.value
    LetPat _ _ e -> go acc e

  goStmt acc = case _ of
    DoBind _ _ e -> go acc e
    DoLet _ bs -> foldl goLet acc bs
    DoExpr _ e -> go acc e

  goBr acc br =
    let acc1 = foldl (\a (Tuple g e) -> go (go a g) e) acc br.guards
    in case br.body of
      Nothing -> acc1
      Just b -> go acc1 b
