module Mu.Check.Warnings
  ( checkModuleWarnings
  , checkModuleWarningsWithPar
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
import Mu.Pure (ChunkBuf, emptyBuf, finishBuf, pushBuf)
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

isPrimMod :: ModuleName -> Boolean
isPrimMod mn = case Array.head mn of
  Just "Prim" -> true
  _ -> false

checkModuleWarnings
  :: ModuleName
  -> String
  -> SurfaceModule
  -> CoreFn.Module
  -> Map String ModuleInterface
  -> Array Diagnostic
checkModuleWarnings = checkModuleWarningsWithPar map

checkModuleWarningsWithPar
  :: (forall a b. (a -> b) -> Array a -> Array b)
  -> ModuleName
  -> String
  -> SurfaceModule
  -> CoreFn.Module
  -> Map String ModuleInterface
  -> Array Diagnostic
checkModuleWarningsWithPar parMapFn modName filePath surf coreMod depIfaces =
  let
    modKey = modKeyFast modName
    -- Single fused Surface AST pass: collects import usage refs AND local declaration warnings
    -- (WildcardInferredType, ShadowedName, UnusedName) in O(N) with zero wasted array allocations.
    surfPass = collectSurfaceAndDeclWarningsWithPar parMapFn modKey filePath surf
    surfRefs = surfPass.usage
    declWarns = surfPass.declWarns
    -- Determine ONLY the imports not already proven used by `surfRefs` so `collectCoreRefs`
    -- is completely skipped on ~95% of modules.
    Tuple needOpenMods needExplicitMods =
      unresolvedCoreImpMods surf.imports depIfaces surfRefs
    coreRefs =
      if Set.isEmpty needOpenMods && Set.isEmpty needExplicitMods then
        { mods: Set.empty, vals: Map.empty }
      else
        collectCoreRefs modName needOpenMods needExplicitMods coreMod
    importWarns = checkImports modKey filePath surf.imports depIfaces surfRefs coreRefs
  in
    if Array.null importWarns then declWarns
    else if Array.null declWarns then importWarns
    else importWarns <> declWarns

-- | Compute the minimal subset of imported modules for which `coreRefs` could possibly change
-- | the result of `checkImports` (e.g. imports used solely via resolved typeclass instances).
unresolvedCoreImpMods
  :: Array ImportDecl
  -> Map String ModuleInterface
  -> UsageAcc
  -> Tuple (Set String) (Set String)
unresolvedCoreImpMods imports depIfaces surfRefs =
  foldl step (Tuple Set.empty Set.empty) imports
  where
  step acc@(Tuple om em) imp =
    if isPrimMod imp.moduleName then acc
    else
      let
        impNameStr = modKeyFast imp.moduleName
        isReExported =
          Set.member impNameStr surfRefs.reExportMods
            || case imp.alias of
              Just al -> Set.member (modKeyFast al) surfRefs.reExportMods
              Nothing -> false
      in
        if isReExported then acc
        else case imp.items of
          Just items | not imp.hiding ->
            if explicitNeedsCore imp impNameStr items depIfaces surfRefs then
              Tuple om (setInsert impNameStr em)
            else acc
          _ ->
            case imp.alias of
              Just al ->
                if Set.member (modKeyFast al) surfRefs.qualMods then acc
                else Tuple (setInsert impNameStr om) em
              Nothing ->
                if impNameStr == "Prelude" && surfRefs.hasImplicitPrelude then acc
                else case Map.lookup impNameStr depIfaces of
                  Nothing -> acc
                  Just iface ->
                    if anyIfaceItemUsed iface surfRefs then acc
                    else Tuple (setInsert impNameStr om) em

explicitNeedsCore
  :: ImportDecl
  -> String
  -> Array ImportItem
  -> Map String ModuleInterface
  -> UsageAcc
  -> Boolean
explicitNeedsCore imp impNameStr items depIfaces surfRefs =
  let
    aliasKey = map modKeyFast imp.alias
    isValSurfUsed n = case aliasKey of
      Nothing -> Set.member n surfRefs.unqualVals
      Just al -> qSetMember al n surfRefs.qualNames
    isTypeSurfUsed n = case aliasKey of
      Nothing -> Set.member n surfRefs.unqualTypes
      Just al -> qSetMember al n surfRefs.qualNames
    mIface = Map.lookup impNameStr depIfaces
  in
    Array.any
      (\item -> case item of
        ImportValue v -> not (isValSurfUsed v)
        ImportOp op -> not (isValSurfUsed op)
        ImportType tn (Just []) ->
          not (isTypeSurfUsed tn)
            && not (Array.any isValSurfUsed (ctorsOfType mIface tn))
        ImportType _ (Just cs) ->
          Array.any (\c -> not (isValSurfUsed c)) cs
        _ -> false
      )
      items

ctorsOfType :: Maybe ModuleInterface -> String -> Array String
ctorsOfType mIface tn = case mIface of
  Nothing -> []
  Just iface ->
    case Map.lookup tn iface.typeCtors of
      Just cs -> cs
      Nothing ->
        Array.mapMaybe
          (\(Tuple cName cInfo) ->
            case cInfo.typeName of
              Qualified _ t | t == tn -> Just cName
              _ -> Nothing
          )
          (Map.toUnfoldable iface.ctors :: Array (Tuple String CtorInfo))

-- ============================================================================
-- CoreFn reference collection (only invoked for unresolved imports)
-- ============================================================================

type CoreRefs =
  { mods :: Set String
  , vals :: Map String (Set String)
  }

collectCoreRefs :: ModuleName -> Set String -> Set String -> CoreFn.Module -> CoreRefs
collectCoreRefs curMod openImpMods explicitImpMods cm =
  foldl goBind { mods: Set.empty, vals: Map.empty } cm.decls
  where
  addQual acc = case _ of
    Qualified (Just m) n ->
      if m == curMod then acc
      else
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
-- Fused single-pass Surface AST ref collection & local declaration warnings
-- ============================================================================

type SurfPassSt =
  { usage :: UsageAcc
  , warns :: ChunkBuf Diagnostic
  , found :: Set String
  }

isIgnoredBinderName :: String -> Boolean
isIgnoredBinderName name =
  case SCU.charAt 0 name of
    Just '_' -> true
    Just '$' -> true
    Nothing -> true
    _ -> false

mergeQualNames :: Map String (Set String) -> Map String (Set String) -> Map String (Set String)
mergeQualNames a b =
  foldl
    (\acc (Tuple k vs) -> case Map.lookup k acc of
      Nothing -> Map.insert k vs acc
      Just cur -> Map.insert k (Set.union cur vs) acc
    )
    a
    (Map.toUnfoldable b :: Array (Tuple String (Set String)))

mergeUsageAcc :: UsageAcc -> UsageAcc -> UsageAcc
mergeUsageAcc a b =
  { unqualVals: Set.union a.unqualVals b.unqualVals
  , unqualTypes: Set.union a.unqualTypes b.unqualTypes
  , qualMods: Set.union a.qualMods b.qualMods
  , qualNames: mergeQualNames a.qualNames b.qualNames
  , reExportMods: Set.union a.reExportMods b.reExportMods
  , hasImplicitPrelude: a.hasImplicitPrelude || b.hasImplicitPrelude
  }

chunkArray :: forall a. Int -> Array a -> Array (Array a)
chunkArray chunkSize xs =
  let
    n = Array.length xs
    go i acc =
      if i >= n then finishBuf acc
      else
        let end = if i + chunkSize > n then n else i + chunkSize
        in go end (pushBuf acc (Array.slice i end xs))
  in
    go 0 emptyBuf

collectSurfaceAndDeclWarningsWithPar
  :: (forall a b. (a -> b) -> Array a -> Array b)
  -> String
  -> String
  -> SurfaceModule
  -> { usage :: UsageAcc, declWarns :: Array Diagnostic }
collectSurfaceAndDeclWarningsWithPar parMapFn modKey filePath surf =
  let
    u0 = case surf.exports of
      Nothing -> emptyUsage
      Just exps -> foldl goExport emptyUsage exps
    nDecls = Array.length surf.decls
  in
    if nDecls < 64 then
      let
        st0 = { usage: u0, warns: emptyBuf, found: Set.empty }
        stFinal = foldl goDecl st0 surf.decls
      in
        { usage: stFinal.usage, declWarns: finishBuf stFinal.warns }
    else
      let
        chunkSize =
          let c = (nDecls + 7) / 8
          in if c < 8 then 8 else c
        chunks = chunkArray chunkSize surf.decls
        chunkResults =
          parMapFn
            (\chunk ->
              let stC = foldl goDecl { usage: emptyUsage, warns: emptyBuf, found: Set.empty } chunk
              in { usage: stC.usage, declWarns: finishBuf stC.warns }
            )
            chunks
        usageFinal = foldl (\u r -> mergeUsageAcc u r.usage) u0 chunkResults
        warnsFinal = Array.concatMap (\r -> r.declWarns) chunkResults
      in
        { usage: usageFinal, declWarns: warnsFinal }
  where
  useValU :: Maybe ModuleName -> String -> UsageAcc -> UsageAcc
  useValU mMod name u = case mMod of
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

  useValSt :: Maybe ModuleName -> String -> SurfPassSt -> SurfPassSt
  useValSt mMod name st = case mMod of
    Nothing ->
      if Set.member name st.usage.unqualVals then st
      else st { usage = st.usage { unqualVals = Set.insert name st.usage.unqualVals } }
    Just m ->
      let
        mk = modKeyFast m
        u = st.usage
        needMod = not (Set.member mk u.qualMods)
        needName = not (qSetMember mk name u.qualNames)
      in
        if not needMod && not needName then st
        else
          st
            { usage =
                u
                  { qualMods = if needMod then Set.insert mk u.qualMods else u.qualMods
                  , qualNames = if needName then qSetInsert mk name u.qualNames else u.qualNames
                  }
            }

  useExprValSt :: Set String -> Set String -> Maybe ModuleName -> String -> SurfPassSt -> SurfPassSt
  useExprValSt watched selfStack mMod name st = case mMod of
    Nothing ->
      let
        u = st.usage
        needU = not (Set.member name u.unqualVals)
        needF =
          not (Set.isEmpty watched)
            && Set.member name watched
            && not (Set.member name selfStack)
            && not (Set.member name st.found)
      in
        if not needU && not needF then st
        else
          { usage: if needU then u { unqualVals = Set.insert name u.unqualVals } else u
          , warns: st.warns
          , found: if needF then Set.insert name st.found else st.found
          }
    Just m ->
      let
        mk = modKeyFast m
        u = st.usage
        needMod = not (Set.member mk u.qualMods)
        needName = not (qSetMember mk name u.qualNames)
      in
        if not needMod && not needName then st
        else
          st
            { usage =
                u
                  { qualMods = if needMod then Set.insert mk u.qualMods else u.qualMods
                  , qualNames = if needName then qSetInsert mk name u.qualNames else u.qualNames
                  }
            }

  useTypeSt :: Maybe ModuleName -> String -> SurfPassSt -> SurfPassSt
  useTypeSt mMod name st = case mMod of
    Nothing ->
      if Set.member name st.usage.unqualTypes then st
      else st { usage = st.usage { unqualTypes = Set.insert name st.usage.unqualTypes } }
    Just m ->
      let
        mk = modKeyFast m
        u = st.usage
        needMod = not (Set.member mk u.qualMods)
        needName = not (qSetMember mk name u.qualNames)
      in
        if not needMod && not needName then st
        else
          st
            { usage =
                u
                  { qualMods = if needMod then Set.insert mk u.qualMods else u.qualMods
                  , qualNames = if needName then qSetInsert mk name u.qualNames else u.qualNames
                  }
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

  goDecl :: SurfPassSt -> Decl -> SurfPassSt
  goDecl st = case _ of
    DeclForeignImport _ _ ty -> goTy true st ty
    DeclForeignData _ _ kindTy -> goTy false st kindTy
    DeclKindSig _ _ ty -> goTy true st ty
    DeclData _ _ _ ctors -> foldl (\a c -> foldl (goTy true) a c.fields) st ctors
    DeclNewtype _ _ _ _ ty -> goTy true st ty
    DeclTypeSynonym _ _ _ ty -> goTy true st ty
    DeclClass _ supers _ _ _ members ->
      let st1 = foldl (goConstraint true) st supers
      in foldl (\a m -> goTy true a m.ty) st1 members
    DeclInstance _ _ _ cs mMod clsName args methods ->
      let
        st1 = useTypeSt mMod clsName (foldl (goConstraint false) st cs)
        st2 = foldl (goTy false) st1 args
      in
        foldl goMethod st2 methods
    DeclDerive _ _ _ _ cs mMod clsName args ->
      let
        st1 = useTypeSt mMod clsName (foldl (goConstraint false) st cs)
        st2 = st1 { usage = st1.usage { hasImplicitPrelude = true } }
      in
        foldl (goTy false) st2 args
    DeclFixity _ isType _ _ mMod target _ ->
      if isType then useTypeSt mMod target st else useValSt mMod target st
    DeclTypeSig _ _ ty -> goTy true st ty
    DeclValue _ _ params body ws ->
      checkClause st params body ws

  goMethod :: SurfPassSt -> InstanceMethodDecl -> SurfPassSt
  goMethod st m = checkClause st m.params m.body m.whereBinds

  checkClause :: SurfPassSt -> Array SurfaceBinder -> SurfaceExpr -> Array LetBinding -> SurfPassSt
  checkClause st params body ws =
    let
      Tuple sc1 st1 = bindAll Set.empty st params
    in
      checkLetGroup sc1 Set.empty Set.empty st1 ws body

  goConstraint :: Boolean -> SurfPassSt -> ConstraintExpr -> SurfPassSt
  goConstraint checkWild st c =
    foldl (goTy checkWild) (useTypeSt c.classMod c.className st) c.args

  goTy :: Boolean -> SurfPassSt -> TypeExpr -> SurfPassSt
  goTy checkWild st = case _ of
    TyCon _ mMod n -> useTypeSt mMod n st
    TyVar _ _ -> st
    TyString _ _ -> st
    TyInt _ _ -> st
    TyWildcard sp ->
      if checkWild then
        st
          { warns = pushBuf st.warns
              (mkWarningAt "WildcardInferredType" modKey filePath sp
                "Wildcard type definition `_` in type annotation.")
          }
      else st
    TyApp _ a b -> goTy checkWild (goTy checkWild st a) b
    TyOp _ a mMod op b -> goTy checkWild (goTy checkWild (useTypeSt mMod op st) a) b
    TyKinded _ a k -> goTy checkWild (goTy checkWild st a) k
    TyArrow _ a b -> goTy checkWild (goTy checkWild st a) b
    TyForall _ _ b -> goTy checkWild st b
    TyConstrained _ cs b -> goTy checkWild (foldl (goConstraint checkWild) st cs) b
    TyRecord _ fs mTail ->
      let st1 = foldl (\a (Tuple _ t) -> goTy checkWild a t) st fs
      in case mTail of
        Nothing -> st1
        Just tl -> goTy checkWild st1 tl
    TyRow _ fs mTail ->
      let st1 = foldl (\a (Tuple _ t) -> goTy checkWild a t) st fs
      in case mTail of
        Nothing -> st1
        Just tl -> goTy checkWild st1 tl

  bindName :: Set String -> SurfPassSt -> SourceSpan -> String -> Tuple (Set String) SurfPassSt
  bindName sc st sp name =
    if isIgnoredBinderName name then
      Tuple sc st
    else if Set.member name sc then
      Tuple sc
        (st
          { warns = pushBuf st.warns
              (mkWarningAt "ShadowedName" modKey filePath sp
                ("Name " <> name <> " was introduced in an inner scope, shadowing an existing local binding."))
          })
    else
      Tuple (Set.insert name sc) st

  -- Walks binders once for BOTH `useVal` (PatCtor/PatOpChain) / `goTy` (PatTyped) AND `ShadowedName`.
  bindOne :: Set String -> SurfPassSt -> SurfaceBinder -> Tuple (Set String) SurfPassSt
  bindOne sc st = case _ of
    PatWildcard _ -> Tuple sc st
    PatVar sp n -> bindName sc st sp n
    PatInt _ _ -> Tuple sc st
    PatNumber _ _ -> Tuple sc st
    PatString _ _ -> Tuple sc st
    PatChar _ _ -> Tuple sc st
    PatBool _ _ -> Tuple sc st
    PatCtor _ mMod n bs -> bindAll sc (useValSt mMod n st) bs
    PatNamed sp n b ->
      let
        Tuple sc1 st1 = bindName sc st sp n
      in
        bindOne sc1 st1 b
    PatArray _ bs -> bindAll sc st bs
    PatRecord _ kvs ->
      foldl (\(Tuple s a) (Tuple _ b) -> bindOne s a b) (Tuple sc st) kvs
    PatOpChain _ first segs ->
      let Tuple sc1 st1 = bindOne sc st first
      in
        foldl
          (\(Tuple s a) seg -> bindOne s (useValSt seg.modName seg.op a) seg.rhs)
          (Tuple sc1 st1)
          segs
    PatTyped _ b ty ->
      let Tuple sc1 st1 = bindOne sc st b
      in Tuple sc1 (goTy false st1 ty)

  bindAll :: Set String -> SurfPassSt -> Array SurfaceBinder -> Tuple (Set String) SurfPassSt
  bindAll sc st bs =
    foldl (\(Tuple s a) b -> bindOne s a b) (Tuple sc st) bs

  checkLetGroup
    :: Set String
    -> Set String
    -> Set String
    -> SurfPassSt
    -> Array LetBinding
    -> SurfaceExpr
    -> SurfPassSt
  checkLetGroup sc watched selfStack st binds body =
    if Array.null binds then
      goExpr sc watched selfStack st body
    else
      let
        -- Collect candidate non-ignored LetVal names & check for outer/duplicate collisions
        candInfo =
          foldl
            (\acc b -> case b of
              LetVal lv ->
                if isIgnoredBinderName lv.name then acc
                else if Set.member lv.name watched || Set.member lv.name acc.cands then
                  { cands: acc.cands, hasCollision: true, hasAny: true }
                else
                  { cands: Set.insert lv.name acc.cands, hasCollision: acc.hasCollision, hasAny: true }
              LetPat _ _ _ -> acc
            )
            { cands: Set.empty, hasCollision: false, hasAny: false }
            binds

        -- Bind LetVal names into scope (mutually recursive) and emit ShadowedName
        Tuple scVals st1 =
          foldl
            (\(Tuple s a) b -> case b of
              LetVal lv -> bindName s a lv.span lv.name
              LetPat _ _ _ -> Tuple s a
            )
            (Tuple sc st)
            binds

        useFastUnused = candInfo.hasAny && not candInfo.hasCollision
        watched1 = if useFastUnused then Set.union watched candInfo.cands else watched

        -- Visit all binding RHSs (also recording LetVal.sig types for usage refs)
        Tuple scFinal st2 =
          foldl
            (\(Tuple s a) b -> case b of
              LetVal lv ->
                let
                  aSig = case lv.sig of
                    Nothing -> a
                    Just ty -> goTy false a ty
                  Tuple scVal aP = bindAll s aSig lv.params
                  self1 =
                    if useFastUnused && not (isIgnoredBinderName lv.name) then
                      Set.insert lv.name selfStack
                    else selfStack
                  aV = goExpr scVal watched1 self1 aP lv.value
                in
                  Tuple s aV
              LetPat _ pat e ->
                let
                  aE = goExpr s watched1 selfStack a e
                in
                  bindOne s aE pat
            )
            (Tuple scVals st1)
            binds

        st3 = goExpr scFinal watched1 selfStack st2 body
      in
        if not candInfo.hasAny then
          st3
        else if useFastUnused then
          let
            warnsFinal =
              foldl
                (\ws b -> case b of
                  LetVal lv ->
                    if isIgnoredBinderName lv.name || Set.member lv.name st3.found then ws
                    else
                      pushBuf ws
                        (mkWarningAt "UnusedName" modKey filePath lv.span
                          ("Local binding " <> lv.name <> " is never used."))
                  LetPat _ _ _ -> ws
                )
                st3.warns
                binds
          in
            st3 { warns = warnsFinal }
        else
          -- Exact fallback for a LetVal shadowing an outer/sibling LetVal (O(N) precomputed refs)
          let
            bodyRefs = freeUnqualValsExpr body
            bindRefs =
              map
                (\other -> case other of
                  LetVal lv2 -> Tuple (Just lv2.name) (freeUnqualValsExpr lv2.value)
                  LetPat _ _ e -> Tuple Nothing (freeUnqualValsExpr e)
                )
                binds
            warnsFinal =
              foldl
                (\ws b -> case b of
                  LetVal lv ->
                    if isIgnoredBinderName lv.name || Set.member lv.name bodyRefs then ws
                    else
                      let
                        usedInSiblings =
                          Array.any
                            (\(Tuple mOther refs) -> case mOther of
                              Just otherName | otherName == lv.name -> false
                              _ -> Set.member lv.name refs
                            )
                            bindRefs
                      in
                        if usedInSiblings then ws
                        else
                          pushBuf ws
                            (mkWarningAt "UnusedName" modKey filePath lv.span
                              ("Local binding " <> lv.name <> " is never used."))
                  LetPat _ _ _ -> ws
                )
                st3.warns
                binds
          in
            st3 { warns = warnsFinal }

  markImplicitPrelude :: SurfPassSt -> SurfPassSt
  markImplicitPrelude st =
    if st.usage.hasImplicitPrelude then st
    else st { usage = st.usage { hasImplicitPrelude = true } }

  goExpr :: Set String -> Set String -> Set String -> SurfPassSt -> SurfaceExpr -> SurfPassSt
  goExpr sc watched selfStack st = case _ of
    ExprInt _ n ->
      if n < 0 then useValSt Nothing "negate" (markImplicitPrelude st)
      else st
    ExprNumber _ x ->
      if x < 0.0 || (x == 0.0 && (1.0 / x) < 0.0) then useValSt Nothing "negate" (markImplicitPrelude st)
      else st
    ExprString _ _ -> st
    ExprChar _ _ -> st
    ExprBool _ _ -> st
    ExprWildcard _ -> st
    ExprNegate _ e ->
      goExpr sc watched selfStack (useValSt Nothing "negate" (markImplicitPrelude st)) e
    ExprArray _ xs -> foldl (goExpr sc watched selfStack) st xs
    ExprRecord _ kvs -> foldl (\a (Tuple _ e) -> goExpr sc watched selfStack a e) st kvs
    ExprRecordUpdate _ e kvs ->
      foldl (\a (Tuple _ v) -> goExpr sc watched selfStack a v) (goExpr sc watched selfStack st e) kvs
    ExprAccess _ e _ -> goExpr sc watched selfStack st e
    ExprVar _ mMod n -> useExprValSt watched selfStack mMod n st
    ExprCtor _ mMod n -> useExprValSt watched selfStack mMod n st
    ExprApp _ f x -> goExpr sc watched selfStack (goExpr sc watched selfStack st f) x
    ExprOpChain _ first segs ->
      foldl
        (\a s ->
          let
            a1 = case s.backtickExpr of
              Just be -> goExpr sc watched selfStack a be
              Nothing -> useExprValSt watched selfStack s.modName s.op a
          in
            goExpr sc watched selfStack a1 s.rhs
        )
        (goExpr sc watched selfStack st first)
        segs
    ExprLam _ bs body ->
      let Tuple sc1 st1 = bindAll sc st bs
      in goExpr sc1 watched selfStack st1 body
    ExprLet _ bs body -> checkLetGroup sc watched selfStack st bs body
    ExprDo _ mMod stmts ->
      let
        st1 = case mMod of
          Nothing -> markImplicitPrelude st
          Just m ->
            let mk = modKeyFast m
            in if Set.member mk st.usage.qualMods then st
               else st { usage = st.usage { qualMods = Set.insert mk st.usage.qualMods } }
      in
        goDoStmts sc watched selfStack st1 mMod true stmts Nothing
    ExprAdo _ mMod stmts body ->
      let
        u1 = case mMod of
          Nothing -> st.usage { hasImplicitPrelude = true }
          Just m -> st.usage { qualMods = setInsert (modKeyFast m) st.usage.qualMods }
        nBinds =
          foldl
            (\acc s -> case s of
              DoLet _ _ -> acc
              _ -> acc + 1
            )
            0
            stmts
        u2 =
          if nBinds == 0 then useValU mMod "pure" u1
          else if nBinds == 1 then useValU mMod "map" u1
          else useValU mMod "apply" (useValU mMod "map" u1)
      in
        goDoStmts sc watched selfStack (st { usage = u2 }) mMod false stmts (Just body)
    ExprIf _ c t f ->
      goExpr sc watched selfStack (goExpr sc watched selfStack (goExpr sc watched selfStack st c) t) f
    ExprCase _ scs brs ->
      foldl (goBranch sc watched selfStack) (foldl (goExpr sc watched selfStack) st scs) brs
    ExprTyped _ e ty -> goTy false (goExpr sc watched selfStack st e) ty
    ExprTypeApp _ e ty -> goTy false (goExpr sc watched selfStack st e) ty

  goBranch :: Set String -> Set String -> Set String -> SurfPassSt -> CaseBranch -> SurfPassSt
  goBranch sc watched selfStack st br =
    let
      Tuple sc1 st1 = bindAll sc st br.binders
      st2 = foldl (\a (Tuple g e) -> goExpr sc1 watched selfStack (goExpr sc1 watched selfStack a g) e) st1 br.guards
    in
      case br.body of
        Nothing -> st2
        Just b -> goExpr sc1 watched selfStack st2 b

  goDoStmts
    :: Set String
    -> Set String
    -> Set String
    -> SurfPassSt
    -> Maybe ModuleName
    -> Boolean
    -> Array DoStmt
    -> Maybe SurfaceExpr
    -> SurfPassSt
  goDoStmts sc0 watched selfStack st0 mMod isDo stmts mTail =
    let
      n = Array.length stmts
      Tuple scEnd stEnd = goIdx sc0 st0 0 n
    in
      case mTail of
        Nothing -> stEnd
        Just e -> goExpr scEnd watched selfStack stEnd e
    where
    goIdx sc st i n =
      case Array.index stmts i of
        Nothing -> Tuple sc st
        Just stmt ->
          let isInit = isDo && i + 1 < n
          in
            case stmt of
              DoBind _ b e ->
                let
                  stU = if isInit then useValSt mMod "bind" st else st
                  stE = goExpr sc watched selfStack stU e
                  Tuple sc1 stB = bindOne sc stE b
                in
                  goIdx sc1 stB (i + 1) n
              DoLet _ bs ->
                let
                  Tuple scVals st1 =
                    foldl
                      (\(Tuple s a) b -> case b of
                        LetVal lv -> bindName s a lv.span lv.name
                        LetPat _ _ _ -> Tuple s a
                      )
                      (Tuple sc st)
                      bs
                  Tuple sc1 st2 =
                    foldl
                      (\(Tuple s a) b -> case b of
                        LetVal lv ->
                          let
                            aSig = case lv.sig of
                              Nothing -> a
                              Just ty -> goTy false a ty
                            Tuple scV aP = bindAll s aSig lv.params
                          in
                            Tuple s (goExpr scV watched selfStack aP lv.value)
                        LetPat _ pat e ->
                          let aE = goExpr s watched selfStack a e
                          in bindOne s aE pat
                      )
                      (Tuple scVals st1)
                      bs
                in
                  goIdx sc1 st2 (i + 1) n
              DoExpr _ e ->
                let
                  stU = if isInit then useValSt mMod "discard" st else st
                  stE = goExpr sc watched selfStack stU e
                in
                  goIdx sc stE (i + 1) n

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
  finishBuf (foldl step { seenOpen: Set.empty, warns: emptyBuf } imports).warns
  where
  step acc imp =
    let
      impNameStr = modKeyFast imp.moduleName
      isOpen = case imp.items of
        Nothing -> true
        Just _ -> imp.hiding
      openKey = impNameStr <> "\x00" <> case imp.alias of
        Nothing -> ""
        Just al -> modKeyFast al
      Tuple seenOpen' warns1 =
        if isOpen then
          if Set.member openKey acc.seenOpen then
            Tuple acc.seenOpen
              (pushBuf acc.warns
                (mkWarningAt "DuplicateImport" modKey filePath imp.span
                  ("Duplicate import of module " <> impNameStr <> ".")))
          else
            Tuple (Set.insert openKey acc.seenOpen) acc.warns
        else
          Tuple acc.seenOpen acc.warns
      warns2 =
        if isPrimMod imp.moduleName then warns1
        else checkOneImport modKey filePath imp impNameStr depIfaces surfRefs coreRefs warns1
    in
      { seenOpen: seenOpen'
      , warns: warns2
      }

checkOneImport
  :: String
  -> String
  -> ImportDecl
  -> String
  -> Map String ModuleInterface
  -> UsageAcc
  -> CoreRefs
  -> ChunkBuf Diagnostic
  -> ChunkBuf Diagnostic
checkOneImport modKey filePath imp impNameStr depIfaces surfRefs coreRefs warns =
  let
    isReExported =
      Set.member impNameStr surfRefs.reExportMods
        || case imp.alias of
          Just al -> Set.member (modKeyFast al) surfRefs.reExportMods
          Nothing -> false
  in
    if isReExported then warns
    else
      case imp.items of
        Just items | not imp.hiding ->
          checkExplicitList modKey filePath imp impNameStr items depIfaces surfRefs coreRefs warns
        _ ->
          -- Open or hiding import
          case imp.alias of
            Just al ->
              if Set.member (modKeyFast al) surfRefs.qualMods || Set.member impNameStr coreRefs.mods then
                warns
              else
                pushBuf warns
                  (mkWarningAt "UnusedImport" modKey filePath imp.span
                    ("The import of module " <> impNameStr <> " is redundant."))
            Nothing ->
              if impNameStr == "Prelude" && surfRefs.hasImplicitPrelude then
                warns
              else if Set.member impNameStr coreRefs.mods then
                warns
              else
                case Map.lookup impNameStr depIfaces of
                  Nothing -> warns
                  Just iface ->
                    if anyIfaceItemUsed iface surfRefs then
                      warns
                    else
                      pushBuf warns
                        (mkWarningAt "UnusedImport" modKey filePath imp.span
                          ("The import of module " <> impNameStr <> " is redundant."))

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
    Map.size m > 0 && not (Set.isEmpty s)
      && Array.any (\(Tuple k _) -> Set.member k s) (Map.toUnfoldable m :: Array (Tuple String v))

checkExplicitList
  :: String
  -> String
  -> ImportDecl
  -> String
  -> Array ImportItem
  -> Map String ModuleInterface
  -> UsageAcc
  -> CoreRefs
  -> ChunkBuf Diagnostic
  -> ChunkBuf Diagnostic
checkExplicitList modKey filePath imp impNameStr items depIfaces surfRefs coreRefs warns0 =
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
    res =
      foldl
        (\acc item ->
          let
            k = importItemKey item
            warns1 =
              if Set.member k acc.seen then
                pushBuf acc.warns
                  (mkWarningAt "DuplicateSelectiveImport" modKey filePath imp.span
                    ("Duplicate import of " <> importItemLabel item <> " from " <> impNameStr <> "."))
              else acc.warns
            seen' = Set.insert k acc.seen
            warns2 = case item of
              ImportValue v ->
                if isValUsed v then warns1
                else
                  pushBuf warns1
                    (mkWarningAt "UnusedExplicitImport" modKey filePath imp.span
                      ("The import of value " <> v <> " from module " <> impNameStr <> " is redundant."))
              ImportOp op ->
                if isValUsed op then warns1
                else
                  pushBuf warns1
                    (mkWarningAt "UnusedExplicitImport" modKey filePath imp.span
                      ("The import of operator (" <> op <> ") from module " <> impNameStr <> " is redundant."))
              ImportTypeOp op ->
                if isTypeUsed op then warns1
                else
                  pushBuf warns1
                    (mkWarningAt "UnusedExplicitImport" modKey filePath imp.span
                      ("The import of type operator (" <> op <> ") from module " <> impNameStr <> " is redundant."))
              ImportClass c ->
                if isTypeUsed c then warns1
                else
                  pushBuf warns1
                    (mkWarningAt "UnusedExplicitImport" modKey filePath imp.span
                      ("The import of class " <> c <> " from module " <> impNameStr <> " is redundant."))
              ImportType tn Nothing ->
                if isTypeUsed tn then warns1
                else
                  pushBuf warns1
                    (mkWarningAt "UnusedExplicitImport" modKey filePath imp.span
                      ("The import of type " <> tn <> " from module " <> impNameStr <> " is redundant."))
              ImportType tn (Just []) ->
                if isTypeUsed tn || Array.any isValUsed (ctorsOfType mIface tn) then warns1
                else
                  pushBuf warns1
                    (mkWarningAt "UnusedExplicitImport" modKey filePath imp.span
                      ("The import of type " <> tn <> "(..) from module " <> impNameStr <> " is redundant."))
              ImportType tn (Just cs) ->
                let
                  tUsed = isTypeUsed tn
                  unusedCs = Array.filter (\c -> not (isValUsed c)) cs
                in
                  if not tUsed && Array.length unusedCs == Array.length cs then
                    pushBuf warns1
                      (mkWarningAt "UnusedExplicitImport" modKey filePath imp.span
                        ("The import of type " <> tn <> " from module " <> impNameStr <> " is redundant."))
                  else
                    foldl
                      (\ws c ->
                        pushBuf ws
                          (mkWarningAt "UnusedDctorExplicitImport" modKey filePath imp.span
                            ("The import of data constructor " <> c <> " of type " <> tn <> " from module " <> impNameStr <> " is redundant."))
                      )
                      warns1
                      unusedCs
          in
            { seen: seen', warns: warns2 }
        )
        { seen: Set.empty, warns: warns0 }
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
-- Fallback unqualified reference collector (only used on shadowed LetVal)
-- ============================================================================

freeUnqualValsExpr :: SurfaceExpr -> Set String
freeUnqualValsExpr = go Set.empty
  where
  go acc = case _ of
    ExprVar _ Nothing n -> setInsert n acc
    ExprCtor _ Nothing n -> setInsert n acc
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
                Nothing -> setInsert s.op a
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
