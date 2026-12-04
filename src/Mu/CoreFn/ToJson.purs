module Mu.CoreFn.ToJson
  ( moduleToJson
  , escapeJsonString
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl)
import Data.Maybe (Maybe(..))
import Data.String.CodeUnits as CU
import Data.Tuple (Tuple(..))
import Mu.CoreFn.Types (Ann, Bind(..), Binder(..), CaseAlternative(..), ClassDecl, ConstructorType(..), CoreFnType(..), DataConstructor, DataDecl, Expr(..), Literal(..), Meta(..), Module, ModuleName, Qualified(..), SourceSpan)
import Mu.FFI.Host as Host

-- | Intern a CoreFnType bottom-up using a per-module Go-backed TypeTableBuf
-- | (O(1) pointer memoization + O(1) canonical JSON string deduplication).
internType :: Host.TypeTableBuf -> CoreFnType -> Int
internType tb ty = case ty of
  CFInt -> Host.ttIntern tb ty "{\"type\":\"Int\"}"
  CFNumber -> Host.ttIntern tb ty "{\"type\":\"Number\"}"
  CFString -> Host.ttIntern tb ty "{\"type\":\"String\"}"
  CFBoolean -> Host.ttIntern tb ty "{\"type\":\"Boolean\"}"
  CFChar -> Host.ttIntern tb ty "{\"type\":\"Char\"}"
  CFUnit -> Host.ttIntern tb ty "{\"type\":\"Unit\"}"
  CFAny -> Host.ttIntern tb ty "{\"type\":\"Any\"}"
  CFTypeLevelString s ->
    Host.ttIntern tb ty ("{\"type\":\"TypeLevelString\",\"value\":" <> jsonString s <> "}")
  CFTypeVar name ->
    Host.ttIntern tb ty ("{\"type\":\"TypeVar\",\"name\":" <> jsonString name <> "}")
  _ ->
    let cached = Host.ttLookupPtr tb ty
    in
      if cached >= 0 then cached
      else internCompound tb ty

internCompound :: Host.TypeTableBuf -> CoreFnType -> Int
internCompound tb ty = case ty of
  CFArray elemTy ->
    let eid = internType tb elemTy
    in Host.ttIntern tb ty ("{\"type\":\"Array\",\"element\":" <> show eid <> "}")
  CFAdt fqn args ->
    let argIds = map (internType tb) args
    in Host.ttIntern tb ty ("{\"type\":\"Adt\",\"fqn\":" <> jsonStringArray fqn <> ",\"args\":" <> jsonIntArray argIds <> "}")
  CFTypeApp ctor args ->
    let
      cid = internType tb ctor
      argIds = map (internType tb) args
    in
      Host.ttIntern tb ty ("{\"type\":\"TypeApp\",\"constructor\":" <> show cid <> ",\"args\":" <> jsonIntArray argIds <> "}")
  CFFunc args ret ->
    let
      argIds = map (internType tb) args
      retId = internType tb ret
    in
      Host.ttIntern tb ty ("{\"type\":\"Func\",\"args\":" <> jsonIntArray argIds <> ",\"ret\":" <> show retId <> "}")
  CFRow fields mTail ->
    let
      fieldsJson = map (\(Tuple label fty) -> "{\"label\":" <> jsonString label <> ",\"type\":" <> show (internType tb fty) <> "}") fields
      tailJson = case mTail of
        Nothing -> "null"
        Just t -> show (internType tb t)
    in
      Host.ttIntern tb ty ("{\"type\":\"Row\",\"fields\":" <> jsonRawArray fieldsJson <> ",\"tail\":" <> tailJson <> "}")
  CFRecord row ->
    let rid = internType tb row
    in Host.ttIntern tb ty ("{\"type\":\"Record\",\"row\":" <> show rid <> "}")
  CFForAll vars body ->
    let bid = internType tb body
    in Host.ttIntern tb ty ("{\"type\":\"ForAll\",\"vars\":" <> jsonStringArray vars <> ",\"body\":" <> show bid <> "}")
  CFConstrainedType constraints body ->
    let
      csJson = map (constraintToJson tb) constraints
      bid = internType tb body
    in
      Host.ttIntern tb ty ("{\"type\":\"ConstrainedType\",\"constraints\":" <> jsonRawArray csJson <> ",\"body\":" <> show bid <> "}")
  _ -> internType tb ty

-- | Deterministically pre-intern all CoreFnTypes in canonical traversal order
-- | via data-dependent `ttSeq` threading, ensuring bit-for-bit identical
-- | `typeTable` indices regardless of backend/optimizer evaluation order.
preInternModule :: Host.TypeTableBuf -> Module -> Host.TypeTableBuf
preInternModule tb0 mod =
  let
    tb1 = foldl preInternBind tb0 mod.decls
    tb2 = foldl (\tb (Tuple ann _) -> preInternAnn tb ann) tb1 mod.foreigns
    tb3 = foldl preInternDataDecl tb2 mod.dataDecls
    tb4 = foldl preInternClassDecl tb3 mod.classDecls
  in
    tb4

preInternAnn :: Host.TypeTableBuf -> Ann -> Host.TypeTableBuf
preInternAnn tb ann = case ann.typ of
  Nothing -> tb
  Just ty -> Host.ttSeq tb (internType tb ty)

preInternBind :: Host.TypeTableBuf -> Bind -> Host.TypeTableBuf
preInternBind tb = case _ of
  NonRec ann _ expr -> preInternExpr (preInternAnn tb ann) expr
  Rec binds -> foldl (\t b -> preInternExpr (preInternAnn t b.ann) b.expr) tb binds

preInternExpr :: Host.TypeTableBuf -> Expr -> Host.TypeTableBuf
preInternExpr tb0 = case _ of
  Var ann _ -> preInternAnn tb0 ann
  Literal ann lit ->
    let tb1 = preInternAnn tb0 ann
    in case lit of
      ArrayLiteral xs -> foldl preInternExpr tb1 xs
      ObjectLiteral fs -> foldl (\t (Tuple _ e) -> preInternExpr t e) tb1 fs
      _ -> tb1
  Constructor ann _ _ _ -> preInternAnn tb0 ann
  Accessor ann _ e -> preInternExpr (preInternAnn tb0 ann) e
  ObjectUpdate ann e _ updates ->
    let
      tb1 = preInternAnn tb0 ann
      tb2 = preInternExpr tb1 e
    in
      foldl (\t (Tuple _ v) -> preInternExpr t v) tb2 updates
  Abs ann _ body -> preInternExpr (preInternAnn tb0 ann) body
  App ann fn arg ->
    let
      tb1 = preInternAnn tb0 ann
      tb2 = preInternExpr tb1 fn
    in
      preInternExpr tb2 arg
  TypeApp ann e ty ->
    let
      tb1 = preInternAnn tb0 ann
      tb2 = preInternExpr tb1 e
    in
      Host.ttSeq tb2 (internType tb2 ty)
  Case ann exprs alts ->
    let
      tb1 = preInternAnn tb0 ann
      tb2 = foldl preInternExpr tb1 exprs
    in
      foldl preInternCaseAlt tb2 alts
  Let ann binds body ->
    let
      tb1 = preInternAnn tb0 ann
      tb2 = foldl preInternBind tb1 binds
    in
      preInternExpr tb2 body

preInternCaseAlt :: Host.TypeTableBuf -> CaseAlternative -> Host.TypeTableBuf
preInternCaseAlt tb0 (CaseAlternative binders res) =
  let
    tb1 = foldl preInternBinder tb0 binders
  in
    case res of
      Left gs -> foldl (\t (Tuple g e) -> preInternExpr (preInternExpr t g) e) tb1 gs
      Right e -> preInternExpr tb1 e

preInternBinder :: Host.TypeTableBuf -> Binder -> Host.TypeTableBuf
preInternBinder tb0 = case _ of
  NullBinder ann -> preInternAnn tb0 ann
  VarBinder ann _ -> preInternAnn tb0 ann
  NamedBinder ann _ b -> preInternBinder (preInternAnn tb0 ann) b
  ConstructorBinder ann _ _ bs -> foldl preInternBinder (preInternAnn tb0 ann) bs
  LiteralBinder ann lit ->
    let tb1 = preInternAnn tb0 ann
    in case lit of
      ArrayLiteral bs -> foldl preInternBinder tb1 bs
      ObjectLiteral fs -> foldl (\t (Tuple _ b) -> preInternBinder t b) tb1 fs
      _ -> tb1

preInternDataDecl :: Host.TypeTableBuf -> DataDecl -> Host.TypeTableBuf
preInternDataDecl tb0 dd =
  foldl (\t c -> foldl (\t' fty -> Host.ttSeq t' (internType t' fty)) t c.fields) tb0 dd.constructors

preInternClassDecl :: Host.TypeTableBuf -> ClassDecl -> Host.TypeTableBuf
preInternClassDecl tb0 cd =
  let
    tb1 = foldl (\t (Tuple _ args) -> foldl (\t' a -> Host.ttSeq t' (internType t' a)) t args) tb0 cd.superclasses
  in
    foldl (\t (Tuple _ mty) -> Host.ttSeq t (internType t mty)) tb1 cd.methods

-- | Serialize a full typed CoreFn module (`tcorefn`) into JSON.
moduleToJson :: Module -> String
moduleToJson mod =
  let
    tb = preInternModule (Host.newTypeTable 64) mod
    declsJson = map (bindToJson tb) mod.decls
    foreignAnnsJson = map (foreignAnnToJson tb) mod.foreigns
    importsJson = map (importToJson tb) mod.imports
    dataDeclsJson = map (dataDeclToJson tb) mod.dataDecls
    classDeclsJson = map (classDeclToJson tb) mod.classDecls
    foreignNames = map (\(Tuple _ name) -> jsonString name) mod.foreigns
    reExportsEntries =
      map
        (\(Tuple mn idents) ->
          jsonString (Host.joinStrings "." mn) <> ":" <> jsonStringArray idents
        )
        mod.reExports
    -- Evaluate all section JSONs before finalizing typeTable so all types are interned first!
    bodyPrefix =
      "{\"builtWith\":" <> jsonString mod.builtWith
        <> ",\"classDecls\":" <> jsonRawArray classDeclsJson
        <> ",\"comments\":[]"
        <> ",\"dataDecls\":" <> jsonRawArray dataDeclsJson
        <> ",\"decls\":" <> jsonRawArray declsJson
        <> ",\"exports\":" <> jsonStringArray mod.exports
        <> ",\"foreign\":" <> jsonRawArray foreignNames
        <> ",\"foreignAnnotations\":{" <> Host.joinStrings "," foreignAnnsJson <> "}"
        <> ",\"imports\":" <> jsonRawArray importsJson
        <> ",\"moduleName\":" <> jsonStringArray mod.moduleName
        <> ",\"modulePath\":" <> jsonString mod.modulePath
        <> ",\"reExports\":{" <> Host.joinStrings "," reExportsEntries <> "}"
        <> ",\"sourceSpan\":" <> sourceSpanToJson mod.sourceSpan
        <> ",\"typeTable\":"
  in
    bodyPrefix <> Host.ttEntriesJson tb <> "}"

foreignAnnToJson :: Host.TypeTableBuf -> Tuple Ann String -> String
foreignAnnToJson tb (Tuple ann ident) =
  jsonString ident <> ":" <> annToJson tb ann

importToJson :: Host.TypeTableBuf -> Tuple Ann ModuleName -> String
importToJson tb (Tuple ann mn) =
  "{\"annotation\":" <> annToJson tb ann <> ",\"moduleName\":" <> jsonStringArray mn <> "}"

dataDeclToJson :: Host.TypeTableBuf -> DataDecl -> String
dataDeclToJson tb decl =
  let
    ctorsJson = map (dataConstructorToJson tb) decl.constructors
    nameStr = jsonString decl.name
    varsStr = jsonStringArray decl.typeVars
  in
    "{\"name\":" <> nameStr
      <> ",\"typeName\":" <> nameStr
      <> ",\"vars\":" <> varsStr
      <> ",\"typeVars\":" <> varsStr
      <> ",\"constructors\":" <> jsonRawArray ctorsJson
      <> "}"

dataConstructorToJson :: Host.TypeTableBuf -> DataConstructor -> String
dataConstructorToJson tb ctor =
  let
    fieldIds = map (internType tb) ctor.fields
    nameStr = jsonString ctor.name
    arr = jsonIntArray fieldIds
  in
    "{\"name\":" <> nameStr
      <> ",\"constructorName\":" <> nameStr
      <> ",\"fields\":" <> arr
      <> ",\"fieldTypes\":" <> arr
      <> "}"

classDeclToJson :: Host.TypeTableBuf -> ClassDecl -> String
classDeclToJson tb cls =
  let
    supersJson = map (constraintToJson tb) cls.superclasses
    methodsJson = map (\(Tuple name ty) -> "{\"name\":" <> jsonString name <> ",\"type\":" <> show (internType tb ty) <> "}") cls.methods
  in
    "{\"name\":" <> jsonString cls.name
      <> ",\"vars\":" <> jsonStringArray cls.typeVars
      <> ",\"superclasses\":" <> jsonRawArray supersJson
      <> ",\"methods\":" <> jsonRawArray methodsJson
      <> "}"

constraintToJson :: Host.TypeTableBuf -> Tuple (Array String) (Array CoreFnType) -> String
constraintToJson tb (Tuple fqn args) =
  let argIds = map (internType tb) args
  in "{\"fqn\":" <> jsonStringArray fqn <> ",\"args\":" <> jsonIntArray argIds <> "}"

annToJson :: Host.TypeTableBuf -> Ann -> String
annToJson tb ann =
  let
    metaStr = case ann.meta of
      Nothing -> "null"
      Just m -> metaToJson m
    spStr = sourceSpanToJson ann.sourceSpan
    tyStr = case ann.typ of
      Nothing -> "null"
      Just ty -> show (internType tb ty)
    usageStr = case ann.usage of
      Nothing -> ""
      Just u ->
        let
          bStr = case u.bindingUsage of
            Nothing -> ""
            Just bu ->
              let
                muStr = case bu.maxUses of
                  Nothing -> "null"
                  Just n -> show n
                escStr = case bu.hasEscapingUseContext of
                  Nothing -> "null"
                  Just true -> "true"
                  Just false -> "false"
              in
                ",\"bindingUsage\":{\"bindingId\":" <> show bu.bindingId
                  <> ",\"hasEscapingUseContext\":" <> escStr
                  <> ",\"maxUses\":" <> muStr
                  <> "}"
          vStr = case u.variableUse of
            Nothing -> ""
            Just vu ->
              ",\"variableUse\":{\"bindingId\":" <> show vu.bindingId
                <> ",\"lastLocalUse\":" <> (if vu.lastLocalUse then "true" else "null")
                <> "}"
        in
          bStr <> vStr
  in
    "{\"meta\":" <> metaStr <> ",\"sourceSpan\":" <> spStr <> ",\"type\":" <> tyStr <> usageStr <> "}"

metaToJson :: Meta -> String
metaToJson = case _ of
  IsConstructor ct idents ->
    let
      ctStr = case ct of
        ProductType -> "\"ProductType\""
        SumType -> "\"SumType\""
    in
      "{\"metaType\":\"IsConstructor\",\"constructorType\":" <> ctStr <> ",\"identifiers\":" <> jsonStringArray idents <> "}"
  IsNewtype -> "{\"metaType\":\"IsNewtype\"}"
  IsTypeClassConstructor -> "{\"metaType\":\"IsTypeClassConstructor\"}"
  IsForeign -> "{\"metaType\":\"IsForeign\"}"
  IsWhere -> "{\"metaType\":\"IsWhere\"}"
  IsSyntheticApp -> "{\"metaType\":\"IsSyntheticApp\"}"

sourceSpanToJson :: SourceSpan -> String
sourceSpanToJson sp =
  "{\"end\":[" <> show sp.end.line <> "," <> show sp.end.column
    <> "],\"start\":[" <> show sp.start.line <> "," <> show sp.start.column <> "]}"

qualifiedToJson :: Qualified String -> String
qualifiedToJson (Qualified mMod ident) = case mMod of
  Nothing ->
    "{\"identifier\":" <> jsonString ident <> "}"
  Just mn ->
    "{\"identifier\":" <> jsonString ident <> ",\"moduleName\":" <> jsonStringArray mn <> "}"

bindToJson :: Host.TypeTableBuf -> Bind -> String
bindToJson tb = case _ of
  NonRec ann ident expr ->
    let
      annJson = annToJson tb ann
      exprJson = exprToJson tb expr
    in
      "{\"annotation\":" <> annJson
        <> ",\"bindType\":\"NonRec\",\"expression\":" <> exprJson
        <> ",\"identifier\":" <> jsonString ident
        <> "}"
  Rec binds ->
    let
      bsJson =
        map
          (\b ->
            let
              annJson = annToJson tb b.ann
              exprJson = exprToJson tb b.expr
            in
              "{\"annotation\":" <> annJson
                <> ",\"expression\":" <> exprJson
                <> ",\"identifier\":" <> jsonString b.ident
                <> "}"
          )
          binds
    in
      "{\"bindType\":\"Rec\",\"binds\":" <> jsonRawArray bsJson <> "}"

literalToJson :: forall a. (a -> String) -> Literal a -> String
literalToJson f = case _ of
  IntLiteral n ->
    "{\"literalType\":\"IntLiteral\",\"value\":" <> show n <> "}"
  NumberLiteral n ->
    "{\"literalType\":\"NumberLiteral\",\"value\":" <> show n <> "}"
  StringLiteral s ->
    "{\"literalType\":\"StringLiteral\",\"value\":" <> jsonString s <> "}"
  CharLiteral c ->
    "{\"literalType\":\"CharLiteral\",\"value\":" <> jsonString (CU.singleton c) <> "}"
  BooleanLiteral b ->
    if b then "{\"literalType\":\"BooleanLiteral\",\"value\":true}"
    else "{\"literalType\":\"BooleanLiteral\",\"value\":false}"
  ArrayLiteral xs ->
    "{\"literalType\":\"ArrayLiteral\",\"value\":" <> jsonRawArray (map f xs) <> "}"
  ObjectLiteral fs ->
    let fsJson = map (\(Tuple k v) -> "[" <> jsonString k <> "," <> f v <> "]") fs
    in "{\"literalType\":\"ObjectLiteral\",\"value\":" <> jsonRawArray fsJson <> "}"

exprToJson :: Host.TypeTableBuf -> Expr -> String
exprToJson tb = case _ of
  Var ann q ->
    "{\"annotation\":" <> annToJson tb ann <> ",\"type\":\"Var\",\"value\":" <> qualifiedToJson q <> "}"
  Literal ann lit ->
    let
      annJson = annToJson tb ann
      litJson = literalToJson (exprToJson tb) lit
    in
      "{\"annotation\":" <> annJson <> ",\"type\":\"Literal\",\"value\":" <> litJson <> "}"
  Constructor ann typeName ctorName fields ->
    let
      annJson = annToJson tb ann
      fs = jsonStringArray fields
      cnStr = jsonString ctorName
    in
      "{\"annotation\":" <> annJson
        <> ",\"constructorName\":" <> cnStr
        <> ",\"fieldNames\":" <> fs
        <> ",\"fields\":" <> fs
        <> ",\"name\":" <> cnStr
        <> ",\"type\":\"Constructor\",\"typeName\":" <> jsonString typeName
        <> "}"
  Accessor ann field e ->
    let
      annJson = annToJson tb ann
      exprJson = exprToJson tb e
    in
      "{\"annotation\":" <> annJson <> ",\"expression\":" <> exprJson <> ",\"fieldName\":" <> jsonString field <> ",\"type\":\"Accessor\"}"
  ObjectUpdate ann e mCopy updates ->
    let
      annJson = annToJson tb ann
      exprJson = exprToJson tb e
      updatesJson = map (\(Tuple k v) -> "[" <> jsonString k <> "," <> exprToJson tb v <> "]") updates
      copyStr = case mCopy of
        Nothing -> "null"
        Just ks -> jsonStringArray ks
    in
      "{\"annotation\":" <> annJson
        <> ",\"copy\":" <> copyStr
        <> ",\"expression\":" <> exprJson
        <> ",\"type\":\"ObjectUpdate\",\"updates\":" <> jsonRawArray updatesJson
        <> "}"
  Abs ann arg body ->
    let
      annJson = annToJson tb ann
      bodyJson = exprToJson tb body
    in
      "{\"annotation\":" <> annJson <> ",\"argument\":" <> jsonString arg <> ",\"body\":" <> bodyJson <> ",\"type\":\"Abs\"}"
  App ann fn arg ->
    let
      annJson = annToJson tb ann
      fnJson = exprToJson tb fn
      argJson = exprToJson tb arg
    in
      "{\"abstraction\":" <> fnJson <> ",\"annotation\":" <> annJson <> ",\"argument\":" <> argJson <> ",\"type\":\"App\"}"
  TypeApp ann e ty ->
    let
      annJson = annToJson tb ann
      exprJson = exprToJson tb e
      tid = internType tb ty
    in
      "{\"annotation\":" <> annJson <> ",\"expression\":" <> exprJson <> ",\"type\":\"TypeApp\",\"typeArgument\":" <> show tid <> "}"
  Case ann exprs alts ->
    let
      annJson = annToJson tb ann
      exprsJson = map (exprToJson tb) exprs
      altsJson = map (caseAlternativeToJson tb) alts
    in
      "{\"annotation\":" <> annJson
        <> ",\"caseAlternatives\":" <> jsonRawArray altsJson
        <> ",\"caseExpressions\":" <> jsonRawArray exprsJson
        <> ",\"type\":\"Case\"}"
  Let ann binds body ->
    let
      annJson = annToJson tb ann
      bindsJson = map (bindToJson tb) binds
      bodyJson = exprToJson tb body
    in
      "{\"annotation\":" <> annJson
        <> ",\"binds\":" <> jsonRawArray bindsJson
        <> ",\"expression\":" <> bodyJson
        <> ",\"type\":\"Let\"}"

caseAlternativeToJson :: Host.TypeTableBuf -> CaseAlternative -> String
caseAlternativeToJson tb (CaseAlternative binders result) =
  let bindersJson = map (binderToJson tb) binders
  in
    case result of
      Left guards ->
        let
          gsJson =
            map
              (\(Tuple g e) ->
                let
                  gJson = exprToJson tb g
                  eJson = exprToJson tb e
                in
                  "{\"expression\":" <> eJson <> ",\"guard\":" <> gJson <> "}"
              )
              guards
        in
          "{\"binders\":" <> jsonRawArray bindersJson <> ",\"expressions\":" <> jsonRawArray gsJson <> ",\"isGuarded\":true}"
      Right e ->
        let eJson = exprToJson tb e
        in "{\"binders\":" <> jsonRawArray bindersJson <> ",\"expression\":" <> eJson <> ",\"isGuarded\":false}"

binderToJson :: Host.TypeTableBuf -> Binder -> String
binderToJson tb = case _ of
  NullBinder ann ->
    "{\"annotation\":" <> annToJson tb ann <> ",\"binderType\":\"NullBinder\"}"
  VarBinder ann ident ->
    "{\"annotation\":" <> annToJson tb ann <> ",\"binderType\":\"VarBinder\",\"identifier\":" <> jsonString ident <> "}"
  LiteralBinder ann lit ->
    let
      annJson = annToJson tb ann
      litJson = literalToJson (binderToJson tb) lit
    in
      "{\"annotation\":" <> annJson <> ",\"binderType\":\"LiteralBinder\",\"literal\":" <> litJson <> "}"
  ConstructorBinder ann typeName ctorName binders ->
    let
      annJson = annToJson tb ann
      bsJson = map (binderToJson tb) binders
      cq = qualifiedToJson ctorName
    in
      "{\"annotation\":" <> annJson
        <> ",\"binderType\":\"ConstructorBinder\",\"binders\":" <> jsonRawArray bsJson
        <> ",\"constructorName\":" <> cq
        <> ",\"name\":" <> cq
        <> ",\"typeName\":" <> qualifiedToJson typeName
        <> "}"
  NamedBinder ann ident b ->
    let
      annJson = annToJson tb ann
      bJson = binderToJson tb b
    in
      "{\"annotation\":" <> annJson <> ",\"binder\":" <> bJson <> ",\"binderType\":\"NamedBinder\",\"identifier\":" <> jsonString ident <> "}"

-- | Pure JSON primitives.

jsonRawArray :: Array String -> String
jsonRawArray xs =
  if Array.null xs then "[]"
  else "[" <> Host.joinStrings "," xs <> "]"

jsonIntArray :: Array Int -> String
jsonIntArray xs =
  if Array.null xs then "[]"
  else "[" <> Host.joinInts "," xs <> "]"

jsonStringArray :: Array String -> String
jsonStringArray xs =
  if Array.null xs then "[]"
  else "[" <> Host.joinStrings "," (map jsonString xs) <> "]"

jsonString :: String -> String
jsonString s = "\"" <> escapeJsonString s <> "\""

escapeJsonString :: String -> String
escapeJsonString = Host.escapeJsonString
