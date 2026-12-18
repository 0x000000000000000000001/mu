module Mu.Host.Default.ToJson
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
import Mu.CoreFn.Types (Ann, Bind(..), Binder(..), CaseAlternative(..), ClassDecl, Comment(..), ConstructorType(..), CoreFnType(..), DataConstructor, DataDecl, Expr(..), Literal(..), Meta(..), Module, Qualified(..), SourceSpan)
import Mu.FFI.Host as Host

-- | Intern a CoreFnType bottom-up using Go-backed TypeTableBuf (zero intermediate string allocs).
internType :: Host.TypeTableBuf -> CoreFnType -> Int
internType tb ty = case ty of
  CFInt -> Host.ttIntern tb ty "{\"type\":\"Int\"}"
  CFNumber -> Host.ttIntern tb ty "{\"type\":\"Number\"}"
  CFString -> Host.ttIntern tb ty "{\"type\":\"String\"}"
  CFBoolean -> Host.ttIntern tb ty "{\"type\":\"Boolean\"}"
  CFChar -> Host.ttIntern tb ty "{\"type\":\"Char\"}"
  CFUnit -> Host.ttIntern tb ty "{\"type\":\"Unit\"}"
  CFAny -> Host.ttIntern tb ty "{\"type\":\"Any\"}"
  CFTypeLevelString s -> Host.ttInternNamed tb ty "{\"type\":\"TypeLevelString\",\"value\":" s
  CFTypeVar name -> Host.ttInternNamed tb ty "{\"type\":\"TypeVar\",\"name\":" name
  _ ->
    let cached = Host.ttLookupPtr tb ty
    in
      if cached >= 0 then cached
      else internCompound tb ty

internCompound :: Host.TypeTableBuf -> CoreFnType -> Int
internCompound tb ty = case ty of
  CFArray elemTy ->
    Host.ttInternUnary tb ty "{\"type\":\"Array\",\"element\":" (internType tb elemTy)
  CFAdt fqn args ->
    Host.ttInternAdt tb ty fqn (map (internType tb) args)
  CFTypeApp ctor args ->
    let
      cid = internType tb ctor
      argIds = map (internType tb) args
    in
      Host.ttInternTypeApp tb ty cid argIds
  CFFunc args ret ->
    let
      argIds = map (internType tb) args
      retId = internType tb ret
    in
      Host.ttInternFunc tb ty argIds retId
  CFRow fields mTail ->
    let
      labels = map (\(Tuple label _) -> label) fields
      typeIds = map (\(Tuple _ fty) -> internType tb fty) fields
      tailId = case mTail of
        Nothing -> -1
        Just t -> internType tb t
    in
      Host.ttInternRow tb ty labels typeIds tailId
  CFRecord row ->
    Host.ttInternUnary tb ty "{\"type\":\"Record\",\"row\":" (internType tb row)
  CFForAll vars body ->
    Host.ttInternForAll tb ty vars (internType tb body)
  CFTypeLam vars body ->
    Host.ttInternTypeLam tb ty vars (internType tb body)
  CFConstrainedType constraints body ->
    let
      cs = map (\(Tuple fqn as) -> Host.ttFormatConstraint fqn (map (internType tb) as)) constraints
      bid = internType tb body
    in
      Host.ttInternConstrained tb ty cs bid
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

-- | Serialize a full typed CoreFn module (`tcorefn`) into JSON using a single `StrBuf`.
moduleToJson :: Module -> String
moduleToJson mod =
  let
    tb = preInternModule (Host.newTypeTable 64) mod
    b0 = Host.newStrBuf 16384
    b1 = Host.sbWrite b0 "{\"builtWith\":"
    b2 = Host.sbWriteJsonStr b1 mod.builtWith
    b3 = Host.sbWrite b2 ",\"classDecls\":["
    b4 = case Array.uncons mod.classDecls of
      Nothing -> b3
      Just { head, tail } -> foldl (\b c -> writeClassDecl tb (Host.sbWrite b ",") c) (writeClassDecl tb b3 head) tail
    b4c = Host.sbWrite b4 "],\"comments\":["
    b4d = case Array.uncons mod.comments of
      Nothing -> b4c
      Just { head, tail } -> foldl (\b c -> writeComment (Host.sbWrite b ",") c) (writeComment b4c head) tail
    b5 = Host.sbWrite b4d "],\"dataDecls\":["
    b6 = case Array.uncons mod.dataDecls of
      Nothing -> b5
      Just { head, tail } -> foldl (\b d -> writeDataDecl tb (Host.sbWrite b ",") d) (writeDataDecl tb b5 head) tail
    b7 = Host.sbWrite b6 "],\"decls\":["
    b8 = case Array.uncons mod.decls of
      Nothing -> b7
      Just { head, tail } -> foldl (\b d -> writeBind tb (Host.sbWrite b ",") d) (writeBind tb b7 head) tail
    b9 = Host.sbWrite b8 "],\"exports\":"
    b10 = Host.sbWriteJsonStrArray b9 mod.exports
    b11 = Host.sbWrite b10 ",\"foreign\":["
    b12 = case Array.uncons mod.foreigns of
      Nothing -> b11
      Just { head: Tuple _ hName, tail } -> foldl (\b (Tuple _ name) -> Host.sbWriteJsonStr (Host.sbWrite b ",") name) (Host.sbWriteJsonStr b11 hName) tail
    b13 = Host.sbWrite b12 "],\"foreignAnnotations\":{"
    b14 = case Array.uncons mod.foreigns of
      Nothing -> b13
      Just { head, tail } -> foldl (\b f -> writeForeignAnn tb (Host.sbWrite b ",") f) (writeForeignAnn tb b13 head) tail
    b15 = Host.sbWrite b14 "},\"imports\":["
    b16 = case Array.uncons mod.imports of
      Nothing -> b15
      Just { head, tail } -> foldl (\b im -> writeImport tb (Host.sbWrite b ",") im) (writeImport tb b15 head) tail
    b17 = Host.sbWrite b16 "],\"moduleName\":"
    b18 = Host.sbWriteJsonStrArray b17 mod.moduleName
    b19 = Host.sbWrite b18 ",\"modulePath\":"
    b20 = Host.sbWriteJsonStr b19 mod.modulePath
    b21 = Host.sbWrite b20 ",\"reExports\":{"
    b22 = case Array.uncons mod.reExports of
      Nothing -> b21
      Just { head, tail } -> foldl (\b re -> writeReExport (Host.sbWrite b ",") re) (writeReExport b21 head) tail
    b23 = Host.sbWrite b22 "},\"sourceSpan\":"
    b24 = writeSourceSpan b23 mod.sourceSpan
    b25 = Host.sbWrite b24 ",\"typeTable\":"
    b26 = Host.sbWriteTypeTable b25 tb
    b27 = Host.sbWrite b26 "}"
  in
    Host.sbFinish b27

writeComment :: Host.StrBuf -> Comment -> Host.StrBuf
writeComment b0 = case _ of
  LineComment s -> Host.sbWrite (Host.sbWriteJsonStr (Host.sbWrite b0 "{\"LineComment\":") s) "}"
  BlockComment s -> Host.sbWrite (Host.sbWriteJsonStr (Host.sbWrite b0 "{\"BlockComment\":") s) "}"

writeForeignAnn :: Host.TypeTableBuf -> Host.StrBuf -> Tuple Ann String -> Host.StrBuf
writeForeignAnn tb b0 (Tuple ann ident) =
  writeAnn tb (Host.sbWrite (Host.sbWriteJsonStr b0 ident) ":") ann

writeImport :: Host.TypeTableBuf -> Host.StrBuf -> Tuple Ann (Array String) -> Host.StrBuf
writeImport tb b0 (Tuple ann mn) =
  let
    b1 = Host.sbWrite b0 "{\"annotation\":"
    b2 = writeAnn tb b1 ann
    b3 = Host.sbWrite b2 ",\"moduleName\":"
    b4 = Host.sbWriteJsonStrArray b3 mn
  in
    Host.sbWrite b4 "}"

writeReExport :: Host.StrBuf -> Tuple (Array String) (Array String) -> Host.StrBuf
writeReExport b0 (Tuple mn idents) =
  let
    b1 = Host.sbWriteJsonStr b0 (Host.joinStrings "." mn)
    b2 = Host.sbWrite b1 ":"
  in
    Host.sbWriteJsonStrArray b2 idents

writeDataDecl :: Host.TypeTableBuf -> Host.StrBuf -> DataDecl -> Host.StrBuf
writeDataDecl tb b0 decl =
  let
    b1 = Host.sbWrite b0 "{\"name\":"
    b2 = Host.sbWriteJsonStr b1 decl.name
    b3 = Host.sbWrite b2 ",\"typeName\":"
    b4 = Host.sbWriteJsonStr b3 decl.name
    b5 = Host.sbWrite b4 ",\"vars\":"
    b6 = Host.sbWriteJsonStrArray b5 decl.typeVars
    b7 = Host.sbWrite b6 ",\"typeVars\":"
    b8 = Host.sbWriteJsonStrArray b7 decl.typeVars
    b9 = Host.sbWrite b8 ",\"constructors\":["
    b10 = case Array.uncons decl.constructors of
      Nothing -> b9
      Just { head, tail } -> foldl (\b c -> writeDataConstructor tb (Host.sbWrite b ",") c) (writeDataConstructor tb b9 head) tail
  in
    Host.sbWrite b10 "]}"

writeDataConstructor :: Host.TypeTableBuf -> Host.StrBuf -> DataConstructor -> Host.StrBuf
writeDataConstructor tb b0 ctor =
  let
    fieldIds = map (internType tb) ctor.fields
    b1 = Host.sbWrite b0 "{\"name\":"
    b2 = Host.sbWriteJsonStr b1 ctor.name
    b3 = Host.sbWrite b2 ",\"constructorName\":"
    b4 = Host.sbWriteJsonStr b3 ctor.name
    b5 = Host.sbWrite b4 ",\"fields\":"
    b6 = Host.sbWriteJsonIntArray b5 fieldIds
    b7 = Host.sbWrite b6 ",\"fieldTypes\":"
    b8 = Host.sbWriteJsonIntArray b7 fieldIds
  in
    Host.sbWrite b8 "}"

writeClassDecl :: Host.TypeTableBuf -> Host.StrBuf -> ClassDecl -> Host.StrBuf
writeClassDecl tb b0 cls =
  let
    b1 = Host.sbWrite b0 "{\"name\":"
    b2 = Host.sbWriteJsonStr b1 cls.name
    b3 = Host.sbWrite b2 ",\"vars\":"
    b4 = Host.sbWriteJsonStrArray b3 cls.typeVars
    b5 = Host.sbWrite b4 ",\"superclasses\":["
    b6 = case Array.uncons cls.superclasses of
      Nothing -> b5
      Just { head, tail } -> foldl (\b c -> writeConstraint tb (Host.sbWrite b ",") c) (writeConstraint tb b5 head) tail
    b7 = Host.sbWrite b6 "],\"methods\":["
    b8 = case Array.uncons cls.methods of
      Nothing -> b7
      Just { head, tail } -> foldl (\b m -> writeClassMethod tb (Host.sbWrite b ",") m) (writeClassMethod tb b7 head) tail
  in
    Host.sbWrite b8 "]}"

writeClassMethod :: Host.TypeTableBuf -> Host.StrBuf -> Tuple String CoreFnType -> Host.StrBuf
writeClassMethod tb b0 (Tuple name ty) =
  let
    b1 = Host.sbWrite b0 "{\"name\":"
    b2 = Host.sbWriteJsonStr b1 name
    b3 = Host.sbWrite b2 ",\"type\":"
    b4 = Host.sbWriteInt b3 (internType tb ty)
  in
    Host.sbWrite b4 "}"

writeConstraint :: Host.TypeTableBuf -> Host.StrBuf -> Tuple (Array String) (Array CoreFnType) -> Host.StrBuf
writeConstraint tb b0 (Tuple fqn args) =
  let
    argIds = map (internType tb) args
    b1 = Host.sbWrite b0 "{\"fqn\":"
    b2 = Host.sbWriteJsonStrArray b1 fqn
    b3 = Host.sbWrite b2 ",\"args\":"
    b4 = Host.sbWriteJsonIntArray b3 argIds
  in
    Host.sbWrite b4 "}"

writeAnn :: Host.TypeTableBuf -> Host.StrBuf -> Ann -> Host.StrBuf
writeAnn tb b0 ann =
  let
    b1 = Host.sbWrite b0 "{\"meta\":"
    b2 = case ann.meta of
      Nothing -> Host.sbWrite b1 "null"
      Just m -> writeMeta b1 m
    b3 = Host.sbWrite b2 ",\"sourceSpan\":"
    b4 = writeSourceSpan b3 ann.sourceSpan
    b5 = Host.sbWrite b4 ",\"type\":"
    b6 = case ann.typ of
      Nothing -> Host.sbWrite b5 "null"
      Just ty -> Host.sbWriteInt b5 (internType tb ty)
    b7 = case ann.usage of
      Nothing -> b6
      Just u ->
        let
          bU1 = case u.bindingUsage of
            Nothing -> b6
            Just bu ->
              let
                bA = Host.sbWrite b6 ",\"bindingUsage\":{\"bindingId\":"
                bB = Host.sbWriteInt bA bu.bindingId
                bC = Host.sbWrite bB ",\"hasEscapingUseContext\":"
                bD = case bu.hasEscapingUseContext of
                  Nothing -> Host.sbWrite bC "null"
                  Just true -> Host.sbWrite bC "true"
                  Just false -> Host.sbWrite bC "false"
                bE = Host.sbWrite bD ",\"maxUses\":"
                bF = case bu.maxUses of
                  Nothing -> Host.sbWrite bE "null"
                  Just n -> Host.sbWriteInt bE n
              in
                Host.sbWrite bF "}"
        in
          case u.variableUse of
            Nothing -> bU1
            Just vu ->
              let
                bA = Host.sbWrite bU1 ",\"variableUse\":{\"bindingId\":"
                bB = Host.sbWriteInt bA vu.bindingId
              in
                Host.sbWrite bB (if vu.lastLocalUse then ",\"lastLocalUse\":true}" else ",\"lastLocalUse\":null}")
  in
    Host.sbWrite b7 "}"

writeMeta :: Host.StrBuf -> Meta -> Host.StrBuf
writeMeta b0 = case _ of
  IsConstructor ct idents ->
    let
      b1 = case ct of
        ProductType -> Host.sbWrite b0 "{\"metaType\":\"IsConstructor\",\"constructorType\":\"ProductType\",\"identifiers\":"
        SumType -> Host.sbWrite b0 "{\"metaType\":\"IsConstructor\",\"constructorType\":\"SumType\",\"identifiers\":"
      b2 = Host.sbWriteJsonStrArray b1 idents
    in
      Host.sbWrite b2 "}"
  IsNewtype -> Host.sbWrite b0 "{\"metaType\":\"IsNewtype\"}"
  IsTypeClassConstructor -> Host.sbWrite b0 "{\"metaType\":\"IsTypeClassConstructor\"}"
  IsForeign -> Host.sbWrite b0 "{\"metaType\":\"IsForeign\"}"
  IsWhere -> Host.sbWrite b0 "{\"metaType\":\"IsWhere\"}"
  IsSyntheticApp -> Host.sbWrite b0 "{\"metaType\":\"IsSyntheticApp\"}"

writeSourceSpan :: Host.StrBuf -> SourceSpan -> Host.StrBuf
writeSourceSpan b0 sp =
  let
    b1 = Host.sbWrite b0 "{\"end\":["
    b2 = Host.sbWriteInt b1 sp.end.line
    b3 = Host.sbWrite b2 ","
    b4 = Host.sbWriteInt b3 sp.end.column
    b5 = Host.sbWrite b4 "],\"start\":["
    b6 = Host.sbWriteInt b5 sp.start.line
    b7 = Host.sbWrite b6 ","
    b8 = Host.sbWriteInt b7 sp.start.column
  in
    Host.sbWrite b8 "]}"

writeQualified :: Host.StrBuf -> Qualified String -> Host.StrBuf
writeQualified b0 (Qualified mMod ident) = case mMod of
  Nothing ->
    Host.sbWrite (Host.sbWriteJsonStr (Host.sbWrite b0 "{\"identifier\":") ident) "}"
  Just mn ->
    let
      b1 = Host.sbWrite b0 "{\"identifier\":"
      b2 = Host.sbWriteJsonStr b1 ident
      b3 = Host.sbWrite b2 ",\"moduleName\":"
      b4 = Host.sbWriteJsonStrArray b3 mn
    in
      Host.sbWrite b4 "}"

writeRecBind :: Host.TypeTableBuf -> Host.StrBuf -> { ann :: Ann, ident :: String, expr :: Expr } -> Host.StrBuf
writeRecBind tb b0 b =
  let
    b1 = Host.sbWrite b0 "{\"annotation\":"
    b2 = writeAnn tb b1 b.ann
    b3 = Host.sbWrite b2 ",\"expression\":"
    b4 = writeExpr tb b3 b.expr
    b5 = Host.sbWrite b4 ",\"identifier\":"
    b6 = Host.sbWriteJsonStr b5 b.ident
  in
    Host.sbWrite b6 "}"

writeBind :: Host.TypeTableBuf -> Host.StrBuf -> Bind -> Host.StrBuf
writeBind tb b0 = case _ of
  NonRec ann ident expr ->
    let
      b1 = Host.sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tb b1 ann
      b3 = Host.sbWrite b2 ",\"bindType\":\"NonRec\",\"expression\":"
      b4 = writeExpr tb b3 expr
      b5 = Host.sbWrite b4 ",\"identifier\":"
      b6 = Host.sbWriteJsonStr b5 ident
    in
      Host.sbWrite b6 "}"
  Rec binds ->
    let
      b1 = Host.sbWrite b0 "{\"bindType\":\"Rec\",\"binds\":["
      b2 = case Array.uncons binds of
        Nothing -> b1
        Just { head, tail } -> foldl (\b item -> writeRecBind tb (Host.sbWrite b ",") item) (writeRecBind tb b1 head) tail
    in
      Host.sbWrite b2 "]}"

writeExprField :: Host.TypeTableBuf -> Host.StrBuf -> Tuple String Expr -> Host.StrBuf
writeExprField tb b0 (Tuple k v) =
  let
    b1 = Host.sbWrite b0 "["
    b2 = Host.sbWriteJsonStr b1 k
    b3 = Host.sbWrite b2 ","
    b4 = writeExpr tb b3 v
  in
    Host.sbWrite b4 "]"

writeBinderField :: Host.TypeTableBuf -> Host.StrBuf -> Tuple String Binder -> Host.StrBuf
writeBinderField tb b0 (Tuple k v) =
  let
    b1 = Host.sbWrite b0 "["
    b2 = Host.sbWriteJsonStr b1 k
    b3 = Host.sbWrite b2 ","
    b4 = writeBinder tb b3 v
  in
    Host.sbWrite b4 "]"

formatJsonNumber :: Number -> String
formatJsonNumber n =
  if n == 0.0 && (1.0 / n) < 0.0 then "-0.0"
  else show n

writeExprLit :: Host.TypeTableBuf -> Host.StrBuf -> Literal Expr -> Host.StrBuf
writeExprLit tb b0 = case _ of
  IntLiteral n ->
    Host.sbWrite (Host.sbWriteInt (Host.sbWrite b0 "{\"literalType\":\"IntLiteral\",\"value\":") n) "}"
  NumberLiteral n ->
    Host.sbWrite (Host.sbWrite (Host.sbWrite b0 "{\"literalType\":\"NumberLiteral\",\"value\":") (formatJsonNumber n)) "}"
  StringLiteral s ->
    Host.sbWrite (Host.sbWriteJsonStr (Host.sbWrite b0 "{\"literalType\":\"StringLiteral\",\"value\":") s) "}"
  CharLiteral c ->
    Host.sbWrite (Host.sbWriteJsonStr (Host.sbWrite b0 "{\"literalType\":\"CharLiteral\",\"value\":") (CU.singleton c)) "}"
  BooleanLiteral b ->
    if b then Host.sbWrite b0 "{\"literalType\":\"BooleanLiteral\",\"value\":true}"
    else Host.sbWrite b0 "{\"literalType\":\"BooleanLiteral\",\"value\":false}"
  ArrayLiteral xs ->
    let
      b1 = Host.sbWrite b0 "{\"literalType\":\"ArrayLiteral\",\"value\":["
      b2 = case Array.uncons xs of
        Nothing -> b1
        Just { head, tail } -> foldl (\b x -> writeExpr tb (Host.sbWrite b ",") x) (writeExpr tb b1 head) tail
    in
      Host.sbWrite b2 "]}"
  ObjectLiteral fs ->
    let
      b1 = Host.sbWrite b0 "{\"literalType\":\"ObjectLiteral\",\"value\":["
      b2 = case Array.uncons fs of
        Nothing -> b1
        Just { head, tail } -> foldl (\b f -> writeExprField tb (Host.sbWrite b ",") f) (writeExprField tb b1 head) tail
    in
      Host.sbWrite b2 "]}"

writeBinderLit :: Host.TypeTableBuf -> Host.StrBuf -> Literal Binder -> Host.StrBuf
writeBinderLit tb b0 = case _ of
  IntLiteral n ->
    Host.sbWrite (Host.sbWriteInt (Host.sbWrite b0 "{\"literalType\":\"IntLiteral\",\"value\":") n) "}"
  NumberLiteral n ->
    Host.sbWrite (Host.sbWrite (Host.sbWrite b0 "{\"literalType\":\"NumberLiteral\",\"value\":") (formatJsonNumber n)) "}"
  StringLiteral s ->
    Host.sbWrite (Host.sbWriteJsonStr (Host.sbWrite b0 "{\"literalType\":\"StringLiteral\",\"value\":") s) "}"
  CharLiteral c ->
    Host.sbWrite (Host.sbWriteJsonStr (Host.sbWrite b0 "{\"literalType\":\"CharLiteral\",\"value\":") (CU.singleton c)) "}"
  BooleanLiteral b ->
    if b then Host.sbWrite b0 "{\"literalType\":\"BooleanLiteral\",\"value\":true}"
    else Host.sbWrite b0 "{\"literalType\":\"BooleanLiteral\",\"value\":false}"
  ArrayLiteral xs ->
    let
      b1 = Host.sbWrite b0 "{\"literalType\":\"ArrayLiteral\",\"value\":["
      b2 = case Array.uncons xs of
        Nothing -> b1
        Just { head, tail } -> foldl (\b x -> writeBinder tb (Host.sbWrite b ",") x) (writeBinder tb b1 head) tail
    in
      Host.sbWrite b2 "]}"
  ObjectLiteral fs ->
    let
      b1 = Host.sbWrite b0 "{\"literalType\":\"ObjectLiteral\",\"value\":["
      b2 = case Array.uncons fs of
        Nothing -> b1
        Just { head, tail } -> foldl (\b f -> writeBinderField tb (Host.sbWrite b ",") f) (writeBinderField tb b1 head) tail
    in
      Host.sbWrite b2 "]}"

writeExpr :: Host.TypeTableBuf -> Host.StrBuf -> Expr -> Host.StrBuf
writeExpr tb b0 = case _ of
  Var ann q ->
    let
      b1 = Host.sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tb b1 ann
      b3 = Host.sbWrite b2 ",\"type\":\"Var\",\"value\":"
      b4 = writeQualified b3 q
    in
      Host.sbWrite b4 "}"
  Literal ann lit ->
    let
      b1 = Host.sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tb b1 ann
      b3 = Host.sbWrite b2 ",\"type\":\"Literal\",\"value\":"
      b4 = writeExprLit tb b3 lit
    in
      Host.sbWrite b4 "}"
  Constructor ann typeName ctorName fields ->
    let
      b1 = Host.sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tb b1 ann
      b3 = Host.sbWrite b2 ",\"constructorName\":"
      b4 = Host.sbWriteJsonStr b3 ctorName
      b5 = Host.sbWrite b4 ",\"fieldNames\":"
      b6 = Host.sbWriteJsonStrArray b5 fields
      b7 = Host.sbWrite b6 ",\"fields\":"
      b8 = Host.sbWriteJsonStrArray b7 fields
      b9 = Host.sbWrite b8 ",\"name\":"
      b10 = Host.sbWriteJsonStr b9 ctorName
      b11 = Host.sbWrite b10 ",\"type\":\"Constructor\",\"typeName\":"
      b12 = Host.sbWriteJsonStr b11 typeName
    in
      Host.sbWrite b12 "}"
  Accessor ann field e ->
    let
      b1 = Host.sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tb b1 ann
      b3 = Host.sbWrite b2 ",\"expression\":"
      b4 = writeExpr tb b3 e
      b5 = Host.sbWrite b4 ",\"fieldName\":"
      b6 = Host.sbWriteJsonStr b5 field
    in
      Host.sbWrite b6 ",\"type\":\"Accessor\"}"
  ObjectUpdate ann e mCopy updates ->
    let
      b1 = Host.sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tb b1 ann
      b3 = Host.sbWrite b2 ",\"copy\":"
      b4 = case mCopy of
        Nothing -> Host.sbWrite b3 "null"
        Just ks -> Host.sbWriteJsonStrArray b3 ks
      b5 = Host.sbWrite b4 ",\"expression\":"
      b6 = writeExpr tb b5 e
      b7 = Host.sbWrite b6 ",\"type\":\"ObjectUpdate\",\"updates\":["
      b8 = case Array.uncons updates of
        Nothing -> b7
        Just { head, tail } -> foldl (\b u -> writeExprField tb (Host.sbWrite b ",") u) (writeExprField tb b7 head) tail
    in
      Host.sbWrite b8 "]}"
  Abs ann arg body ->
    let
      b1 = Host.sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tb b1 ann
      b3 = Host.sbWrite b2 ",\"argument\":"
      b4 = Host.sbWriteJsonStr b3 arg
      b5 = Host.sbWrite b4 ",\"body\":"
      b6 = writeExpr tb b5 body
    in
      Host.sbWrite b6 ",\"type\":\"Abs\"}"
  App ann fn arg ->
    let
      b1 = Host.sbWrite b0 "{\"abstraction\":"
      b2 = writeExpr tb b1 fn
      b3 = Host.sbWrite b2 ",\"annotation\":"
      b4 = writeAnn tb b3 ann
      b5 = Host.sbWrite b4 ",\"argument\":"
      b6 = writeExpr tb b5 arg
    in
      Host.sbWrite b6 ",\"type\":\"App\"}"
  TypeApp ann e ty ->
    let
      b1 = Host.sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tb b1 ann
      b3 = Host.sbWrite b2 ",\"expression\":"
      b4 = writeExpr tb b3 e
      b5 = Host.sbWrite b4 ",\"type\":\"TypeApp\",\"typeArgument\":"
      b6 = Host.sbWriteInt b5 (internType tb ty)
    in
      Host.sbWrite b6 "}"
  Case ann exprs alts ->
    let
      b1 = Host.sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tb b1 ann
      b3 = Host.sbWrite b2 ",\"caseAlternatives\":["
      b4 = case Array.uncons alts of
        Nothing -> b3
        Just { head, tail } -> foldl (\b a -> writeCaseAlternative tb (Host.sbWrite b ",") a) (writeCaseAlternative tb b3 head) tail
      b5 = Host.sbWrite b4 "],\"caseExpressions\":["
      b6 = case Array.uncons exprs of
        Nothing -> b5
        Just { head, tail } -> foldl (\b e -> writeExpr tb (Host.sbWrite b ",") e) (writeExpr tb b5 head) tail
    in
      Host.sbWrite b6 "],\"type\":\"Case\"}"
  Let ann binds body ->
    let
      b1 = Host.sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tb b1 ann
      b3 = Host.sbWrite b2 ",\"binds\":["
      b4 = case Array.uncons binds of
        Nothing -> b3
        Just { head, tail } -> foldl (\b item -> writeBind tb (Host.sbWrite b ",") item) (writeBind tb b3 head) tail
      b5 = Host.sbWrite b4 "],\"expression\":"
      b6 = writeExpr tb b5 body
    in
      Host.sbWrite b6 ",\"type\":\"Let\"}"

writeGuard :: Host.TypeTableBuf -> Host.StrBuf -> Tuple Expr Expr -> Host.StrBuf
writeGuard tb b0 (Tuple g e) =
  let
    b1 = Host.sbWrite b0 "{\"expression\":"
    b2 = writeExpr tb b1 e
    b3 = Host.sbWrite b2 ",\"guard\":"
    b4 = writeExpr tb b3 g
  in
    Host.sbWrite b4 "}"

writeCaseAlternative :: Host.TypeTableBuf -> Host.StrBuf -> CaseAlternative -> Host.StrBuf
writeCaseAlternative tb b0 (CaseAlternative binders result) =
  let
    b1 = Host.sbWrite b0 "{\"binders\":["
    b2 = case Array.uncons binders of
      Nothing -> b1
      Just { head, tail } -> foldl (\b bn -> writeBinder tb (Host.sbWrite b ",") bn) (writeBinder tb b1 head) tail
  in
    case result of
      Left guards ->
        let
          b3 = Host.sbWrite b2 "],\"expressions\":["
          b4 = case Array.uncons guards of
            Nothing -> b3
            Just { head, tail } -> foldl (\b ge -> writeGuard tb (Host.sbWrite b ",") ge) (writeGuard tb b3 head) tail
        in
          Host.sbWrite b4 "],\"isGuarded\":true}"
      Right e ->
        let
          b3 = Host.sbWrite b2 "],\"expression\":"
          b4 = writeExpr tb b3 e
        in
          Host.sbWrite b4 ",\"isGuarded\":false}"

writeBinder :: Host.TypeTableBuf -> Host.StrBuf -> Binder -> Host.StrBuf
writeBinder tb b0 = case _ of
  NullBinder ann ->
    Host.sbWrite (writeAnn tb (Host.sbWrite b0 "{\"annotation\":") ann) ",\"binderType\":\"NullBinder\"}"
  VarBinder ann ident ->
    let
      b1 = Host.sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tb b1 ann
      b3 = Host.sbWrite b2 ",\"binderType\":\"VarBinder\",\"identifier\":"
      b4 = Host.sbWriteJsonStr b3 ident
    in
      Host.sbWrite b4 "}"
  LiteralBinder ann lit ->
    let
      b1 = Host.sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tb b1 ann
      b3 = Host.sbWrite b2 ",\"binderType\":\"LiteralBinder\",\"literal\":"
      b4 = writeBinderLit tb b3 lit
    in
      Host.sbWrite b4 "}"
  ConstructorBinder ann typeName ctorName binders ->
    let
      b1 = Host.sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tb b1 ann
      b3 = Host.sbWrite b2 ",\"binderType\":\"ConstructorBinder\",\"binders\":["
      b4 = case Array.uncons binders of
        Nothing -> b3
        Just { head, tail } -> foldl (\b bn -> writeBinder tb (Host.sbWrite b ",") bn) (writeBinder tb b3 head) tail
      b5 = Host.sbWrite b4 "],\"constructorName\":"
      b6 = writeQualified b5 ctorName
      b7 = Host.sbWrite b6 ",\"name\":"
      b8 = writeQualified b7 ctorName
      b9 = Host.sbWrite b8 ",\"typeName\":"
      b10 = writeQualified b9 typeName
    in
      Host.sbWrite b10 "}"
  NamedBinder ann ident b ->
    let
      b1 = Host.sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tb b1 ann
      b3 = Host.sbWrite b2 ",\"binder\":"
      b4 = writeBinder tb b3 b
      b5 = Host.sbWrite b4 ",\"binderType\":\"NamedBinder\",\"identifier\":"
      b6 = Host.sbWriteJsonStr b5 ident
    in
      Host.sbWrite b6 "}"

escapeJsonString :: String -> String
escapeJsonString = Host.escapeJsonString
