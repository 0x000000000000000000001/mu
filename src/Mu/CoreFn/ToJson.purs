module Mu.CoreFn.ToJson
  ( moduleToJson
  , moduleToJsonWith
  , escapeJsonString
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.String.CodeUnits as CU
import Data.Tuple (Tuple(..))
import Mu.CoreFn.Types (Ann, Bind(..), Binder(..), CaseAlternative(..), ClassDecl, Comment(..), ConstructorType(..), CoreFnType(..), DataConstructor, DataDecl, Expr(..), Literal(..), Meta(..), Module, Qualified(..), SourceSpan)
import Mu.Pure (ChunkBuf, MuPerfOps, PtrMemo, emptyBuf, finishBuf, ptrMemoApply, purePerfOps, pushBuf)
import Mu.Pure as Pure

--------------------------------------------------------------------------------
-- Pure TypeTable (canonical bottom-up interning matching Mu.Host.Default.ToJson)
--------------------------------------------------------------------------------

type PureTypeTable =
  { perf :: MuPerfOps
  , byJson :: Map String Int
  , items :: ChunkBuf String
  , count :: Int
  }

emptyTypeTable :: MuPerfOps -> PureTypeTable
emptyTypeTable perf =
  { perf
  , byJson: Map.empty
  , items: emptyBuf
  , count: 0
  }

ttInsertJson :: PureTypeTable -> String -> Tuple Int PureTypeTable
ttInsertJson tb json = case Map.lookup json tb.byJson of
  Just idx -> Tuple idx tb
  Nothing ->
    let
      idx = tb.count
      tb' =
        { perf: tb.perf
        , byJson: Map.insert json idx tb.byJson
        , items: pushBuf tb.items json
        , count: idx + 1
        }
    in
      Tuple idx tb'

quoteJsonWith :: MuPerfOps -> String -> String
quoteJsonWith perf s = "\"" <> perf.escapeJsonString s <> "\""

jsonStrArrWith :: MuPerfOps -> Array String -> String
jsonStrArrWith perf xs = "[" <> perf.joinStrings "," (map (quoteJsonWith perf) xs) <> "]"

jsonIntArrWith :: MuPerfOps -> Array Int -> String
jsonIntArrWith perf xs = "[" <> perf.joinInts "," xs <> "]"

internTypes :: PureTypeTable -> Array CoreFnType -> Tuple (Array Int) PureTypeTable
internTypes tb0 ts =
  let
    res =
      foldl
        (\st ty ->
          let Tuple idx tb' = internTypeState st.tb ty
          in { ids: pushBuf st.ids idx, tb: tb' }
        )
        { ids: emptyBuf, tb: tb0 }
        ts
  in
    Tuple (finishBuf res.ids) res.tb

internTypeState :: PureTypeTable -> CoreFnType -> Tuple Int PureTypeTable
internTypeState tb0 ty = case ty of
  CFInt -> ttInsertJson tb0 "{\"type\":\"Int\"}"
  CFNumber -> ttInsertJson tb0 "{\"type\":\"Number\"}"
  CFString -> ttInsertJson tb0 "{\"type\":\"String\"}"
  CFBoolean -> ttInsertJson tb0 "{\"type\":\"Boolean\"}"
  CFChar -> ttInsertJson tb0 "{\"type\":\"Char\"}"
  CFUnit -> ttInsertJson tb0 "{\"type\":\"Unit\"}"
  CFAny -> ttInsertJson tb0 "{\"type\":\"Any\"}"
  CFTypeLevelString s ->
    ttInsertJson tb0 ("{\"type\":\"TypeLevelString\",\"value\":" <> quoteJsonWith tb0.perf s <> "}")
  CFTypeVar name ->
    ttInsertJson tb0 ("{\"type\":\"TypeVar\",\"name\":" <> quoteJsonWith tb0.perf name <> "}")
  CFArray elemTy ->
    let Tuple eid tb1 = internTypeState tb0 elemTy
    in ttInsertJson tb1 ("{\"type\":\"Array\",\"element\":" <> show eid <> "}")
  CFAdt fqn args ->
    let Tuple argIds tb1 = internTypes tb0 args
    in ttInsertJson tb1 ("{\"type\":\"Adt\",\"fqn\":" <> jsonStrArrWith tb1.perf fqn <> ",\"args\":" <> jsonIntArrWith tb1.perf argIds <> "}")
  CFTypeApp ctor args ->
    let
      Tuple cid tb1 = internTypeState tb0 ctor
      Tuple argIds tb2 = internTypes tb1 args
    in
      ttInsertJson tb2 ("{\"type\":\"TypeApp\",\"constructor\":" <> show cid <> ",\"args\":" <> jsonIntArrWith tb2.perf argIds <> "}")
  CFFunc args ret ->
    let
      Tuple argIds tb1 = internTypes tb0 args
      Tuple retId tb2 = internTypeState tb1 ret
    in
      ttInsertJson tb2 ("{\"type\":\"Func\",\"args\":" <> jsonIntArrWith tb2.perf argIds <> ",\"ret\":" <> show retId <> "}")
  CFRow fields mTail ->
    let
      fRes =
        foldl
          (\st (Tuple label fty) ->
            let
              Tuple fid tb' = internTypeState st.tb fty
              entry = "{\"label\":" <> quoteJsonWith tb'.perf label <> ",\"type\":" <> show fid <> "}"
            in
              { entries: pushBuf st.entries entry, tb: tb' }
          )
          { entries: emptyBuf, tb: tb0 }
          fields
      Tuple tailStr tb2 = case mTail of
        Nothing -> Tuple "null" fRes.tb
        Just t ->
          let Tuple tid tb' = internTypeState fRes.tb t
          in Tuple (show tid) tb'
    in
      ttInsertJson tb2 ("{\"type\":\"Row\",\"fields\":[" <> tb2.perf.joinStrings "," (finishBuf fRes.entries) <> "],\"tail\":" <> tailStr <> "}")
  CFRecord row ->
    let Tuple rid tb1 = internTypeState tb0 row
    in ttInsertJson tb1 ("{\"type\":\"Record\",\"row\":" <> show rid <> "}")
  CFForAll vars body ->
    let Tuple bid tb1 = internTypeState tb0 body
    in ttInsertJson tb1 ("{\"type\":\"ForAll\",\"vars\":" <> jsonStrArrWith tb1.perf vars <> ",\"body\":" <> show bid <> "}")
  CFTypeLam vars body ->
    let Tuple bid tb1 = internTypeState tb0 body
    in ttInsertJson tb1 ("{\"type\":\"TypeLam\",\"vars\":" <> jsonStrArrWith tb1.perf vars <> ",\"body\":" <> show bid <> "}")
  CFConstrainedType constraints body ->
    let
      cRes =
        foldl
          (\st (Tuple fqn as) ->
            let
              Tuple argIds tb' = internTypes st.tb as
              entry = "{\"fqn\":" <> jsonStrArrWith tb'.perf fqn <> ",\"args\":" <> jsonIntArrWith tb'.perf argIds <> "}"
            in
              { entries: pushBuf st.entries entry, tb: tb' }
          )
          { entries: emptyBuf, tb: tb0 }
          constraints
      Tuple bid tb2 = internTypeState cRes.tb body
    in
      ttInsertJson tb2 ("{\"type\":\"ConstrainedType\",\"constraints\":[" <> tb2.perf.joinStrings "," (finishBuf cRes.entries) <> "],\"body\":" <> show bid <> "}")

-- | Pre-intern all CoreFnTypes in canonical traversal order (decls, foreigns, dataDecls, classDecls).
preInternModule :: PureTypeTable -> Module -> PureTypeTable
preInternModule tb0 mod =
  let
    tb1 = foldl preInternBind tb0 mod.decls
    tb2 = foldl (\tb (Tuple ann _) -> preInternAnn tb ann) tb1 mod.foreigns
    tb3 = foldl preInternDataDecl tb2 mod.dataDecls
    tb4 = foldl preInternClassDecl tb3 mod.classDecls
  in
    tb4

preInternAnn :: PureTypeTable -> Ann -> PureTypeTable
preInternAnn tb ann = case ann.typ of
  Nothing -> tb
  Just ty -> case internTypeState tb ty of
    Tuple _ tb' -> tb'

preInternBind :: PureTypeTable -> Bind -> PureTypeTable
preInternBind tb = case _ of
  NonRec ann _ expr -> preInternExpr (preInternAnn tb ann) expr
  Rec binds -> foldl (\t b -> preInternExpr (preInternAnn t b.ann) b.expr) tb binds

preInternExpr :: PureTypeTable -> Expr -> PureTypeTable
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
      case internTypeState tb2 ty of
        Tuple _ tb3 -> tb3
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

preInternCaseAlt :: PureTypeTable -> CaseAlternative -> PureTypeTable
preInternCaseAlt tb0 (CaseAlternative binders res) =
  let
    tb1 = foldl preInternBinder tb0 binders
  in
    case res of
      Left gs -> foldl (\t (Tuple g e) -> preInternExpr (preInternExpr t g) e) tb1 gs
      Right e -> preInternExpr tb1 e

preInternBinder :: PureTypeTable -> Binder -> PureTypeTable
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

preInternDataDecl :: PureTypeTable -> DataDecl -> PureTypeTable
preInternDataDecl tb0 dd =
  foldl
    (\t c ->
      foldl
        (\t' fty -> case internTypeState t' fty of Tuple _ t2 -> t2)
        t
        c.fields
    )
    tb0
    dd.constructors

preInternClassDecl :: PureTypeTable -> ClassDecl -> PureTypeTable
preInternClassDecl tb0 cd =
  let
    tb1 =
      foldl
        (\t (Tuple _ args) ->
          foldl
            (\t' a -> case internTypeState t' a of Tuple _ t2 -> t2)
            t
            args
        )
        tb0
        cd.superclasses
  in
    foldl
      (\t (Tuple _ mty) -> case internTypeState t mty of Tuple _ t2 -> t2)
      tb1
      cd.methods

-- | Lookup table with pointer-memoized CoreFnType -> Int ID resolution.
type TypeLookup =
  { tb :: PureTypeTable
  , memo :: PtrMemo
  }

lookupTypeId :: TypeLookup -> CoreFnType -> Int
lookupTypeId tl = go
  where
  perf = tl.tb.perf
  lookupJson j = case Map.lookup j tl.tb.byJson of
    Just idx -> idx
    Nothing -> 0
  go ty = case ty of
    CFInt -> lookupJson "{\"type\":\"Int\"}"
    CFNumber -> lookupJson "{\"type\":\"Number\"}"
    CFString -> lookupJson "{\"type\":\"String\"}"
    CFBoolean -> lookupJson "{\"type\":\"Boolean\"}"
    CFChar -> lookupJson "{\"type\":\"Char\"}"
    CFUnit -> lookupJson "{\"type\":\"Unit\"}"
    CFAny -> lookupJson "{\"type\":\"Any\"}"
    CFTypeLevelString s -> lookupJson ("{\"type\":\"TypeLevelString\",\"value\":" <> quoteJsonWith perf s <> "}")
    CFTypeVar name -> lookupJson ("{\"type\":\"TypeVar\",\"name\":" <> quoteJsonWith perf name <> "}")
    _ -> ptrMemoApply tl.memo goCompound ty
  goCompound = case _ of
    CFArray elemTy ->
      lookupJson ("{\"type\":\"Array\",\"element\":" <> show (go elemTy) <> "}")
    CFAdt fqn args ->
      lookupJson ("{\"type\":\"Adt\",\"fqn\":" <> jsonStrArrWith perf fqn <> ",\"args\":" <> jsonIntArrWith perf (map go args) <> "}")
    CFTypeApp ctor args ->
      lookupJson ("{\"type\":\"TypeApp\",\"constructor\":" <> show (go ctor) <> ",\"args\":" <> jsonIntArrWith perf (map go args) <> "}")
    CFFunc args ret ->
      lookupJson ("{\"type\":\"Func\",\"args\":" <> jsonIntArrWith perf (map go args) <> ",\"ret\":" <> show (go ret) <> "}")
    CFRow fields mTail ->
      let
        fStrs = map (\(Tuple label fty) -> "{\"label\":" <> quoteJsonWith perf label <> ",\"type\":" <> show (go fty) <> "}") fields
        tailStr = case mTail of
          Nothing -> "null"
          Just t -> show (go t)
      in
        lookupJson ("{\"type\":\"Row\",\"fields\":[" <> perf.joinStrings "," fStrs <> "],\"tail\":" <> tailStr <> "}")
    CFRecord row ->
      lookupJson ("{\"type\":\"Record\",\"row\":" <> show (go row) <> "}")
    CFForAll vars body ->
      lookupJson ("{\"type\":\"ForAll\",\"vars\":" <> jsonStrArrWith perf vars <> ",\"body\":" <> show (go body) <> "}")
    CFTypeLam vars body ->
      lookupJson ("{\"type\":\"TypeLam\",\"vars\":" <> jsonStrArrWith perf vars <> ",\"body\":" <> show (go body) <> "}")
    CFConstrainedType constraints body ->
      let
        cs = map (\(Tuple fqn as) -> "{\"fqn\":" <> jsonStrArrWith perf fqn <> ",\"args\":" <> jsonIntArrWith perf (map go as) <> "}") constraints
      in
        lookupJson ("{\"type\":\"ConstrainedType\",\"constraints\":[" <> perf.joinStrings "," cs <> "],\"body\":" <> show (go body) <> "}")
    other -> go other

--------------------------------------------------------------------------------
-- Pure Chunked JSON Writer
--------------------------------------------------------------------------------

type JsonBuf =
  { perf :: MuPerfOps
  , buf :: ChunkBuf String
  }

newJsonBuf :: MuPerfOps -> JsonBuf
newJsonBuf perf = { perf, buf: emptyBuf }

sbWrite :: JsonBuf -> String -> JsonBuf
sbWrite b s = b { buf = pushBuf b.buf s }

sbWriteInt :: JsonBuf -> Int -> JsonBuf
sbWriteInt b n = b { buf = pushBuf b.buf (show n) }

sbWriteJsonStr :: JsonBuf -> String -> JsonBuf
sbWriteJsonStr b s = b { buf = pushBuf b.buf (quoteJsonWith b.perf s) }

sbWriteJsonStrArray :: JsonBuf -> Array String -> JsonBuf
sbWriteJsonStrArray b xs = b { buf = pushBuf b.buf (jsonStrArrWith b.perf xs) }

sbWriteJsonIntArray :: JsonBuf -> Array Int -> JsonBuf
sbWriteJsonIntArray b xs = b { buf = pushBuf b.buf (jsonIntArrWith b.perf xs) }

sbWriteTypeTable :: JsonBuf -> PureTypeTable -> JsonBuf
sbWriteTypeTable b tb =
  b { buf = pushBuf b.buf ("[" <> b.perf.joinStrings "," (finishBuf tb.items) <> "]") }

sbFinish :: JsonBuf -> String
sbFinish b = b.perf.joinStrings "" (finishBuf b.buf)

-- | Pure PureScript serializer for full typed CoreFn (`tcorefn`) JSON (zero FFI).
moduleToJson :: Module -> String
moduleToJson = moduleToJsonWith purePerfOps

-- | Serialize a full typed CoreFn module (`tcorefn`) using `MuPerfOps`.
moduleToJsonWith :: MuPerfOps -> Module -> String
moduleToJsonWith perf mod =
  let
    tb = preInternModule (emptyTypeTable perf) mod
    tl = { tb, memo: perf.newPtrMemo 256 }
    b0 = newJsonBuf perf
    b1 = sbWrite b0 "{\"builtWith\":"
    b2 = sbWriteJsonStr b1 mod.builtWith
    b3 = sbWrite b2 ",\"classDecls\":["
    b4 = case Array.uncons mod.classDecls of
      Nothing -> b3
      Just { head, tail } -> foldl (\b c -> writeClassDecl tl (sbWrite b ",") c) (writeClassDecl tl b3 head) tail
    b4c = sbWrite b4 "],\"comments\":["
    b4d = case Array.uncons mod.comments of
      Nothing -> b4c
      Just { head, tail } -> foldl (\b c -> writeComment (sbWrite b ",") c) (writeComment b4c head) tail
    b5 = sbWrite b4d "],\"dataDecls\":["
    b6 = case Array.uncons mod.dataDecls of
      Nothing -> b5
      Just { head, tail } -> foldl (\b d -> writeDataDecl tl (sbWrite b ",") d) (writeDataDecl tl b5 head) tail
    b7 = sbWrite b6 "],\"decls\":["
    b8 = case Array.uncons mod.decls of
      Nothing -> b7
      Just { head, tail } -> foldl (\b d -> writeBind tl (sbWrite b ",") d) (writeBind tl b7 head) tail
    b9 = sbWrite b8 "],\"exports\":"
    b10 = sbWriteJsonStrArray b9 mod.exports
    b11 = sbWrite b10 ",\"foreign\":["
    b12 = case Array.uncons mod.foreigns of
      Nothing -> b11
      Just { head: Tuple _ hName, tail } -> foldl (\b (Tuple _ name) -> sbWriteJsonStr (sbWrite b ",") name) (sbWriteJsonStr b11 hName) tail
    b13 = sbWrite b12 "],\"foreignAnnotations\":{"
    b14 = case Array.uncons mod.foreigns of
      Nothing -> b13
      Just { head, tail } -> foldl (\b f -> writeForeignAnn tl (sbWrite b ",") f) (writeForeignAnn tl b13 head) tail
    b15 = sbWrite b14 "},\"imports\":["
    b16 = case Array.uncons mod.imports of
      Nothing -> b15
      Just { head, tail } -> foldl (\b im -> writeImport tl (sbWrite b ",") im) (writeImport tl b15 head) tail
    b17 = sbWrite b16 "],\"moduleName\":"
    b18 = sbWriteJsonStrArray b17 mod.moduleName
    b19 = sbWrite b18 ",\"modulePath\":"
    b20 = sbWriteJsonStr b19 mod.modulePath
    b21 = sbWrite b20 ",\"reExports\":{"
    b22 = case Array.uncons mod.reExports of
      Nothing -> b21
      Just { head, tail } -> foldl (\b re -> writeReExport (sbWrite b ",") re) (writeReExport b21 head) tail
    b23 = sbWrite b22 "},\"sourceSpan\":"
    b24 = writeSourceSpan b23 mod.sourceSpan
    b25 = sbWrite b24 ",\"typeTable\":"
    b26 = sbWriteTypeTable b25 tb
    b27 = sbWrite b26 "}"
  in
    sbFinish b27

writeComment :: JsonBuf -> Comment -> JsonBuf
writeComment b0 = case _ of
  LineComment s -> sbWrite (sbWriteJsonStr (sbWrite b0 "{\"LineComment\":") s) "}"
  BlockComment s -> sbWrite (sbWriteJsonStr (sbWrite b0 "{\"BlockComment\":") s) "}"

writeForeignAnn :: TypeLookup -> JsonBuf -> Tuple Ann String -> JsonBuf
writeForeignAnn tl b0 (Tuple ann ident) =
  writeAnn tl (sbWrite (sbWriteJsonStr b0 ident) ":") ann

writeImport :: TypeLookup -> JsonBuf -> Tuple Ann (Array String) -> JsonBuf
writeImport tl b0 (Tuple ann mn) =
  let
    b1 = sbWrite b0 "{\"annotation\":"
    b2 = writeAnn tl b1 ann
    b3 = sbWrite b2 ",\"moduleName\":"
    b4 = sbWriteJsonStrArray b3 mn
  in
    sbWrite b4 "}"

writeReExport :: JsonBuf -> Tuple (Array String) (Array String) -> JsonBuf
writeReExport b0 (Tuple mn idents) =
  let
    b1 = sbWriteJsonStr b0 (b0.perf.joinStrings "." mn)
    b2 = sbWrite b1 ":"
  in
    sbWriteJsonStrArray b2 idents

writeDataDecl :: TypeLookup -> JsonBuf -> DataDecl -> JsonBuf
writeDataDecl tl b0 decl =
  let
    b1 = sbWrite b0 "{\"name\":"
    b2 = sbWriteJsonStr b1 decl.name
    b3 = sbWrite b2 ",\"typeName\":"
    b4 = sbWriteJsonStr b3 decl.name
    b5 = sbWrite b4 ",\"vars\":"
    b6 = sbWriteJsonStrArray b5 decl.typeVars
    b7 = sbWrite b6 ",\"typeVars\":"
    b8 = sbWriteJsonStrArray b7 decl.typeVars
    b9 = sbWrite b8 ",\"constructors\":["
    b10 = case Array.uncons decl.constructors of
      Nothing -> b9
      Just { head, tail } -> foldl (\b c -> writeDataConstructor tl (sbWrite b ",") c) (writeDataConstructor tl b9 head) tail
  in
    sbWrite b10 "]}"

writeDataConstructor :: TypeLookup -> JsonBuf -> DataConstructor -> JsonBuf
writeDataConstructor tl b0 ctor =
  let
    fieldIds = map (lookupTypeId tl) ctor.fields
    b1 = sbWrite b0 "{\"name\":"
    b2 = sbWriteJsonStr b1 ctor.name
    b3 = sbWrite b2 ",\"constructorName\":"
    b4 = sbWriteJsonStr b3 ctor.name
    b5 = sbWrite b4 ",\"fields\":"
    b6 = sbWriteJsonIntArray b5 fieldIds
    b7 = sbWrite b6 ",\"fieldTypes\":"
    b8 = sbWriteJsonIntArray b7 fieldIds
  in
    sbWrite b8 "}"

writeClassDecl :: TypeLookup -> JsonBuf -> ClassDecl -> JsonBuf
writeClassDecl tl b0 cls =
  let
    b1 = sbWrite b0 "{\"name\":"
    b2 = sbWriteJsonStr b1 cls.name
    b3 = sbWrite b2 ",\"vars\":"
    b4 = sbWriteJsonStrArray b3 cls.typeVars
    b5 = sbWrite b4 ",\"superclasses\":["
    b6 = case Array.uncons cls.superclasses of
      Nothing -> b5
      Just { head, tail } -> foldl (\b c -> writeConstraint tl (sbWrite b ",") c) (writeConstraint tl b5 head) tail
    b7 = sbWrite b6 "],\"methods\":["
    b8 = case Array.uncons cls.methods of
      Nothing -> b7
      Just { head, tail } -> foldl (\b m -> writeClassMethod tl (sbWrite b ",") m) (writeClassMethod tl b7 head) tail
  in
    sbWrite b8 "]}"

writeClassMethod :: TypeLookup -> JsonBuf -> Tuple String CoreFnType -> JsonBuf
writeClassMethod tl b0 (Tuple name ty) =
  let
    b1 = sbWrite b0 "{\"name\":"
    b2 = sbWriteJsonStr b1 name
    b3 = sbWrite b2 ",\"type\":"
    b4 = sbWriteInt b3 (lookupTypeId tl ty)
  in
    sbWrite b4 "}"

writeConstraint :: TypeLookup -> JsonBuf -> Tuple (Array String) (Array CoreFnType) -> JsonBuf
writeConstraint tl b0 (Tuple fqn args) =
  let
    argIds = map (lookupTypeId tl) args
    b1 = sbWrite b0 "{\"fqn\":"
    b2 = sbWriteJsonStrArray b1 fqn
    b3 = sbWrite b2 ",\"args\":"
    b4 = sbWriteJsonIntArray b3 argIds
  in
    sbWrite b4 "}"

writeAnn :: TypeLookup -> JsonBuf -> Ann -> JsonBuf
writeAnn tl b0 ann =
  let
    b1 = sbWrite b0 "{\"meta\":"
    b2 = case ann.meta of
      Nothing -> sbWrite b1 "null"
      Just m -> writeMeta b1 m
    b3 = sbWrite b2 ",\"sourceSpan\":"
    b4 = writeSourceSpan b3 ann.sourceSpan
    b5 = sbWrite b4 ",\"type\":"
    b6 = case ann.typ of
      Nothing -> sbWrite b5 "null"
      Just ty -> sbWriteInt b5 (lookupTypeId tl ty)
    b7 = case ann.usage of
      Nothing -> b6
      Just u ->
        let
          bU1 = case u.bindingUsage of
            Nothing -> b6
            Just bu ->
              let
                bA = sbWrite b6 ",\"bindingUsage\":{\"bindingId\":"
                bB = sbWriteInt bA bu.bindingId
                bC = sbWrite bB ",\"hasEscapingUseContext\":"
                bD = case bu.hasEscapingUseContext of
                  Nothing -> sbWrite bC "null"
                  Just true -> sbWrite bC "true"
                  Just false -> sbWrite bC "false"
                bE = sbWrite bD ",\"maxUses\":"
                bF = case bu.maxUses of
                  Nothing -> sbWrite bE "null"
                  Just n -> sbWriteInt bE n
              in
                sbWrite bF "}"
        in
          case u.variableUse of
            Nothing -> bU1
            Just vu ->
              let
                bA = sbWrite bU1 ",\"variableUse\":{\"bindingId\":"
                bB = sbWriteInt bA vu.bindingId
              in
                sbWrite bB (if vu.lastLocalUse then ",\"lastLocalUse\":true}" else ",\"lastLocalUse\":null}")
  in
    sbWrite b7 "}"

writeMeta :: JsonBuf -> Meta -> JsonBuf
writeMeta b0 = case _ of
  IsConstructor ct idents ->
    let
      b1 = case ct of
        ProductType -> sbWrite b0 "{\"metaType\":\"IsConstructor\",\"constructorType\":\"ProductType\",\"identifiers\":"
        SumType -> sbWrite b0 "{\"metaType\":\"IsConstructor\",\"constructorType\":\"SumType\",\"identifiers\":"
      b2 = sbWriteJsonStrArray b1 idents
    in
      sbWrite b2 "}"
  IsNewtype -> sbWrite b0 "{\"metaType\":\"IsNewtype\"}"
  IsTypeClassConstructor -> sbWrite b0 "{\"metaType\":\"IsTypeClassConstructor\"}"
  IsForeign -> sbWrite b0 "{\"metaType\":\"IsForeign\"}"
  IsWhere -> sbWrite b0 "{\"metaType\":\"IsWhere\"}"
  IsSyntheticApp -> sbWrite b0 "{\"metaType\":\"IsSyntheticApp\"}"

writeSourceSpan :: JsonBuf -> SourceSpan -> JsonBuf
writeSourceSpan b0 sp =
  let
    b1 = sbWrite b0 "{\"end\":["
    b2 = sbWriteInt b1 sp.end.line
    b3 = sbWrite b2 ","
    b4 = sbWriteInt b3 sp.end.column
    b5 = sbWrite b4 "],\"start\":["
    b6 = sbWriteInt b5 sp.start.line
    b7 = sbWrite b6 ","
    b8 = sbWriteInt b7 sp.start.column
  in
    sbWrite b8 "]}"

writeQualified :: JsonBuf -> Qualified String -> JsonBuf
writeQualified b0 (Qualified mMod ident) = case mMod of
  Nothing ->
    sbWrite (sbWriteJsonStr (sbWrite b0 "{\"identifier\":") ident) "}"
  Just mn ->
    let
      b1 = sbWrite b0 "{\"identifier\":"
      b2 = sbWriteJsonStr b1 ident
      b3 = sbWrite b2 ",\"moduleName\":"
      b4 = sbWriteJsonStrArray b3 mn
    in
      sbWrite b4 "}"

writeRecBind :: TypeLookup -> JsonBuf -> { ann :: Ann, ident :: String, expr :: Expr } -> JsonBuf
writeRecBind tl b0 b =
  let
    b1 = sbWrite b0 "{\"annotation\":"
    b2 = writeAnn tl b1 b.ann
    b3 = sbWrite b2 ",\"expression\":"
    b4 = writeExpr tl b3 b.expr
    b5 = sbWrite b4 ",\"identifier\":"
    b6 = sbWriteJsonStr b5 b.ident
  in
    sbWrite b6 "}"

writeBind :: TypeLookup -> JsonBuf -> Bind -> JsonBuf
writeBind tl b0 = case _ of
  NonRec ann ident expr ->
    let
      b1 = sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tl b1 ann
      b3 = sbWrite b2 ",\"bindType\":\"NonRec\",\"expression\":"
      b4 = writeExpr tl b3 expr
      b5 = sbWrite b4 ",\"identifier\":"
      b6 = sbWriteJsonStr b5 ident
    in
      sbWrite b6 "}"
  Rec binds ->
    let
      b1 = sbWrite b0 "{\"bindType\":\"Rec\",\"binds\":["
      b2 = case Array.uncons binds of
        Nothing -> b1
        Just { head, tail } -> foldl (\b item -> writeRecBind tl (sbWrite b ",") item) (writeRecBind tl b1 head) tail
    in
      sbWrite b2 "]}"

writeExprField :: TypeLookup -> JsonBuf -> Tuple String Expr -> JsonBuf
writeExprField tl b0 (Tuple k v) =
  let
    b1 = sbWrite b0 "["
    b2 = sbWriteJsonStr b1 k
    b3 = sbWrite b2 ","
    b4 = writeExpr tl b3 v
  in
    sbWrite b4 "]"

writeBinderField :: TypeLookup -> JsonBuf -> Tuple String Binder -> JsonBuf
writeBinderField tl b0 (Tuple k v) =
  let
    b1 = sbWrite b0 "["
    b2 = sbWriteJsonStr b1 k
    b3 = sbWrite b2 ","
    b4 = writeBinder tl b3 v
  in
    sbWrite b4 "]"

formatJsonNumber :: Number -> String
formatJsonNumber n =
  if n == 0.0 && (1.0 / n) < 0.0 then "-0.0"
  else show n

writeExprLit :: TypeLookup -> JsonBuf -> Literal Expr -> JsonBuf
writeExprLit tl b0 = case _ of
  IntLiteral n ->
    sbWrite (sbWriteInt (sbWrite b0 "{\"literalType\":\"IntLiteral\",\"value\":") n) "}"
  NumberLiteral n ->
    sbWrite (sbWrite (sbWrite b0 "{\"literalType\":\"NumberLiteral\",\"value\":") (formatJsonNumber n)) "}"
  StringLiteral s ->
    sbWrite (sbWriteJsonStr (sbWrite b0 "{\"literalType\":\"StringLiteral\",\"value\":") s) "}"
  CharLiteral c ->
    sbWrite (sbWriteJsonStr (sbWrite b0 "{\"literalType\":\"CharLiteral\",\"value\":") (CU.singleton c)) "}"
  BooleanLiteral b ->
    if b then sbWrite b0 "{\"literalType\":\"BooleanLiteral\",\"value\":true}"
    else sbWrite b0 "{\"literalType\":\"BooleanLiteral\",\"value\":false}"
  ArrayLiteral xs ->
    let
      b1 = sbWrite b0 "{\"literalType\":\"ArrayLiteral\",\"value\":["
      b2 = case Array.uncons xs of
        Nothing -> b1
        Just { head, tail } -> foldl (\b x -> writeExpr tl (sbWrite b ",") x) (writeExpr tl b1 head) tail
    in
      sbWrite b2 "]}"
  ObjectLiteral fs ->
    let
      b1 = sbWrite b0 "{\"literalType\":\"ObjectLiteral\",\"value\":["
      b2 = case Array.uncons fs of
        Nothing -> b1
        Just { head, tail } -> foldl (\b f -> writeExprField tl (sbWrite b ",") f) (writeExprField tl b1 head) tail
    in
      sbWrite b2 "]}"

writeBinderLit :: TypeLookup -> JsonBuf -> Literal Binder -> JsonBuf
writeBinderLit tl b0 = case _ of
  IntLiteral n ->
    sbWrite (sbWriteInt (sbWrite b0 "{\"literalType\":\"IntLiteral\",\"value\":") n) "}"
  NumberLiteral n ->
    sbWrite (sbWrite (sbWrite b0 "{\"literalType\":\"NumberLiteral\",\"value\":") (formatJsonNumber n)) "}"
  StringLiteral s ->
    sbWrite (sbWriteJsonStr (sbWrite b0 "{\"literalType\":\"StringLiteral\",\"value\":") s) "}"
  CharLiteral c ->
    sbWrite (sbWriteJsonStr (sbWrite b0 "{\"literalType\":\"CharLiteral\",\"value\":") (CU.singleton c)) "}"
  BooleanLiteral b ->
    if b then sbWrite b0 "{\"literalType\":\"BooleanLiteral\",\"value\":true}"
    else sbWrite b0 "{\"literalType\":\"BooleanLiteral\",\"value\":false}"
  ArrayLiteral xs ->
    let
      b1 = sbWrite b0 "{\"literalType\":\"ArrayLiteral\",\"value\":["
      b2 = case Array.uncons xs of
        Nothing -> b1
        Just { head, tail } -> foldl (\b x -> writeBinder tl (sbWrite b ",") x) (writeBinder tl b1 head) tail
    in
      sbWrite b2 "]}"
  ObjectLiteral fs ->
    let
      b1 = sbWrite b0 "{\"literalType\":\"ObjectLiteral\",\"value\":["
      b2 = case Array.uncons fs of
        Nothing -> b1
        Just { head, tail } -> foldl (\b f -> writeBinderField tl (sbWrite b ",") f) (writeBinderField tl b1 head) tail
    in
      sbWrite b2 "]}"

writeExpr :: TypeLookup -> JsonBuf -> Expr -> JsonBuf
writeExpr tl b0 = case _ of
  Var ann q ->
    let
      b1 = sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tl b1 ann
      b3 = sbWrite b2 ",\"type\":\"Var\",\"value\":"
      b4 = writeQualified b3 q
    in
      sbWrite b4 "}"
  Literal ann lit ->
    let
      b1 = sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tl b1 ann
      b3 = sbWrite b2 ",\"type\":\"Literal\",\"value\":"
      b4 = writeExprLit tl b3 lit
    in
      sbWrite b4 "}"
  Constructor ann typeName ctorName fields ->
    let
      b1 = sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tl b1 ann
      b3 = sbWrite b2 ",\"constructorName\":"
      b4 = sbWriteJsonStr b3 ctorName
      b5 = sbWrite b4 ",\"fieldNames\":"
      b6 = sbWriteJsonStrArray b5 fields
      b7 = sbWrite b6 ",\"fields\":"
      b8 = sbWriteJsonStrArray b7 fields
      b9 = sbWrite b8 ",\"name\":"
      b10 = sbWriteJsonStr b9 ctorName
      b11 = sbWrite b10 ",\"type\":\"Constructor\",\"typeName\":"
      b12 = sbWriteJsonStr b11 typeName
    in
      sbWrite b12 "}"
  Accessor ann field e ->
    let
      b1 = sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tl b1 ann
      b3 = sbWrite b2 ",\"expression\":"
      b4 = writeExpr tl b3 e
      b5 = sbWrite b4 ",\"fieldName\":"
      b6 = sbWriteJsonStr b5 field
    in
      sbWrite b6 ",\"type\":\"Accessor\"}"
  ObjectUpdate ann e mCopy updates ->
    let
      b1 = sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tl b1 ann
      b3 = sbWrite b2 ",\"copy\":"
      b4 = case mCopy of
        Nothing -> sbWrite b3 "null"
        Just ks -> sbWriteJsonStrArray b3 ks
      b5 = sbWrite b4 ",\"expression\":"
      b6 = writeExpr tl b5 e
      b7 = sbWrite b6 ",\"type\":\"ObjectUpdate\",\"updates\":["
      b8 = case Array.uncons updates of
        Nothing -> b7
        Just { head, tail } -> foldl (\b u -> writeExprField tl (sbWrite b ",") u) (writeExprField tl b7 head) tail
    in
      sbWrite b8 "]}"
  Abs ann arg body ->
    let
      b1 = sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tl b1 ann
      b3 = sbWrite b2 ",\"argument\":"
      b4 = sbWriteJsonStr b3 arg
      b5 = sbWrite b4 ",\"body\":"
      b6 = writeExpr tl b5 body
    in
      sbWrite b6 ",\"type\":\"Abs\"}"
  App ann fn arg ->
    let
      b1 = sbWrite b0 "{\"abstraction\":"
      b2 = writeExpr tl b1 fn
      b3 = sbWrite b2 ",\"annotation\":"
      b4 = writeAnn tl b3 ann
      b5 = sbWrite b4 ",\"argument\":"
      b6 = writeExpr tl b5 arg
    in
      sbWrite b6 ",\"type\":\"App\"}"
  TypeApp ann e ty ->
    let
      b1 = sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tl b1 ann
      b3 = sbWrite b2 ",\"expression\":"
      b4 = writeExpr tl b3 e
      b5 = sbWrite b4 ",\"type\":\"TypeApp\",\"typeArgument\":"
      b6 = sbWriteInt b5 (lookupTypeId tl ty)
    in
      sbWrite b6 "}"
  Case ann exprs alts ->
    let
      b1 = sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tl b1 ann
      b3 = sbWrite b2 ",\"caseAlternatives\":["
      b4 = case Array.uncons alts of
        Nothing -> b3
        Just { head, tail } -> foldl (\b a -> writeCaseAlternative tl (sbWrite b ",") a) (writeCaseAlternative tl b3 head) tail
      b5 = sbWrite b4 "],\"caseExpressions\":["
      b6 = case Array.uncons exprs of
        Nothing -> b5
        Just { head, tail } -> foldl (\b e -> writeExpr tl (sbWrite b ",") e) (writeExpr tl b5 head) tail
    in
      sbWrite b6 "],\"type\":\"Case\"}"
  Let ann binds body ->
    let
      b1 = sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tl b1 ann
      b3 = sbWrite b2 ",\"binds\":["
      b4 = case Array.uncons binds of
        Nothing -> b3
        Just { head, tail } -> foldl (\b item -> writeBind tl (sbWrite b ",") item) (writeBind tl b3 head) tail
      b5 = sbWrite b4 "],\"expression\":"
      b6 = writeExpr tl b5 body
    in
      sbWrite b6 ",\"type\":\"Let\"}"

writeGuard :: TypeLookup -> JsonBuf -> Tuple Expr Expr -> JsonBuf
writeGuard tl b0 (Tuple g e) =
  let
    b1 = sbWrite b0 "{\"expression\":"
    b2 = writeExpr tl b1 e
    b3 = sbWrite b2 ",\"guard\":"
    b4 = writeExpr tl b3 g
  in
    sbWrite b4 "}"

writeCaseAlternative :: TypeLookup -> JsonBuf -> CaseAlternative -> JsonBuf
writeCaseAlternative tl b0 (CaseAlternative binders result) =
  let
    b1 = sbWrite b0 "{\"binders\":["
    b2 = case Array.uncons binders of
      Nothing -> b1
      Just { head, tail } -> foldl (\b bn -> writeBinder tl (sbWrite b ",") bn) (writeBinder tl b1 head) tail
  in
    case result of
      Left guards ->
        let
          b3 = sbWrite b2 "],\"expressions\":["
          b4 = case Array.uncons guards of
            Nothing -> b3
            Just { head, tail } -> foldl (\b ge -> writeGuard tl (sbWrite b ",") ge) (writeGuard tl b3 head) tail
        in
          sbWrite b4 "],\"isGuarded\":true}"
      Right e ->
        let
          b3 = sbWrite b2 "],\"expression\":"
          b4 = writeExpr tl b3 e
        in
          sbWrite b4 ",\"isGuarded\":false}"

writeBinder :: TypeLookup -> JsonBuf -> Binder -> JsonBuf
writeBinder tl b0 = case _ of
  NullBinder ann ->
    sbWrite (writeAnn tl (sbWrite b0 "{\"annotation\":") ann) ",\"binderType\":\"NullBinder\"}"
  VarBinder ann ident ->
    let
      b1 = sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tl b1 ann
      b3 = sbWrite b2 ",\"binderType\":\"VarBinder\",\"identifier\":"
      b4 = sbWriteJsonStr b3 ident
    in
      sbWrite b4 "}"
  LiteralBinder ann lit ->
    let
      b1 = sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tl b1 ann
      b3 = sbWrite b2 ",\"binderType\":\"LiteralBinder\",\"literal\":"
      b4 = writeBinderLit tl b3 lit
    in
      sbWrite b4 "}"
  ConstructorBinder ann typeName ctorName binders ->
    let
      b1 = sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tl b1 ann
      b3 = sbWrite b2 ",\"binderType\":\"ConstructorBinder\",\"binders\":["
      b4 = case Array.uncons binders of
        Nothing -> b3
        Just { head, tail } -> foldl (\b bn -> writeBinder tl (sbWrite b ",") bn) (writeBinder tl b3 head) tail
      b5 = sbWrite b4 "],\"constructorName\":"
      b6 = writeQualified b5 ctorName
      b7 = sbWrite b6 ",\"name\":"
      b8 = writeQualified b7 ctorName
      b9 = sbWrite b8 ",\"typeName\":"
      b10 = writeQualified b9 typeName
    in
      sbWrite b10 "}"
  NamedBinder ann ident b ->
    let
      b1 = sbWrite b0 "{\"annotation\":"
      b2 = writeAnn tl b1 ann
      b3 = sbWrite b2 ",\"binder\":"
      b4 = writeBinder tl b3 b
      b5 = sbWrite b4 ",\"binderType\":\"NamedBinder\",\"identifier\":"
      b6 = sbWriteJsonStr b5 ident
    in
      sbWrite b6 "}"

escapeJsonString :: String -> String
escapeJsonString = Pure.escapeJsonString
