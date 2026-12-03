module Mu.CoreFn.ToJson
  ( moduleToJson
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
import Mu.CoreFn.Types (Ann, Bind(..), Binder(..), CaseAlternative(..), ClassDecl, ConstructorType(..), CoreFnType(..), DataConstructor, DataDecl, Expr(..), Literal(..), Meta(..), Module, ModuleName, Qualified(..), SourceSpan)
import Mu.FFI.Host as Host

data StrChunks
  = SCNil
  | SCCons (Array String) StrChunks

type TypeTable =
  { ids :: Map String Int
  , ptrIds :: Map Int Int
  , chunks :: StrChunks
  , cur :: Array String
  , nextId :: Int
  }

emptyTypeTable :: TypeTable
emptyTypeTable =
  { ids: Map.empty
  , ptrIds: Map.empty
  , chunks: SCNil
  , cur: []
  , nextId: 0
  }

finishTableEntries :: TypeTable -> Array String
finishTableEntries st =
  if st.nextId == 0 then []
  else Array.concat (rev (SCCons st.cur st.chunks) [])
  where
  rev cs out = case cs of
    SCNil -> out
    SCCons c rest -> rev rest (Array.cons c out)

traverseTT :: forall a. (a -> TypeTable -> Tuple String TypeTable) -> Array a -> TypeTable -> Tuple (Array String) TypeTable
traverseTT f xs st0 =
  let
    res =
      foldl
        (\acc x ->
          case f x acc.st of
            Tuple s st' ->
              if Array.length acc.cur >= 64 then
                { chunks: SCCons acc.cur acc.chunks, cur: [ s ], st: st' }
              else
                { chunks: acc.chunks, cur: Array.snoc acc.cur s, st: st' }
        )
        { chunks: SCNil, cur: [], st: st0 }
        xs
    arr =
      if Array.null res.cur then
        case res.chunks of
          SCNil -> []
          _ -> Array.concat (rev res.chunks [])
      else
        case res.chunks of
          SCNil -> res.cur
          _ -> Array.concat (rev (SCCons res.cur res.chunks) [])
  in
    Tuple arr res.st
  where
  rev cs out = case cs of
    SCNil -> out
    SCCons c rest -> rev rest (Array.cons c out)

traverseIntTT :: forall a. (a -> TypeTable -> Tuple Int TypeTable) -> Array a -> TypeTable -> Tuple (Array String) TypeTable
traverseIntTT f xs st0 =
  traverseTT (\x st -> case f x st of Tuple n st' -> Tuple (show n) st') xs st0

internJsonStr :: String -> TypeTable -> Tuple Int TypeTable
internJsonStr json st =
  case Map.lookup json st.ids of
    Just tid -> Tuple tid st
    Nothing ->
      let
        tid = st.nextId
        ids' = Map.insert json tid st.ids
      in
        if Array.length st.cur >= 64 then
          Tuple tid (st { ids = ids', chunks = SCCons st.cur st.chunks, cur = [ json ], nextId = tid + 1 })
        else
          Tuple tid (st { ids = ids', cur = Array.snoc st.cur json, nextId = tid + 1 })

-- | Intern a CoreFnType bottom-up by its canonical shallow JSON key (`Map String Int`),
-- | with an O(1) pointer-identity memo cache (`ptrIds`) for shared subtrees.
internType :: CoreFnType -> TypeTable -> Tuple Int TypeTable
internType ty st = case ty of
  CFInt -> internJsonStr "{\"type\":\"Int\"}" st
  CFNumber -> internJsonStr "{\"type\":\"Number\"}" st
  CFString -> internJsonStr "{\"type\":\"String\"}" st
  CFBoolean -> internJsonStr "{\"type\":\"Boolean\"}" st
  CFChar -> internJsonStr "{\"type\":\"Char\"}" st
  CFUnit -> internJsonStr "{\"type\":\"Unit\"}" st
  CFAny -> internJsonStr "{\"type\":\"Any\"}" st
  CFTypeLevelString s ->
    internJsonStr ("{\"type\":\"TypeLevelString\",\"value\":" <> jsonString s <> "}") st
  CFTypeVar name ->
    internJsonStr ("{\"type\":\"TypeVar\",\"name\":" <> jsonString name <> "}") st
  _ ->
    let p = Host.ptrId ty
    in
      case if p /= 0 then Map.lookup p st.ptrIds else Nothing of
        Just tid -> Tuple tid st
        Nothing ->
          case internCompound ty st of
            Tuple tid st1 ->
              if p /= 0 then Tuple tid (st1 { ptrIds = Map.insert p tid st1.ptrIds })
              else Tuple tid st1

internCompound :: CoreFnType -> TypeTable -> Tuple Int TypeTable
internCompound ty st = case ty of
  CFArray elemTy ->
    case internType elemTy st of
      Tuple eid st1 ->
        internJsonStr ("{\"type\":\"Array\",\"element\":" <> show eid <> "}") st1
  CFAdt fqn args ->
    case traverseIntTT internType args st of
      Tuple argIds st1 ->
        internJsonStr ("{\"type\":\"Adt\",\"fqn\":" <> jsonStringArray fqn <> ",\"args\":" <> jsonRawArray argIds <> "}") st1
  CFTypeApp ctor args ->
    case internType ctor st of
      Tuple cid st1 ->
        case traverseIntTT internType args st1 of
          Tuple argIds st2 ->
            internJsonStr ("{\"type\":\"TypeApp\",\"constructor\":" <> show cid <> ",\"args\":" <> jsonRawArray argIds <> "}") st2
  CFFunc args ret ->
    case traverseIntTT internType args st of
      Tuple argIds st1 ->
        case internType ret st1 of
          Tuple retId st2 ->
            internJsonStr ("{\"type\":\"Func\",\"args\":" <> jsonRawArray argIds <> ",\"ret\":" <> show retId <> "}") st2
  CFRow fields mTail ->
    case traverseTT rowFieldToJson fields st of
      Tuple fieldsJson st1 ->
        case mTail of
          Nothing ->
            internJsonStr ("{\"type\":\"Row\",\"fields\":" <> jsonRawArray fieldsJson <> ",\"tail\":null}") st1
          Just t ->
            case internType t st1 of
              Tuple tid st2 ->
                internJsonStr ("{\"type\":\"Row\",\"fields\":" <> jsonRawArray fieldsJson <> ",\"tail\":" <> show tid <> "}") st2
    where
    rowFieldToJson (Tuple label fty) s =
      case internType fty s of
        Tuple tid s1 ->
          Tuple ("{\"label\":" <> jsonString label <> ",\"type\":" <> show tid <> "}") s1
  CFRecord row ->
    case internType row st of
      Tuple rid st1 ->
        internJsonStr ("{\"type\":\"Record\",\"row\":" <> show rid <> "}") st1
  CFForAll vars body ->
    case internType body st of
      Tuple bid st1 ->
        internJsonStr ("{\"type\":\"ForAll\",\"vars\":" <> jsonStringArray vars <> ",\"body\":" <> show bid <> "}") st1
  CFConstrainedType constraints body ->
    case traverseTT constraintToJson constraints st of
      Tuple csJson st1 ->
        case internType body st1 of
          Tuple bid st2 ->
            internJsonStr ("{\"type\":\"ConstrainedType\",\"constraints\":" <> jsonRawArray csJson <> ",\"body\":" <> show bid <> "}") st2
  _ -> internType ty st

-- | Serialize a full typed CoreFn module (`tcorefn`) into JSON.
moduleToJson :: Module -> String
moduleToJson mod =
  case traverseTT bindToJson mod.decls emptyTypeTable of
    Tuple declsJson st1 ->
      case traverseTT foreignAnnToJson mod.foreigns st1 of
        Tuple foreignAnnsJson st2 ->
          case traverseTT importToJson mod.imports st2 of
            Tuple importsJson st3 ->
              case traverseTT dataDeclToJson mod.dataDecls st3 of
                Tuple dataDeclsJson st4 ->
                  case traverseTT classDeclToJson mod.classDecls st4 of
                    Tuple classDeclsJson st5 ->
                      let
                        typeTableEntries = finishTableEntries st5
                        foreignNames = map (\(Tuple _ name) -> jsonString name) mod.foreigns
                        reExportsEntries =
                          map
                            (\(Tuple mn idents) ->
                              jsonString (Host.joinStrings "." mn) <> ":" <> jsonStringArray idents
                            )
                            mod.reExports
                      in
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
                          <> ",\"typeTable\":" <> jsonRawArray typeTableEntries
                          <> "}"

foreignAnnToJson :: Tuple Ann String -> TypeTable -> Tuple String TypeTable
foreignAnnToJson (Tuple ann ident) st =
  case annToJson ann st of
    Tuple annJson st1 -> Tuple (jsonString ident <> ":" <> annJson) st1

importToJson :: Tuple Ann ModuleName -> TypeTable -> Tuple String TypeTable
importToJson (Tuple ann mn) st =
  case annToJson ann st of
    Tuple annJson st1 ->
      Tuple ("{\"annotation\":" <> annJson <> ",\"moduleName\":" <> jsonStringArray mn <> "}") st1

dataDeclToJson :: DataDecl -> TypeTable -> Tuple String TypeTable
dataDeclToJson decl st =
  case traverseTT dataConstructorToJson decl.constructors st of
    Tuple ctorsJson st1 ->
      let
        nameStr = jsonString decl.name
        varsStr = jsonStringArray decl.typeVars
      in
        Tuple
          ("{\"name\":" <> nameStr
            <> ",\"typeName\":" <> nameStr
            <> ",\"vars\":" <> varsStr
            <> ",\"typeVars\":" <> varsStr
            <> ",\"constructors\":" <> jsonRawArray ctorsJson
            <> "}"
          )
          st1

dataConstructorToJson :: DataConstructor -> TypeTable -> Tuple String TypeTable
dataConstructorToJson ctor st =
  case traverseIntTT internType ctor.fields st of
    Tuple fieldIds st1 ->
      let
        nameStr = jsonString ctor.name
        arr = jsonRawArray fieldIds
      in
        Tuple
          ("{\"name\":" <> nameStr
            <> ",\"constructorName\":" <> nameStr
            <> ",\"fields\":" <> arr
            <> ",\"fieldTypes\":" <> arr
            <> "}"
          )
          st1

classDeclToJson :: ClassDecl -> TypeTable -> Tuple String TypeTable
classDeclToJson cls st =
  case traverseTT constraintToJson cls.superclasses st of
    Tuple supersJson st1 ->
      case traverseTT methodToJson cls.methods st1 of
        Tuple methodsJson st2 ->
          Tuple
            ("{\"name\":" <> jsonString cls.name
              <> ",\"vars\":" <> jsonStringArray cls.typeVars
              <> ",\"superclasses\":" <> jsonRawArray supersJson
              <> ",\"methods\":" <> jsonRawArray methodsJson
              <> "}"
            )
            st2
  where
  methodToJson (Tuple name ty) s =
    case internType ty s of
      Tuple tid s1 ->
        Tuple ("{\"name\":" <> jsonString name <> ",\"type\":" <> show tid <> "}") s1

constraintToJson :: Tuple (Array String) (Array CoreFnType) -> TypeTable -> Tuple String TypeTable
constraintToJson (Tuple fqn args) st =
  case traverseIntTT internType args st of
    Tuple argIds st1 ->
      Tuple ("{\"fqn\":" <> jsonStringArray fqn <> ",\"args\":" <> jsonRawArray argIds <> "}") st1

annToJson :: Ann -> TypeTable -> Tuple String TypeTable
annToJson ann st =
  let
    metaStr = case ann.meta of
      Nothing -> "null"
      Just m -> metaToJson m
    spStr = sourceSpanToJson ann.sourceSpan
  in
    case ann.typ of
      Nothing ->
        Tuple ("{\"meta\":" <> metaStr <> ",\"sourceSpan\":" <> spStr <> ",\"type\":null}") st
      Just ty ->
        case internType ty st of
          Tuple tid st1 ->
            Tuple ("{\"meta\":" <> metaStr <> ",\"sourceSpan\":" <> spStr <> ",\"type\":" <> show tid <> "}") st1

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

bindToJson :: Bind -> TypeTable -> Tuple String TypeTable
bindToJson bind st = case bind of
  NonRec ann ident expr ->
    case annToJson ann st of
      Tuple annJson st1 ->
        case exprToJson expr st1 of
          Tuple exprJson st2 ->
            Tuple
              ("{\"annotation\":" <> annJson
                <> ",\"bindType\":\"NonRec\",\"expression\":" <> exprJson
                <> ",\"identifier\":" <> jsonString ident
                <> "}"
              )
              st2
  Rec binds ->
    case traverseTT recItem binds st of
      Tuple bsJson st1 ->
        Tuple ("{\"bindType\":\"Rec\",\"binds\":" <> jsonRawArray bsJson <> "}") st1
    where
    recItem b s =
      case annToJson b.ann s of
        Tuple annJson s1 ->
          case exprToJson b.expr s1 of
            Tuple exprJson s2 ->
              Tuple
                ("{\"annotation\":" <> annJson
                  <> ",\"expression\":" <> exprJson
                  <> ",\"identifier\":" <> jsonString b.ident
                  <> "}"
                )
                s2

literalToJson :: forall a. (a -> TypeTable -> Tuple String TypeTable) -> Literal a -> TypeTable -> Tuple String TypeTable
literalToJson f lit st = case lit of
  IntLiteral n ->
    Tuple ("{\"literalType\":\"IntLiteral\",\"value\":" <> show n <> "}") st
  NumberLiteral n ->
    Tuple ("{\"literalType\":\"NumberLiteral\",\"value\":" <> show n <> "}") st
  StringLiteral s ->
    Tuple ("{\"literalType\":\"StringLiteral\",\"value\":" <> jsonString s <> "}") st
  CharLiteral c ->
    Tuple ("{\"literalType\":\"CharLiteral\",\"value\":" <> jsonString (CU.singleton c) <> "}") st
  BooleanLiteral b ->
    Tuple (if b then "{\"literalType\":\"BooleanLiteral\",\"value\":true}" else "{\"literalType\":\"BooleanLiteral\",\"value\":false}") st
  ArrayLiteral xs ->
    case traverseTT f xs st of
      Tuple xsJson st1 ->
        Tuple ("{\"literalType\":\"ArrayLiteral\",\"value\":" <> jsonRawArray xsJson <> "}") st1
  ObjectLiteral fs ->
    case traverseTT pairJson fs st of
      Tuple fsJson st1 ->
        Tuple ("{\"literalType\":\"ObjectLiteral\",\"value\":" <> jsonRawArray fsJson <> "}") st1
    where
    pairJson (Tuple k v) s =
      case f v s of
        Tuple vJson s1 -> Tuple ("[" <> jsonString k <> "," <> vJson <> "]") s1

exprToJson :: Expr -> TypeTable -> Tuple String TypeTable
exprToJson expr st = case expr of
  Var ann q ->
    case annToJson ann st of
      Tuple annJson st1 ->
        Tuple ("{\"annotation\":" <> annJson <> ",\"type\":\"Var\",\"value\":" <> qualifiedToJson q <> "}") st1
  Literal ann lit ->
    case annToJson ann st of
      Tuple annJson st1 ->
        case literalToJson exprToJson lit st1 of
          Tuple litJson st2 ->
            Tuple ("{\"annotation\":" <> annJson <> ",\"type\":\"Literal\",\"value\":" <> litJson <> "}") st2
  Constructor ann typeName ctorName fields ->
    case annToJson ann st of
      Tuple annJson st1 ->
        let
          fs = jsonStringArray fields
          cnStr = jsonString ctorName
        in
          Tuple
            ("{\"annotation\":" <> annJson
              <> ",\"constructorName\":" <> cnStr
              <> ",\"fieldNames\":" <> fs
              <> ",\"fields\":" <> fs
              <> ",\"name\":" <> cnStr
              <> ",\"type\":\"Constructor\",\"typeName\":" <> jsonString typeName
              <> "}"
            )
            st1
  Accessor ann field e ->
    case annToJson ann st of
      Tuple annJson st1 ->
        case exprToJson e st1 of
          Tuple exprJson st2 ->
            Tuple ("{\"annotation\":" <> annJson <> ",\"expression\":" <> exprJson <> ",\"fieldName\":" <> jsonString field <> ",\"type\":\"Accessor\"}") st2
  ObjectUpdate ann e mCopy updates ->
    case annToJson ann st of
      Tuple annJson st1 ->
        case exprToJson e st1 of
          Tuple exprJson st2 ->
            case traverseTT (\(Tuple k v) s -> case exprToJson v s of Tuple vj s1 -> Tuple ("[" <> jsonString k <> "," <> vj <> "]") s1) updates st2 of
              Tuple updatesJson st3 ->
                let
                  copyStr = case mCopy of
                    Nothing -> "null"
                    Just ks -> jsonStringArray ks
                in
                  Tuple
                    ("{\"annotation\":" <> annJson
                      <> ",\"copy\":" <> copyStr
                      <> ",\"expression\":" <> exprJson
                      <> ",\"type\":\"ObjectUpdate\",\"updates\":" <> jsonRawArray updatesJson
                      <> "}"
                    )
                    st3
  Abs ann arg body ->
    case annToJson ann st of
      Tuple annJson st1 ->
        case exprToJson body st1 of
          Tuple bodyJson st2 ->
            Tuple ("{\"annotation\":" <> annJson <> ",\"argument\":" <> jsonString arg <> ",\"body\":" <> bodyJson <> ",\"type\":\"Abs\"}") st2
  App ann fn arg ->
    case annToJson ann st of
      Tuple annJson st1 ->
        case exprToJson fn st1 of
          Tuple fnJson st2 ->
            case exprToJson arg st2 of
              Tuple argJson st3 ->
                Tuple ("{\"abstraction\":" <> fnJson <> ",\"annotation\":" <> annJson <> ",\"argument\":" <> argJson <> ",\"type\":\"App\"}") st3
  TypeApp ann e ty ->
    case annToJson ann st of
      Tuple annJson st1 ->
        case exprToJson e st1 of
          Tuple exprJson st2 ->
            case internType ty st2 of
              Tuple tid st3 ->
                Tuple ("{\"annotation\":" <> annJson <> ",\"expression\":" <> exprJson <> ",\"type\":\"TypeApp\",\"typeArgument\":" <> show tid <> "}") st3
  Case ann exprs alts ->
    case annToJson ann st of
      Tuple annJson st1 ->
        case traverseTT exprToJson exprs st1 of
          Tuple exprsJson st2 ->
            case traverseTT caseAlternativeToJson alts st2 of
              Tuple altsJson st3 ->
                Tuple
                  ("{\"annotation\":" <> annJson
                    <> ",\"caseAlternatives\":" <> jsonRawArray altsJson
                    <> ",\"caseExpressions\":" <> jsonRawArray exprsJson
                    <> ",\"type\":\"Case\"}"
                  )
                  st3
  Let ann binds body ->
    case annToJson ann st of
      Tuple annJson st1 ->
        case traverseTT bindToJson binds st1 of
          Tuple bindsJson st2 ->
            case exprToJson body st2 of
              Tuple bodyJson st3 ->
                Tuple
                  ("{\"annotation\":" <> annJson
                    <> ",\"binds\":" <> jsonRawArray bindsJson
                    <> ",\"expression\":" <> bodyJson
                    <> ",\"type\":\"Let\"}"
                  )
                  st3

caseAlternativeToJson :: CaseAlternative -> TypeTable -> Tuple String TypeTable
caseAlternativeToJson (CaseAlternative binders result) st =
  case traverseTT binderToJson binders st of
    Tuple bindersJson st1 ->
      case result of
        Left guards ->
          case traverseTT guardToJson guards st1 of
            Tuple gsJson st2 ->
              Tuple ("{\"binders\":" <> jsonRawArray bindersJson <> ",\"expressions\":" <> jsonRawArray gsJson <> ",\"isGuarded\":true}") st2
          where
          guardToJson (Tuple g e) s =
            case exprToJson g s of
              Tuple gJson s1 ->
                case exprToJson e s1 of
                  Tuple eJson s2 ->
                    Tuple ("{\"expression\":" <> eJson <> ",\"guard\":" <> gJson <> "}") s2
        Right e ->
          case exprToJson e st1 of
            Tuple eJson st2 ->
              Tuple ("{\"binders\":" <> jsonRawArray bindersJson <> ",\"expression\":" <> eJson <> ",\"isGuarded\":false}") st2

binderToJson :: Binder -> TypeTable -> Tuple String TypeTable
binderToJson binder st = case binder of
  NullBinder ann ->
    case annToJson ann st of
      Tuple annJson st1 ->
        Tuple ("{\"annotation\":" <> annJson <> ",\"binderType\":\"NullBinder\"}") st1
  VarBinder ann ident ->
    case annToJson ann st of
      Tuple annJson st1 ->
        Tuple ("{\"annotation\":" <> annJson <> ",\"binderType\":\"VarBinder\",\"identifier\":" <> jsonString ident <> "}") st1
  LiteralBinder ann lit ->
    case annToJson ann st of
      Tuple annJson st1 ->
        case literalToJson binderToJson lit st1 of
          Tuple litJson st2 ->
            Tuple ("{\"annotation\":" <> annJson <> ",\"binderType\":\"LiteralBinder\",\"literal\":" <> litJson <> "}") st2
  ConstructorBinder ann typeName ctorName binders ->
    case annToJson ann st of
      Tuple annJson st1 ->
        case traverseTT binderToJson binders st1 of
          Tuple bsJson st2 ->
            let cq = qualifiedToJson ctorName
            in
              Tuple
                ("{\"annotation\":" <> annJson
                  <> ",\"binderType\":\"ConstructorBinder\",\"binders\":" <> jsonRawArray bsJson
                  <> ",\"constructorName\":" <> cq
                  <> ",\"name\":" <> cq
                  <> ",\"typeName\":" <> qualifiedToJson typeName
                  <> "}"
                )
                st2
  NamedBinder ann ident b ->
    case annToJson ann st of
      Tuple annJson st1 ->
        case binderToJson b st1 of
          Tuple bJson st2 ->
            Tuple ("{\"annotation\":" <> annJson <> ",\"binder\":" <> bJson <> ",\"binderType\":\"NamedBinder\",\"identifier\":" <> jsonString ident <> "}") st2

-- | Pure JSON primitives.

jsonRawArray :: Array String -> String
jsonRawArray xs =
  if Array.null xs then "[]"
  else "[" <> Host.joinStrings "," xs <> "]"

jsonStringArray :: Array String -> String
jsonStringArray xs =
  if Array.null xs then "[]"
  else "[" <> Host.joinStrings "," (map jsonString xs) <> "]"

jsonString :: String -> String
jsonString s = "\"" <> escapeJsonString s <> "\""

escapeJsonString :: String -> String
escapeJsonString = Host.escapeJsonString
