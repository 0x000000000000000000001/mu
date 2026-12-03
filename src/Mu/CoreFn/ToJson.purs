module Mu.CoreFn.ToJson
  ( moduleToJson
  , escapeJsonString
  ) where

import Prelude

import Data.Array as Array
import Data.Char (toCharCode)
import Data.Either (Either(..))
import Data.Foldable (foldl, intercalate)
import Data.Int (hexadecimal, toStringAs)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.String as String
import Data.String.CodeUnits as CU
import Data.Tuple (Tuple(..))
import Mu.CoreFn.Types (Ann, Bind(..), Binder(..), CaseAlternative(..), ClassDecl, ConstructorType(..), CoreFnType(..), DataConstructor, DataDecl, Expr(..), Literal(..), Meta(..), Module, ModuleName, Qualified(..), SourceSpan)

type TypeTable =
  { ids :: Map CoreFnType Int
  , entries :: Map Int String
  , nextId :: Int
  }

emptyTypeTable :: TypeTable
emptyTypeTable =
  { ids: Map.empty
  , entries: Map.empty
  , nextId: 0
  }

-- | Pure state-threaded type table builder (zero monad transformer overhead).
type TT a = TypeTable -> Tuple a TypeTable

ttPure :: forall a. a -> TT a
ttPure a st = Tuple a st

ttMap :: forall a b. (a -> b) -> TT a -> TT b
ttMap f ma st = case ma st of
  Tuple a st1 -> Tuple (f a) st1

ttBind :: forall a b. TT a -> (a -> TT b) -> TT b
ttBind ma f st = case ma st of
  Tuple a st1 -> f a st1

ttTraverse :: forall a b. (a -> TT b) -> Array a -> TT (Array b)
ttTraverse f xs st0 =
  foldl
    (\(Tuple acc st) x ->
      case f x st of
        Tuple y st' -> Tuple (Array.snoc acc y) st'
    )
    (Tuple [] st0)
    xs

-- | Intern a CoreFnType into the module's typeTable, returning its integer index.
internType :: CoreFnType -> TT Int
internType ty st =
  case Map.lookup ty st.ids of
    Just tid -> Tuple tid st
    Nothing ->
      let
        tid = st.nextId
        st1 = st
          { ids = Map.insert ty tid st.ids
          , nextId = tid + 1
          }
      in
        case coreFnTypeToJson ty st1 of
          Tuple json st2 ->
            Tuple tid (st2 { entries = Map.insert tid json st2.entries })

-- | Serialize a full typed CoreFn module (`tcorefn`) into JSON.
moduleToJson :: Module -> String
moduleToJson mod =
  let
    build st0 =
      case ttTraverse bindToJson mod.decls st0 of
        Tuple declsJson st1 ->
          case ttTraverse foreignAnnToJson mod.foreigns st1 of
            Tuple foreignAnnsJson st2 ->
              case ttTraverse importToJson mod.imports st2 of
                Tuple importsJson st3 ->
                  case ttTraverse dataDeclToJson mod.dataDecls st3 of
                    Tuple dataDeclsJson st4 ->
                      case ttTraverse classDeclToJson mod.classDecls st4 of
                        Tuple classDeclsJson st5 ->
                          Tuple
                            { declsJson
                            , foreignAnnsJson
                            , importsJson
                            , dataDeclsJson
                            , classDeclsJson
                            }
                            st5
    Tuple built finalTable = build emptyTypeTable
    typeTableEntries = Array.fromFoldable (Map.values finalTable.entries)
    foreignNames = map (\(Tuple _ name) -> jsonString name) mod.foreigns
    reExportsPairs =
      map
        (\(Tuple mn idents) ->
          Tuple (intercalate "." mn) (jsonArray (map jsonString idents))
        )
        mod.reExports
  in
    jsonObject
      [ Tuple "builtWith" (jsonString mod.builtWith)
      , Tuple "classDecls" (jsonArray built.classDeclsJson)
      , Tuple "comments" "[]"
      , Tuple "dataDecls" (jsonArray built.dataDeclsJson)
      , Tuple "decls" (jsonArray built.declsJson)
      , Tuple "exports" (jsonArray (map jsonString mod.exports))
      , Tuple "foreign" (jsonArray foreignNames)
      , Tuple "foreignAnnotations" (jsonObject built.foreignAnnsJson)
      , Tuple "imports" (jsonArray built.importsJson)
      , Tuple "moduleName" (moduleNameToJson mod.moduleName)
      , Tuple "modulePath" (jsonString mod.modulePath)
      , Tuple "reExports" (jsonObject reExportsPairs)
      , Tuple "sourceSpan" (sourceSpanToJson mod.sourceSpan)
      , Tuple "typeTable" (jsonArray typeTableEntries)
      ]

foreignAnnToJson :: Tuple Ann String -> TT (Tuple String String)
foreignAnnToJson (Tuple ann ident) =
  ttMap (\annJson -> Tuple ident annJson) (annToJson ann)

importToJson :: Tuple Ann ModuleName -> TT String
importToJson (Tuple ann mn) =
  ttMap
    (\annJson ->
      jsonObject
        [ Tuple "annotation" annJson
        , Tuple "moduleName" (moduleNameToJson mn)
        ]
    )
    (annToJson ann)

dataDeclToJson :: DataDecl -> TT String
dataDeclToJson decl =
  ttMap
    (\ctorsJson ->
      jsonObject
        [ Tuple "name" (jsonString decl.name)
        , Tuple "typeName" (jsonString decl.name)
        , Tuple "vars" (jsonArray (map jsonString decl.typeVars))
        , Tuple "typeVars" (jsonArray (map jsonString decl.typeVars))
        , Tuple "constructors" (jsonArray ctorsJson)
        ]
    )
    (ttTraverse dataConstructorToJson decl.constructors)

dataConstructorToJson :: DataConstructor -> TT String
dataConstructorToJson ctor =
  ttMap
    (\fieldIds ->
      let arr = jsonArray (map show fieldIds)
      in
        jsonObject
          [ Tuple "name" (jsonString ctor.name)
          , Tuple "constructorName" (jsonString ctor.name)
          , Tuple "fields" arr
          , Tuple "fieldTypes" arr
          ]
    )
    (ttTraverse internType ctor.fields)

classDeclToJson :: ClassDecl -> TT String
classDeclToJson cls =
  ttBind (ttTraverse constraintToJson cls.superclasses) \supersJson ->
    ttMap
      (\methodsJson ->
        jsonObject
          [ Tuple "name" (jsonString cls.name)
          , Tuple "vars" (jsonArray (map jsonString cls.typeVars))
          , Tuple "superclasses" (jsonArray supersJson)
          , Tuple "methods" (jsonArray methodsJson)
          ]
      )
      (ttTraverse methodToJson cls.methods)
  where
  methodToJson (Tuple name ty) =
    ttMap
      (\tid ->
        jsonObject
          [ Tuple "name" (jsonString name)
          , Tuple "type" (show tid)
          ]
      )
      (internType ty)

constraintToJson :: Tuple (Array String) (Array CoreFnType) -> TT String
constraintToJson (Tuple fqn args) =
  ttMap
    (\argIds ->
      jsonObject
        [ Tuple "fqn" (jsonArray (map jsonString fqn))
        , Tuple "args" (jsonArray (map show argIds))
        ]
    )
    (ttTraverse internType args)

coreFnTypeToJson :: CoreFnType -> TT String
coreFnTypeToJson = case _ of
  CFInt -> ttPure (jsonObject [ Tuple "type" (jsonString "Int") ])
  CFNumber -> ttPure (jsonObject [ Tuple "type" (jsonString "Number") ])
  CFString -> ttPure (jsonObject [ Tuple "type" (jsonString "String") ])
  CFBoolean -> ttPure (jsonObject [ Tuple "type" (jsonString "Boolean") ])
  CFChar -> ttPure (jsonObject [ Tuple "type" (jsonString "Char") ])
  CFUnit -> ttPure (jsonObject [ Tuple "type" (jsonString "Unit") ])
  CFAny -> ttPure (jsonObject [ Tuple "type" (jsonString "Any") ])
  CFTypeLevelString s ->
    ttPure
      (jsonObject
        [ Tuple "type" (jsonString "TypeLevelString")
        , Tuple "value" (jsonString s)
        ]
      )
  CFArray elemTy ->
    ttMap
      (\eid ->
        jsonObject
          [ Tuple "type" (jsonString "Array")
          , Tuple "element" (show eid)
          ]
      )
      (internType elemTy)
  CFTypeVar name ->
    ttPure
      (jsonObject
        [ Tuple "type" (jsonString "TypeVar")
        , Tuple "name" (jsonString name)
        ]
      )
  CFAdt fqn args ->
    ttMap
      (\argIds ->
        jsonObject
          [ Tuple "type" (jsonString "Adt")
          , Tuple "fqn" (jsonArray (map jsonString fqn))
          , Tuple "args" (jsonArray (map show argIds))
          ]
      )
      (ttTraverse internType args)
  CFTypeApp ctor args ->
    ttBind (internType ctor) \cid ->
      ttMap
        (\argIds ->
          jsonObject
            [ Tuple "type" (jsonString "TypeApp")
            , Tuple "constructor" (show cid)
            , Tuple "args" (jsonArray (map show argIds))
            ]
        )
        (ttTraverse internType args)
  CFFunc args ret ->
    ttBind (ttTraverse internType args) \argIds ->
      ttMap
        (\retId ->
          jsonObject
            [ Tuple "type" (jsonString "Func")
            , Tuple "args" (jsonArray (map show argIds))
            , Tuple "ret" (show retId)
            ]
        )
        (internType ret)
  CFRow fields mTail ->
    ttBind (ttTraverse rowFieldToJson fields) \fieldsJson ->
      ttMap
        (\tailJson ->
          jsonObject
            [ Tuple "type" (jsonString "Row")
            , Tuple "fields" (jsonArray fieldsJson)
            , Tuple "tail" tailJson
            ]
        )
        (case mTail of
          Nothing -> ttPure "null"
          Just t -> ttMap show (internType t)
        )
    where
    rowFieldToJson (Tuple label ty) =
      ttMap
        (\tid ->
          jsonObject
            [ Tuple "label" (jsonString label)
            , Tuple "type" (show tid)
            ]
        )
        (internType ty)
  CFRecord row ->
    ttMap
      (\rid ->
        jsonObject
          [ Tuple "type" (jsonString "Record")
          , Tuple "row" (show rid)
          ]
      )
      (internType row)
  CFForAll vars body ->
    ttMap
      (\bid ->
        jsonObject
          [ Tuple "type" (jsonString "ForAll")
          , Tuple "vars" (jsonArray (map jsonString vars))
          , Tuple "body" (show bid)
          ]
      )
      (internType body)
  CFConstrainedType constraints body ->
    ttBind (ttTraverse constraintToJson constraints) \csJson ->
      ttMap
        (\bid ->
          jsonObject
            [ Tuple "type" (jsonString "ConstrainedType")
            , Tuple "constraints" (jsonArray csJson)
            , Tuple "body" (show bid)
            ]
        )
        (internType body)

annToJson :: Ann -> TT String
annToJson ann =
  ttMap
    (\typeJson ->
      jsonObject
        [ Tuple "meta" (case ann.meta of
            Nothing -> "null"
            Just m -> metaToJson m)
        , Tuple "sourceSpan" (sourceSpanToJson ann.sourceSpan)
        , Tuple "type" typeJson
        ]
    )
    (case ann.typ of
      Nothing -> ttPure "null"
      Just ty -> ttMap show (internType ty)
    )

metaToJson :: Meta -> String
metaToJson = case _ of
  IsConstructor ct idents ->
    jsonObject
      [ Tuple "metaType" (jsonString "IsConstructor")
      , Tuple "constructorType" (jsonString (case ct of
          ProductType -> "ProductType"
          SumType -> "SumType"))
      , Tuple "identifiers" (jsonArray (map jsonString idents))
      ]
  IsNewtype -> jsonObject [ Tuple "metaType" (jsonString "IsNewtype") ]
  IsTypeClassConstructor -> jsonObject [ Tuple "metaType" (jsonString "IsTypeClassConstructor") ]
  IsForeign -> jsonObject [ Tuple "metaType" (jsonString "IsForeign") ]
  IsWhere -> jsonObject [ Tuple "metaType" (jsonString "IsWhere") ]
  IsSyntheticApp -> jsonObject [ Tuple "metaType" (jsonString "IsSyntheticApp") ]

sourceSpanToJson :: SourceSpan -> String
sourceSpanToJson sp =
  jsonObject
    [ Tuple "end" ("[" <> show sp.end.line <> "," <> show sp.end.column <> "]")
    , Tuple "start" ("[" <> show sp.start.line <> "," <> show sp.start.column <> "]")
    ]

moduleNameToJson :: ModuleName -> String
moduleNameToJson parts = jsonArray (map jsonString parts)

qualifiedToJson :: Qualified String -> String
qualifiedToJson (Qualified mMod ident) = case mMod of
  Nothing ->
    jsonObject [ Tuple "identifier" (jsonString ident) ]
  Just mn ->
    jsonObject
      [ Tuple "identifier" (jsonString ident)
      , Tuple "moduleName" (moduleNameToJson mn)
      ]

bindToJson :: Bind -> TT String
bindToJson = case _ of
  NonRec ann ident expr ->
    ttBind (annToJson ann) \annJson ->
      ttMap
        (\exprJson ->
          jsonObject
            [ Tuple "annotation" annJson
            , Tuple "bindType" (jsonString "NonRec")
            , Tuple "expression" exprJson
            , Tuple "identifier" (jsonString ident)
            ]
        )
        (exprToJson expr)
  Rec binds ->
    ttMap
      (\bsJson ->
        jsonObject
          [ Tuple "bindType" (jsonString "Rec")
          , Tuple "binds" (jsonArray bsJson)
          ]
      )
      (ttTraverse recItem binds)
    where
    recItem b =
      ttBind (annToJson b.ann) \annJson ->
        ttMap
          (\exprJson ->
            jsonObject
              [ Tuple "annotation" annJson
              , Tuple "expression" exprJson
              , Tuple "identifier" (jsonString b.ident)
              ]
          )
          (exprToJson b.expr)

literalToJson :: forall a. (a -> TT String) -> Literal a -> TT String
literalToJson f = case _ of
  IntLiteral n ->
    ttPure
      (jsonObject
        [ Tuple "literalType" (jsonString "IntLiteral")
        , Tuple "value" (show n)
        ]
      )
  NumberLiteral n ->
    ttPure
      (jsonObject
        [ Tuple "literalType" (jsonString "NumberLiteral")
        , Tuple "value" (show n)
        ]
      )
  StringLiteral s ->
    ttPure
      (jsonObject
        [ Tuple "literalType" (jsonString "StringLiteral")
        , Tuple "value" (jsonString s)
        ]
      )
  CharLiteral c ->
    ttPure
      (jsonObject
        [ Tuple "literalType" (jsonString "CharLiteral")
        , Tuple "value" (jsonString (CU.singleton c))
        ]
      )
  BooleanLiteral b ->
    ttPure
      (jsonObject
        [ Tuple "literalType" (jsonString "BooleanLiteral")
        , Tuple "value" (if b then "true" else "false")
        ]
      )
  ArrayLiteral xs ->
    ttMap
      (\xsJson ->
        jsonObject
          [ Tuple "literalType" (jsonString "ArrayLiteral")
          , Tuple "value" (jsonArray xsJson)
          ]
      )
      (ttTraverse f xs)
  ObjectLiteral fs ->
    ttMap
      (\fsJson ->
        jsonObject
          [ Tuple "literalType" (jsonString "ObjectLiteral")
          , Tuple "value" (jsonArray fsJson)
          ]
      )
      (ttTraverse pairJson fs)
    where
    pairJson (Tuple k v) =
      ttMap (\vJson -> "[" <> jsonString k <> "," <> vJson <> "]") (f v)

exprToJson :: Expr -> TT String
exprToJson = case _ of
  Var ann q ->
    ttMap
      (\annJson ->
        jsonObject
          [ Tuple "annotation" annJson
          , Tuple "type" (jsonString "Var")
          , Tuple "value" (qualifiedToJson q)
          ]
      )
      (annToJson ann)
  Literal ann lit ->
    ttBind (annToJson ann) \annJson ->
      ttMap
        (\litJson ->
          jsonObject
            [ Tuple "annotation" annJson
            , Tuple "type" (jsonString "Literal")
            , Tuple "value" litJson
            ]
        )
        (literalToJson exprToJson lit)
  Constructor ann typeName ctorName fields ->
    ttMap
      (\annJson ->
        let fs = jsonArray (map jsonString fields)
        in
          jsonObject
            [ Tuple "annotation" annJson
            , Tuple "constructorName" (jsonString ctorName)
            , Tuple "fieldNames" fs
            , Tuple "fields" fs
            , Tuple "name" (jsonString ctorName)
            , Tuple "type" (jsonString "Constructor")
            , Tuple "typeName" (jsonString typeName)
            ]
      )
      (annToJson ann)
  Accessor ann field expr ->
    ttBind (annToJson ann) \annJson ->
      ttMap
        (\exprJson ->
          jsonObject
            [ Tuple "annotation" annJson
            , Tuple "expression" exprJson
            , Tuple "fieldName" (jsonString field)
            , Tuple "type" (jsonString "Accessor")
            ]
        )
        (exprToJson expr)
  ObjectUpdate ann expr mCopy updates ->
    ttBind (annToJson ann) \annJson ->
      ttBind (exprToJson expr) \exprJson ->
        ttMap
          (\updatesJson ->
            jsonObject
              [ Tuple "annotation" annJson
              , Tuple "copy" (case mCopy of
                  Nothing -> "null"
                  Just ks -> jsonArray (map jsonString ks))
              , Tuple "expression" exprJson
              , Tuple "type" (jsonString "ObjectUpdate")
              , Tuple "updates" (jsonArray updatesJson)
              ]
          )
          (ttTraverse (\(Tuple k v) -> ttMap (\vj -> "[" <> jsonString k <> "," <> vj <> "]") (exprToJson v)) updates)
  Abs ann arg body ->
    ttBind (annToJson ann) \annJson ->
      ttMap
        (\bodyJson ->
          jsonObject
            [ Tuple "annotation" annJson
            , Tuple "argument" (jsonString arg)
            , Tuple "body" bodyJson
            , Tuple "type" (jsonString "Abs")
            ]
        )
        (exprToJson body)
  App ann fn arg ->
    ttBind (annToJson ann) \annJson ->
      ttBind (exprToJson fn) \fnJson ->
        ttMap
          (\argJson ->
            jsonObject
              [ Tuple "abstraction" fnJson
              , Tuple "annotation" annJson
              , Tuple "argument" argJson
              , Tuple "type" (jsonString "App")
              ]
          )
          (exprToJson arg)
  TypeApp ann expr ty ->
    ttBind (annToJson ann) \annJson ->
      ttBind (exprToJson expr) \exprJson ->
        ttMap
          (\tid ->
            jsonObject
              [ Tuple "annotation" annJson
              , Tuple "expression" exprJson
              , Tuple "type" (jsonString "TypeApp")
              , Tuple "typeArgument" (show tid)
              ]
          )
          (internType ty)
  Case ann exprs alts ->
    ttBind (annToJson ann) \annJson ->
      ttBind (ttTraverse exprToJson exprs) \exprsJson ->
        ttMap
          (\altsJson ->
            jsonObject
              [ Tuple "annotation" annJson
              , Tuple "caseAlternatives" (jsonArray altsJson)
              , Tuple "caseExpressions" (jsonArray exprsJson)
              , Tuple "type" (jsonString "Case")
              ]
          )
          (ttTraverse caseAlternativeToJson alts)
  Let ann binds body ->
    ttBind (annToJson ann) \annJson ->
      ttBind (ttTraverse bindToJson binds) \bindsJson ->
        ttMap
          (\bodyJson ->
            jsonObject
              [ Tuple "annotation" annJson
              , Tuple "binds" (jsonArray bindsJson)
              , Tuple "expression" bodyJson
              , Tuple "type" (jsonString "Let")
              ]
          )
          (exprToJson body)

caseAlternativeToJson :: CaseAlternative -> TT String
caseAlternativeToJson (CaseAlternative binders result) =
  ttBind (ttTraverse binderToJson binders) \bindersJson ->
    case result of
      Left guards ->
        ttMap
          (\gsJson ->
            jsonObject
              [ Tuple "binders" (jsonArray bindersJson)
              , Tuple "expressions" (jsonArray gsJson)
              , Tuple "isGuarded" "true"
              ]
          )
          (ttTraverse guardToJson guards)
        where
        guardToJson (Tuple g e) =
          ttBind (exprToJson g) \gJson ->
            ttMap
              (\eJson ->
                jsonObject
                  [ Tuple "expression" eJson
                  , Tuple "guard" gJson
                  ]
              )
              (exprToJson e)
      Right expr ->
        ttMap
          (\eJson ->
            jsonObject
              [ Tuple "binders" (jsonArray bindersJson)
              , Tuple "expression" eJson
              , Tuple "isGuarded" "false"
              ]
          )
          (exprToJson expr)

binderToJson :: Binder -> TT String
binderToJson = case _ of
  NullBinder ann ->
    ttMap
      (\annJson ->
        jsonObject
          [ Tuple "annotation" annJson
          , Tuple "binderType" (jsonString "NullBinder")
          ]
      )
      (annToJson ann)
  VarBinder ann ident ->
    ttMap
      (\annJson ->
        jsonObject
          [ Tuple "annotation" annJson
          , Tuple "binderType" (jsonString "VarBinder")
          , Tuple "identifier" (jsonString ident)
          ]
      )
      (annToJson ann)
  LiteralBinder ann lit ->
    ttBind (annToJson ann) \annJson ->
      ttMap
        (\litJson ->
          jsonObject
            [ Tuple "annotation" annJson
            , Tuple "binderType" (jsonString "LiteralBinder")
            , Tuple "literal" litJson
            ]
        )
        (literalToJson binderToJson lit)
  ConstructorBinder ann typeName ctorName binders ->
    ttBind (annToJson ann) \annJson ->
      ttMap
        (\bsJson ->
          let cq = qualifiedToJson ctorName
          in
            jsonObject
              [ Tuple "annotation" annJson
              , Tuple "binderType" (jsonString "ConstructorBinder")
              , Tuple "binders" (jsonArray bsJson)
              , Tuple "constructorName" cq
              , Tuple "name" cq
              , Tuple "typeName" (qualifiedToJson typeName)
              ]
        )
        (ttTraverse binderToJson binders)
  NamedBinder ann ident binder ->
    ttBind (annToJson ann) \annJson ->
      ttMap
        (\bJson ->
          jsonObject
            [ Tuple "annotation" annJson
            , Tuple "binder" bJson
            , Tuple "binderType" (jsonString "NamedBinder")
            , Tuple "identifier" (jsonString ident)
            ]
        )
        (binderToJson binder)

-- | Pure JSON primitives.

jsonArray :: Array String -> String
jsonArray xs = "[" <> intercalate "," xs <> "]"

jsonObject :: Array (Tuple String String) -> String
jsonObject kvs =
  "{" <> intercalate "," (map (\(Tuple k v) -> jsonString k <> ":" <> v) kvs) <> "}"

jsonString :: String -> String
jsonString s = "\"" <> escapeJsonString s <> "\""

escapeJsonString :: String -> String
escapeJsonString s =
  String.joinWith "" (map escapeChar (CU.toCharArray s))
  where
  escapeChar c = case c of
    '"' -> "\\\""
    '\\' -> "\\\\"
    '\n' -> "\\n"
    '\r' -> "\\r"
    '\t' -> "\\t"
    _ ->
      let code = toCharCode c
      in
        if code < 32 then
          let hex = toStringAs hexadecimal code
          in "\\u" <> (if CU.length hex == 1 then "000" else "00") <> hex
        else
          CU.singleton c
