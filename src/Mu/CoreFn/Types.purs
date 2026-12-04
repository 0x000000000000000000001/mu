module Mu.CoreFn.Types
  ( SourcePos
  , SourceSpan
  , ModuleName
  , Qualified(..)
  , CoreFnType(..)
  , ConstructorType(..)
  , Meta(..)
  , BindingUsage
  , VariableUse
  , UsageInfo
  , Ann
  , Literal(..)
  , Expr(..)
  , Bind(..)
  , Binder(..)
  , CaseAlternative(..)
  , DataConstructor
  , DataDecl
  , ClassDecl
  , Module
  , emptySpan
  , emptyAnn
  , typedAnn
  , NewtypeCFInfo
  , unwrapNewtypesInModule
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))

type SourcePos =
  { line :: Int
  , column :: Int
  }

type SourceSpan =
  { name :: String
  , start :: SourcePos
  , end :: SourcePos
  }

type ModuleName = Array String

data Qualified a = Qualified (Maybe ModuleName) a

derive instance Eq a => Eq (Qualified a)
derive instance Ord a => Ord (Qualified a)

-- | Exact mirror of `Language.PureScript.CoreFn.Ann.CoreFnType` (TAST v1/v2/v3).
data CoreFnType
  = CFInt
  | CFNumber
  | CFString
  | CFBoolean
  | CFChar
  | CFUnit
  | CFAny
  | CFTypeLevelString String
  | CFArray CoreFnType
  | CFTypeVar String
  | CFAdt (Array String) (Array CoreFnType)
  | CFTypeApp CoreFnType (Array CoreFnType)
  | CFFunc (Array CoreFnType) CoreFnType
  | CFRow (Array (Tuple String CoreFnType)) (Maybe CoreFnType)
  | CFRecord CoreFnType
  | CFForAll (Array String) CoreFnType
  | CFConstrainedType (Array (Tuple (Array String) (Array CoreFnType))) CoreFnType

derive instance Eq CoreFnType
derive instance Ord CoreFnType

data ConstructorType
  = ProductType
  | SumType

derive instance Eq ConstructorType
derive instance Ord ConstructorType

data Meta
  = IsConstructor ConstructorType (Array String)
  | IsNewtype
  | IsTypeClassConstructor
  | IsForeign
  | IsWhere
  | IsSyntheticApp

derive instance Eq Meta
derive instance Ord Meta

type BindingUsage =
  { bindingId :: Int
  , maxUses :: Maybe Int
  , hasEscapingUseContext :: Maybe Boolean
  }

type VariableUse =
  { bindingId :: Int
  , lastLocalUse :: Boolean
  }

type UsageInfo =
  { bindingUsage :: Maybe BindingUsage
  , variableUse :: Maybe VariableUse
  }

type Ann =
  { sourceSpan :: SourceSpan
  , typ :: Maybe CoreFnType
  , meta :: Maybe Meta
  , usage :: Maybe UsageInfo
  }

data Literal a
  = IntLiteral Int
  | NumberLiteral Number
  | StringLiteral String
  | CharLiteral Char
  | BooleanLiteral Boolean
  | ArrayLiteral (Array a)
  | ObjectLiteral (Array (Tuple String a))

data Expr
  = Var Ann (Qualified String)
  | Literal Ann (Literal Expr)
  | Constructor Ann String String (Array String)
  | Accessor Ann String Expr
  | ObjectUpdate Ann Expr (Maybe (Array String)) (Array (Tuple String Expr))
  | Abs Ann String Expr
  | App Ann Expr Expr
  | TypeApp Ann Expr CoreFnType
  | Case Ann (Array Expr) (Array CaseAlternative)
  | Let Ann (Array Bind) Expr

data Bind
  = NonRec Ann String Expr
  | Rec (Array { ann :: Ann, ident :: String, expr :: Expr })

data Binder
  = NullBinder Ann
  | LiteralBinder Ann (Literal Binder)
  | VarBinder Ann String
  | ConstructorBinder Ann (Qualified String) (Qualified String) (Array Binder)
  | NamedBinder Ann String Binder

data CaseAlternative = CaseAlternative
  (Array Binder)
  (Either (Array (Tuple Expr Expr)) Expr)

type DataConstructor =
  { name :: String
  , fields :: Array CoreFnType
  }

type DataDecl =
  { name :: String
  , typeVars :: Array String
  , constructors :: Array DataConstructor
  }

type ClassDecl =
  { name :: String
  , typeVars :: Array String
  , superclasses :: Array (Tuple (Array String) (Array CoreFnType))
  , methods :: Array (Tuple String CoreFnType)
  }

type Module =
  { sourceSpan :: SourceSpan
  , moduleName :: ModuleName
  , modulePath :: String
  , imports :: Array (Tuple Ann ModuleName)
  , exports :: Array String
  , reExports :: Array (Tuple ModuleName (Array String))
  , foreigns :: Array (Tuple Ann String)
  , decls :: Array Bind
  , dataDecls :: Array DataDecl
  , classDecls :: Array ClassDecl
  , builtWith :: String
  }

emptySpan :: SourceSpan
emptySpan =
  { name: ""
  , start: { line: 0, column: 0 }
  , end: { line: 0, column: 0 }
  }

emptyAnn :: SourceSpan -> Ann
emptyAnn sourceSpan =
  { sourceSpan
  , typ: Nothing
  , meta: Nothing
  , usage: Nothing
  }

typedAnn :: SourceSpan -> CoreFnType -> Maybe Meta -> Ann
typedAnn sourceSpan ty meta =
  { sourceSpan
  , typ: Just ty
  , meta
  , usage: Nothing
  }

type NewtypeCFInfo =
  { fqn :: Array String
  , typeVars :: Array String
  , body :: CoreFnType
  }

-- | Unwrap newtypes inside all emitted `CoreFnType` annotations (`decls`, `dataDecls`,
-- | `classDecls`, `foreigns`), matching Haskell `purs`'s `simplifyType` TAST contract
-- | (preserving `Effect.Aff.Compat.EffectFnAff` and terminating on recursive newtypes).
unwrapNewtypesInModule :: Map (Array String) NewtypeCFInfo -> Module -> Module
unwrapNewtypesInModule ntMap mod =
  if Map.size ntMap == 0 then mod
  else
    mod
      { foreigns = map (\(Tuple a n) -> Tuple (uAnn a) n) mod.foreigns
      , decls = map uBind mod.decls
      , dataDecls = map uDataDecl mod.dataDecls
      , classDecls = map uClassDecl mod.classDecls
      }
  where
  uTy :: CoreFnType -> CoreFnType
  uTy = goTy []

  uAnn :: Ann -> Ann
  uAnn a = case a.typ of
    Nothing -> a
    Just t -> a { typ = Just (uTy t) }

  uDataDecl :: DataDecl -> DataDecl
  uDataDecl d =
    d { constructors = map (\c -> c { fields = map uTy c.fields }) d.constructors }

  uClassDecl :: ClassDecl -> ClassDecl
  uClassDecl c =
    c
      { superclasses = map (\(Tuple fqn args) -> Tuple fqn (map uTy args)) c.superclasses
      , methods = map (\(Tuple n t) -> Tuple n (uTy t)) c.methods
      }

  uBind :: Bind -> Bind
  uBind = case _ of
    NonRec a id e -> NonRec (uAnn a) id (uExpr e)
    Rec bs -> Rec (map (\b -> b { ann = uAnn b.ann, expr = uExpr b.expr }) bs)

  uExpr :: Expr -> Expr
  uExpr = case _ of
    Literal a lit -> Literal (uAnn a) (uLit uExpr lit)
    Constructor a tn cn fs -> Constructor (uAnn a) tn cn fs
    Accessor a f e -> Accessor (uAnn a) f (uExpr e)
    ObjectUpdate a e cp upds -> ObjectUpdate (uAnn a) (uExpr e) cp (map (\(Tuple k v) -> Tuple k (uExpr v)) upds)
    Abs a p b -> Abs (uAnn a) p (uExpr b)
    App a f x -> App (uAnn a) (uExpr f) (uExpr x)
    TypeApp a e t -> TypeApp (uAnn a) (uExpr e) (uTy t)
    Var a q -> Var (uAnn a) q
    Case a scs alts -> Case (uAnn a) (map uExpr scs) (map uAlt alts)
    Let a bs b -> Let (uAnn a) (map uBind bs) (uExpr b)

  uAlt :: CaseAlternative -> CaseAlternative
  uAlt (CaseAlternative bs res) =
    CaseAlternative (map uBinder bs)
      (case res of
        Right e -> Right (uExpr e)
        Left gs -> Left (map (\(Tuple g e) -> Tuple (uExpr g) (uExpr e)) gs)
      )

  uBinder :: Binder -> Binder
  uBinder = case _ of
    NullBinder a -> NullBinder (uAnn a)
    VarBinder a id -> VarBinder (uAnn a) id
    LiteralBinder a lit -> LiteralBinder (uAnn a) (uLit uBinder lit)
    ConstructorBinder a tn cn bs -> ConstructorBinder (uAnn a) tn cn (map uBinder bs)
    NamedBinder a id b -> NamedBinder (uAnn a) id (uBinder b)

  uLit :: forall a. (a -> a) -> Literal a -> Literal a
  uLit f = case _ of
    ArrayLiteral xs -> ArrayLiteral (map f xs)
    ObjectLiteral kvs -> ObjectLiteral (map (\(Tuple k v) -> Tuple k (f v)) kvs)
    other -> other

  cfTypeSize :: CoreFnType -> Int
  cfTypeSize = case _ of
    CFArray t -> 1 + cfTypeSize t
    CFAdt _ args -> 1 + foldl (\s t -> s + cfTypeSize t) 0 args
    CFTypeApp c args -> 1 + cfTypeSize c + foldl (\s t -> s + cfTypeSize t) 0 args
    CFFunc args ret -> 1 + cfTypeSize ret + foldl (\s t -> s + cfTypeSize t) 0 args
    CFRecord r -> 1 + cfTypeSize r
    CFRow fs mTail ->
      1 + foldl (\s (Tuple _ t) -> s + cfTypeSize t) 0 fs
        + (case mTail of
            Nothing -> 0
            Just tl -> cfTypeSize tl
          )
    CFForAll _ b -> 1 + cfTypeSize b
    CFConstrainedType cs b ->
      1 + cfTypeSize b + foldl (\s (Tuple _ as) -> s + foldl (\s2 t -> s2 + cfTypeSize t) 0 as) 0 cs
    _ -> 1

  argsSize :: Array CoreFnType -> Int
  argsSize = foldl (\s t -> s + cfTypeSize t) 0

  isRecursive :: Array String -> Int -> Array (Tuple (Array String) Int) -> Boolean
  isRecursive fqn sz =
    Array.any (\(Tuple seenFqn seenSz) -> seenFqn == fqn && sz >= seenSz)

  substCF :: Map String CoreFnType -> CoreFnType -> CoreFnType
  substCF sub = goS sub
    where
    goS m = case _ of
      CFTypeVar v -> case Map.lookup v m of
        Just t -> t
        Nothing -> CFTypeVar v
      CFArray t -> CFArray (goS m t)
      CFAdt fqn args -> CFAdt fqn (map (goS m) args)
      CFTypeApp c args -> applyExtraCF (goS m c) (map (goS m) args)
      CFFunc args ret -> mkCFFunc (map (goS m) args) (goS m ret)
      CFRecord r -> CFRecord (goS m r)
      CFRow fs mTail ->
        let
          fs' = map (\(Tuple k v) -> Tuple k (goS m v)) fs
        in
          case map (goS m) mTail of
            Just (CFRow more deep) -> CFRow (fs' <> more) deep
            other -> CFRow fs' other
      CFForAll vs b ->
        let m' = foldl (\acc v -> Map.delete v acc) m vs
        in CFForAll vs (goS m' b)
      CFConstrainedType cs b ->
        CFConstrainedType (map (\(Tuple q as) -> Tuple q (map (goS m) as)) cs) (goS m b)
      other -> other

  mkCFFunc :: Array CoreFnType -> CoreFnType -> CoreFnType
  mkCFFunc args ret = case ret of
    CFFunc more ret2 -> CFFunc (args <> more) ret2
    _ -> CFFunc args ret

  applyExtraCF :: CoreFnType -> Array CoreFnType -> CoreFnType
  applyExtraCF base extra =
    if Array.null extra then base
    else case base of
      CFAdt fqn args ->
        let allArgs = args <> extra
        in
          if fqn == [ "Prim", "Array" ] then
            case allArgs of
              [ e ] -> CFArray e
              _ -> CFAdt fqn allArgs
          else if fqn == [ "Prim", "Function" ] then
            case allArgs of
              [ a, b ] -> mkCFFunc [ a ] b
              _ -> CFAdt fqn allArgs
          else if fqn == [ "Prim", "Record" ] then
            case allArgs of
              [ r ] -> CFRecord r
              _ -> CFAdt fqn allArgs
          else
            CFAdt fqn allArgs
      CFTypeApp h args -> CFTypeApp h (args <> extra)
      other -> CFTypeApp other extra

  goTy :: Array (Tuple (Array String) Int) -> CoreFnType -> CoreFnType
  goTy visited = case _ of
    CFAdt fqn args ->
      if fqn == [ "Effect", "Aff", "Compat", "EffectFnAff" ] then
        CFAdt fqn (map (goTy visited) args)
      else case Map.lookup fqn ntMap of
        Just nt | Array.length args >= Array.length nt.typeVars ->
          let
            nVars = Array.length nt.typeVars
            sz = argsSize (Array.take nVars args)
          in
            if isRecursive fqn sz visited then
              CFAdt fqn (map (goTy visited) args)
            else
              let
                sub = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip nt.typeVars (Array.take nVars args))
                remArgs = Array.drop nVars args
                unwrapped = applyExtraCF (substCF sub nt.body) remArgs
              in
                goTy (Array.cons (Tuple fqn sz) visited) unwrapped
        _ ->
          CFAdt fqn (map (goTy visited) args)
    CFArray t -> CFArray (goTy visited t)
    CFTypeApp c args -> applyExtraCF (goTy visited c) (map (goTy visited) args)
    CFFunc args ret -> mkCFFunc (map (goTy visited) args) (goTy visited ret)
    CFRecord r -> CFRecord (goTy visited r)
    CFRow fs mTail ->
      let fs' = map (\(Tuple k v) -> Tuple k (goTy visited v)) fs
      in case map (goTy visited) mTail of
        Just (CFRow more deep) -> CFRow (fs' <> more) deep
        other -> CFRow fs' other
    CFForAll vs b -> CFForAll vs (goTy visited b)
    CFConstrainedType cs b ->
      CFConstrainedType (map (\(Tuple q as) -> Tuple q (map (goTy visited) as)) cs) (goTy visited b)
    other -> other
