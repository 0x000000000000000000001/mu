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
  ) where

import Prelude

import Data.Either (Either)
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple)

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
