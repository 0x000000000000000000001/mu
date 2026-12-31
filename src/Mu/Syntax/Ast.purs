module Mu.Syntax.Ast
  ( SurfaceModule
  , ExportItem(..)
  , ImportItem(..)
  , ImportDecl
  , DataCtorDecl
  , Associativity(..)
  , FunDep
  , TypeVarBinder
  , ConstraintExpr
  , ClassMemberDecl
  , InstanceMethodDecl
  , Decl(..)
  , TypeExpr(..)
  , SurfaceBinder(..)
  , BinderOpSegment
  , CaseBranch
  , LetBinding(..)
  , DoStmt(..)
  , OpSegment
  , SurfaceExpr(..)
  ) where

import Prelude

import Data.Maybe (Maybe)
import Data.Tuple (Tuple)
import Mu.CoreFn.Types (Comment, ModuleName, SourceSpan)

type SurfaceModule =
  { span :: SourceSpan
  , name :: ModuleName
  , exports :: Maybe (Array ExportItem)
  , imports :: Array ImportDecl
  , decls :: Array Decl
  , comments :: Array Comment
  }

data ExportItem
  = ExportValue String
  | ExportOp String
  | ExportTypeOp String
  | ExportType String (Maybe (Array String)) -- Nothing = type only, Just [] = (..), Just xs = specific ctors
  | ExportClass String
  | ExportModule ModuleName

data ImportItem
  = ImportValue String
  | ImportOp String
  | ImportTypeOp String
  | ImportType String (Maybe (Array String)) -- Nothing = type only, Just [] = (..), Just xs = specific ctors
  | ImportClass String

type ImportDecl =
  { span :: SourceSpan
  , moduleName :: ModuleName
  , hiding :: Boolean
  , items :: Maybe (Array ImportItem)
  , alias :: Maybe ModuleName
  }

type DataCtorDecl =
  { span :: SourceSpan
  , name :: String
  , fields :: Array TypeExpr
  }

data Associativity
  = InfixNone
  | InfixLeft
  | InfixRight

derive instance Eq Associativity

type FunDep =
  { lhs :: Array String
  , rhs :: Array String
  }

type TypeVarBinder =
  { name :: String
  , visible :: Boolean
  }

type ConstraintExpr =
  { span :: SourceSpan
  , classMod :: Maybe ModuleName
  , className :: String
  , args :: Array TypeExpr
  }

type ClassMemberDecl =
  { span :: SourceSpan
  , name :: String
  , ty :: TypeExpr
  }

type InstanceMethodDecl =
  { span :: SourceSpan
  , name :: String
  , params :: Array SurfaceBinder
  , body :: SurfaceExpr
  , whereBinds :: Array LetBinding
  }

data Decl
  = DeclForeignImport SourceSpan String TypeExpr
  | DeclForeignData SourceSpan String TypeExpr
  | DeclKindSig SourceSpan String TypeExpr
  | DeclData SourceSpan String (Array String) (Array DataCtorDecl)
  | DeclNewtype SourceSpan String (Array String) String TypeExpr
  | DeclTypeSynonym SourceSpan String (Array String) TypeExpr
  | DeclClass SourceSpan (Array ConstraintExpr) String (Array String) (Array FunDep) (Array ClassMemberDecl)
  | DeclInstance SourceSpan Boolean String (Array ConstraintExpr) (Maybe ModuleName) String (Array TypeExpr) (Array InstanceMethodDecl)
  | DeclDerive SourceSpan Boolean Boolean String (Array ConstraintExpr) (Maybe ModuleName) String (Array TypeExpr)
  | DeclFixity SourceSpan Boolean Associativity Int (Maybe ModuleName) String String
  | DeclTypeSig SourceSpan String TypeExpr
  | DeclValue SourceSpan String (Array SurfaceBinder) SurfaceExpr (Array LetBinding)

data TypeExpr
  = TyCon SourceSpan (Maybe ModuleName) String
  | TyVar SourceSpan String
  | TyString SourceSpan String
  | TyInt SourceSpan String
  | TyWildcard SourceSpan
  | TyApp SourceSpan TypeExpr TypeExpr
  | TyOp SourceSpan TypeExpr (Maybe ModuleName) String TypeExpr
  | TyKinded SourceSpan TypeExpr TypeExpr
  | TyArrow SourceSpan TypeExpr TypeExpr
  | TyForall SourceSpan (Array TypeVarBinder) TypeExpr
  | TyConstrained SourceSpan (Array ConstraintExpr) TypeExpr
  | TyRecord SourceSpan (Array (Tuple String TypeExpr)) (Maybe TypeExpr)
  | TyRow SourceSpan (Array (Tuple String TypeExpr)) (Maybe TypeExpr)

type BinderOpSegment =
  { span :: SourceSpan
  , modName :: Maybe ModuleName
  , op :: String
  , rhs :: SurfaceBinder
  }

data SurfaceBinder
  = PatWildcard SourceSpan
  | PatVar SourceSpan String
  | PatInt SourceSpan Int
  | PatNumber SourceSpan Number
  | PatString SourceSpan String
  | PatChar SourceSpan Char
  | PatBool SourceSpan Boolean
  | PatCtor SourceSpan (Maybe ModuleName) String (Array SurfaceBinder)
  | PatNamed SourceSpan String SurfaceBinder
  | PatArray SourceSpan (Array SurfaceBinder)
  | PatRecord SourceSpan (Array (Tuple String SurfaceBinder))
  | PatOpChain SourceSpan SurfaceBinder (Array BinderOpSegment)
  | PatTyped SourceSpan SurfaceBinder TypeExpr

type CaseBranch =
  { span :: SourceSpan
  , binders :: Array SurfaceBinder
  , guards :: Array (Tuple SurfaceExpr SurfaceExpr) -- empty if unguarded
  , body :: Maybe SurfaceExpr                       -- Just expr if unguarded
  }

data LetBinding
  = LetVal
      { span :: SourceSpan
      , name :: String
      , params :: Array SurfaceBinder
      , sig :: Maybe TypeExpr
      , value :: SurfaceExpr
      }
  | LetPat SourceSpan SurfaceBinder SurfaceExpr

data DoStmt
  = DoBind SourceSpan SurfaceBinder SurfaceExpr
  | DoLet SourceSpan (Array LetBinding)
  | DoExpr SourceSpan SurfaceExpr

type OpSegment =
  { span :: SourceSpan
  , modName :: Maybe ModuleName
  , op :: String
  , isBacktick :: Boolean
  , backtickExpr :: Maybe SurfaceExpr
  , rhs :: SurfaceExpr
  }

data SurfaceExpr
  = ExprInt SourceSpan Int
  | ExprNumber SourceSpan Number
  | ExprString SourceSpan String
  | ExprChar SourceSpan Char
  | ExprBool SourceSpan Boolean
  | ExprWildcard SourceSpan
  | ExprNegate SourceSpan SurfaceExpr
  | ExprArray SourceSpan (Array SurfaceExpr)
  | ExprRecord SourceSpan (Array (Tuple String SurfaceExpr))
  | ExprRecordUpdate SourceSpan SurfaceExpr (Array (Tuple String SurfaceExpr))
  | ExprAccess SourceSpan SurfaceExpr String
  | ExprVar SourceSpan (Maybe ModuleName) String
  | ExprCtor SourceSpan (Maybe ModuleName) String
  | ExprApp SourceSpan SurfaceExpr SurfaceExpr
  | ExprOpChain SourceSpan SurfaceExpr (Array OpSegment)
  | ExprLam SourceSpan (Array SurfaceBinder) SurfaceExpr
  | ExprLet SourceSpan (Array LetBinding) SurfaceExpr
  | ExprDo SourceSpan (Maybe ModuleName) (Array DoStmt)
  | ExprAdo SourceSpan (Maybe ModuleName) (Array DoStmt) SurfaceExpr
  | ExprIf SourceSpan SurfaceExpr SurfaceExpr SurfaceExpr
  | ExprCase SourceSpan (Array SurfaceExpr) (Array CaseBranch)
  | ExprTyped SourceSpan SurfaceExpr TypeExpr
  | ExprTypeApp SourceSpan SurfaceExpr TypeExpr
