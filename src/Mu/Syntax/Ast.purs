module Mu.Syntax.Ast
  ( SurfaceModule
  , ExportItem(..)
  , ImportItem(..)
  , ImportDecl
  , DataCtorDecl
  , Associativity(..)
  , ConstraintExpr
  , ClassMemberDecl
  , InstanceMethodDecl
  , Decl(..)
  , TypeExpr(..)
  , SurfaceBinder(..)
  , CaseBranch
  , LetBinding(..)
  , DoStmt(..)
  , OpSegment
  , SurfaceExpr(..)
  ) where

import Prelude

import Data.Maybe (Maybe)
import Data.Tuple (Tuple)
import Mu.CoreFn.Types (ModuleName, SourceSpan)

type SurfaceModule =
  { span :: SourceSpan
  , name :: ModuleName
  , exports :: Maybe (Array ExportItem)
  , imports :: Array ImportDecl
  , decls :: Array Decl
  }

data ExportItem
  = ExportValue String
  | ExportOp String
  | ExportType String (Maybe (Array String)) -- Nothing = type only, Just [] = (..), Just xs = specific ctors
  | ExportClass String
  | ExportModule ModuleName

data ImportItem
  = ImportValue String
  | ImportOp String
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
  | DeclForeignData SourceSpan String
  | DeclData SourceSpan String (Array String) (Array DataCtorDecl)
  | DeclNewtype SourceSpan String (Array String) String TypeExpr
  | DeclTypeSynonym SourceSpan String (Array String) TypeExpr
  | DeclClass SourceSpan (Array ConstraintExpr) String (Array String) (Array ClassMemberDecl)
  | DeclInstance SourceSpan String (Array ConstraintExpr) (Maybe ModuleName) String (Array TypeExpr) (Array InstanceMethodDecl)
  | DeclDerive SourceSpan String (Array ConstraintExpr) (Maybe ModuleName) String (Array TypeExpr)
  | DeclFixity SourceSpan Associativity Int (Maybe ModuleName) String String
  | DeclTypeSig SourceSpan String TypeExpr
  | DeclValue SourceSpan String (Array SurfaceBinder) SurfaceExpr (Array LetBinding)

data TypeExpr
  = TyCon SourceSpan (Maybe ModuleName) String
  | TyVar SourceSpan String
  | TyApp SourceSpan TypeExpr TypeExpr
  | TyArrow SourceSpan TypeExpr TypeExpr
  | TyForall SourceSpan (Array String) TypeExpr
  | TyConstrained SourceSpan (Array ConstraintExpr) TypeExpr
  | TyRecord SourceSpan (Array (Tuple String TypeExpr)) (Maybe TypeExpr)

data SurfaceBinder
  = PatWildcard SourceSpan
  | PatVar SourceSpan String
  | PatInt SourceSpan Int
  | PatString SourceSpan String
  | PatChar SourceSpan Char
  | PatBool SourceSpan Boolean
  | PatCtor SourceSpan (Maybe ModuleName) String (Array SurfaceBinder)
  | PatNamed SourceSpan String SurfaceBinder
  | PatArray SourceSpan (Array SurfaceBinder)
  | PatRecord SourceSpan (Array (Tuple String SurfaceBinder))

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
  , rhs :: SurfaceExpr
  }

data SurfaceExpr
  = ExprInt SourceSpan Int
  | ExprString SourceSpan String
  | ExprChar SourceSpan Char
  | ExprBool SourceSpan Boolean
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
  | ExprDo SourceSpan (Array DoStmt)
  | ExprIf SourceSpan SurfaceExpr SurfaceExpr SurfaceExpr
  | ExprCase SourceSpan (Array SurfaceExpr) (Array CaseBranch)
  | ExprTyped SourceSpan SurfaceExpr TypeExpr
