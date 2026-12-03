module Mu.Syntax.Ast
  ( SurfaceModule
  , ImportDecl
  , DataCtorDecl
  , Decl(..)
  , TypeExpr(..)
  , SurfaceBinder(..)
  , CaseBranch
  , LetBinding
  , SurfaceExpr(..)
  ) where

import Data.Maybe (Maybe)
import Data.Tuple (Tuple)
import Mu.CoreFn.Types (ModuleName, SourceSpan)

type SurfaceModule =
  { span :: SourceSpan
  , name :: ModuleName
  , imports :: Array ImportDecl
  , decls :: Array Decl
  }

type ImportDecl =
  { span :: SourceSpan
  , moduleName :: ModuleName
  }

type DataCtorDecl =
  { span :: SourceSpan
  , name :: String
  , fields :: Array TypeExpr
  }

data Decl
  = DeclForeignImport SourceSpan String TypeExpr
  | DeclData SourceSpan String (Array String) (Array DataCtorDecl)
  | DeclTypeSynonym SourceSpan String (Array String) TypeExpr
  | DeclTypeSig SourceSpan String TypeExpr
  | DeclValue SourceSpan String (Array SurfaceBinder) SurfaceExpr (Array LetBinding)

data TypeExpr
  = TyCon SourceSpan (Maybe ModuleName) String
  | TyVar SourceSpan String
  | TyApp SourceSpan TypeExpr TypeExpr
  | TyArrow SourceSpan TypeExpr TypeExpr
  | TyForall SourceSpan (Array String) TypeExpr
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

type CaseBranch =
  { span :: SourceSpan
  , binders :: Array SurfaceBinder
  , body :: SurfaceExpr
  }

type LetBinding =
  { span :: SourceSpan
  , name :: String
  , params :: Array SurfaceBinder
  , sig :: Maybe TypeExpr
  , value :: SurfaceExpr
  }

data SurfaceExpr
  = ExprInt SourceSpan Int
  | ExprString SourceSpan String
  | ExprChar SourceSpan Char
  | ExprBool SourceSpan Boolean
  | ExprArray SourceSpan (Array SurfaceExpr)
  | ExprRecord SourceSpan (Array (Tuple String SurfaceExpr))
  | ExprAccess SourceSpan SurfaceExpr String
  | ExprVar SourceSpan (Maybe ModuleName) String
  | ExprCtor SourceSpan (Maybe ModuleName) String
  | ExprApp SourceSpan SurfaceExpr SurfaceExpr
  | ExprLam SourceSpan (Array SurfaceBinder) SurfaceExpr
  | ExprLet SourceSpan (Array LetBinding) SurfaceExpr
  | ExprIf SourceSpan SurfaceExpr SurfaceExpr SurfaceExpr
  | ExprCase SourceSpan (Array SurfaceExpr) (Array CaseBranch)
