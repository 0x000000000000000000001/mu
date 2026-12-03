module Mu.Syntax.Token
  ( TokenKind(..)
  , Token
  ) where

import Prelude

import Mu.CoreFn.Types (SourceSpan)

data TokenKind
  = TokModule
  | TokWhere
  | TokImport
  | TokForeign
  | TokData
  | TokNewtype
  | TokType
  | TokClass
  | TokInstance
  | TokDerive
  | TokInfix
  | TokInfixl
  | TokInfixr
  | TokCase
  | TokOf
  | TokForall
  | TokLet
  | TokIn
  | TokDo
  | TokIf
  | TokThen
  | TokElse
  | TokTrue
  | TokFalse
  | TokUnderscore
  | TokLower String
  | TokUpper String
  | TokOp String
  | TokInt Int
  | TokString String
  | TokChar Char
  | TokDoubleColon
  | TokColon
  | TokArrow
  | TokLeftArrow
  | TokFatArrow
  | TokLeftFatArrow
  | TokEquals
  | TokPipe
  | TokBackslash
  | TokAt
  | TokLParen
  | TokRParen
  | TokLBracket
  | TokRBracket
  | TokLBrace
  | TokRBrace
  | TokDot
  | TokDotDot
  | TokComma
  | TokEOF

derive instance Eq TokenKind

type Token =
  { kind :: TokenKind
  , span :: SourceSpan
  }
