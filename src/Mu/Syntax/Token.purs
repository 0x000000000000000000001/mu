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
  | TokType
  | TokCase
  | TokOf
  | TokForall
  | TokLet
  | TokIn
  | TokIf
  | TokThen
  | TokElse
  | TokTrue
  | TokFalse
  | TokUnderscore
  | TokLower String
  | TokUpper String
  | TokInt Int
  | TokString String
  | TokChar Char
  | TokDoubleColon
  | TokColon
  | TokArrow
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
  | TokComma
  | TokEOF

derive instance Eq TokenKind

type Token =
  { kind :: TokenKind
  , span :: SourceSpan
  }
