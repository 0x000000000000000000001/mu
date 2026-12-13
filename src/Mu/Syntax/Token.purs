module Mu.Syntax.Token
  ( TokenKind(..)
  , Token(..)
  , tokenKind
  , tokenSpan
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
  | TokAdo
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
  | TokBigInt String
  | TokNumber Number
  | TokString String
  | TokChar Char
  | TokBacktick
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

-- | ADT representation avoids record-slice reboxing on `Array Token`.
data Token = Token TokenKind SourceSpan

tokenKind :: Token -> TokenKind
tokenKind (Token k _) = k

tokenSpan :: Token -> SourceSpan
tokenSpan (Token _ sp) = sp
