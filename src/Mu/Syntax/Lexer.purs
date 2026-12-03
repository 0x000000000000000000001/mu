module Mu.Syntax.Lexer
  ( tokenize
  ) where

import Prelude

import Data.Array as Array
import Data.Char (toCharCode)
import Data.Either (Either(..))
import Data.Int as Int
import Data.Maybe (Maybe(..))
import Data.String.CodeUnits as CU
import Mu.CoreFn.Types (SourceSpan)
import Mu.Syntax.Token (Token, TokenKind(..))

type LexState =
  { file :: String
  , chars :: Array Char
  , len :: Int
  , idx :: Int
  , line :: Int
  , col :: Int
  }

tokenize :: String -> String -> Either String (Array Token)
tokenize file src =
  let
    chars = CU.toCharArray src
    st0 =
      { file
      , chars
      , len: Array.length chars
      , idx: 0
      , line: 1
      , col: 1
      }
  in
    go st0 []
  where
  go st acc =
    case peek st of
      Nothing ->
        Right (Array.snoc acc { kind: TokEOF, span: mkSpan st st })
      Just c
        | c == ' ' || c == '\t' || c == '\r' ->
            go (advance st) acc
        | c == '\n' ->
            go (advanceNewline st) acc
        | c == '-' && peekAt st 1 == Just '-' && not (maybeIsOpChar (peekAt st 2)) ->
            go (skipLineComment st) acc
        | c == '{' && peekAt st 1 == Just '-' ->
            case skipBlockComment (advance (advance st)) 1 of
              Left err -> Left err
              Right st1 -> go st1 acc
        | c == '(' ->
            let st1 = advance st
            in go st1 (Array.snoc acc { kind: TokLParen, span: mkSpan st st1 })
        | c == ')' ->
            let st1 = advance st
            in go st1 (Array.snoc acc { kind: TokRParen, span: mkSpan st st1 })
        | c == '[' ->
            let st1 = advance st
            in go st1 (Array.snoc acc { kind: TokLBracket, span: mkSpan st st1 })
        | c == ']' ->
            let st1 = advance st
            in go st1 (Array.snoc acc { kind: TokRBracket, span: mkSpan st st1 })
        | c == '{' ->
            let st1 = advance st
            in go st1 (Array.snoc acc { kind: TokLBrace, span: mkSpan st st1 })
        | c == '}' ->
            let st1 = advance st
            in go st1 (Array.snoc acc { kind: TokRBrace, span: mkSpan st st1 })
        | c == ',' ->
            let st1 = advance st
            in go st1 (Array.snoc acc { kind: TokComma, span: mkSpan st st1 })
        | c == '"' ->
            case lexString (advance st) [] of
              Left err -> Left err
              Right { value, next } ->
                go next (Array.snoc acc { kind: TokString value, span: mkSpan st next })
        | c == '\'' ->
            case lexChar (advance st) of
              Left err -> Left err
              Right { value, next } ->
                go next (Array.snoc acc { kind: TokChar value, span: mkSpan st next })
        | c == '-' && maybeIsDigit (peekAt st 1) && prevAllowsUnaryMinus acc ->
            let res = lexInt (advance st)
            in case Int.fromString ("-" <> res.text) of
              Nothing -> Left (locErr st ("invalid integer literal: -" <> res.text))
              Just n -> go res.next (Array.snoc acc { kind: TokInt n, span: mkSpan st res.next })
        | isDigit c ->
            let res = lexInt st
            in case Int.fromString res.text of
              Nothing -> Left (locErr st ("invalid integer literal: " <> res.text))
              Just n -> go res.next (Array.snoc acc { kind: TokInt n, span: mkSpan st res.next })
        | isLower c || c == '_' ->
            let
              res = lexIdent st
              kind = keywordOrLower res.text
            in
              go res.next (Array.snoc acc { kind, span: mkSpan st res.next })
        | isUpper c ->
            let res = lexIdent st
            in go res.next (Array.snoc acc { kind: TokUpper res.text, span: mkSpan st res.next })
        | isOpChar c ->
            let
              res = lexOp st
              kind = reservedOrOp res.text
            in
              go res.next (Array.snoc acc { kind, span: mkSpan st res.next })
        | otherwise ->
            Left (locErr st ("unexpected character: " <> CU.singleton c))

-- | Only treat `-42` as a negative literal when the preceding token cannot end an expression.
prevAllowsUnaryMinus :: Array Token -> Boolean
prevAllowsUnaryMinus acc = case Array.last acc of
  Nothing -> true
  Just tok -> case tok.kind of
    TokLower _ -> false
    TokUpper _ -> false
    TokInt _ -> false
    TokString _ -> false
    TokChar _ -> false
    TokTrue -> false
    TokFalse -> false
    TokRParen -> false
    TokRBracket -> false
    TokRBrace -> false
    _ -> true

peek :: LexState -> Maybe Char
peek st = Array.index st.chars st.idx

peekAt :: LexState -> Int -> Maybe Char
peekAt st offset = Array.index st.chars (st.idx + offset)

advance :: LexState -> LexState
advance st = st { idx = st.idx + 1, col = st.col + 1 }

advanceNewline :: LexState -> LexState
advanceNewline st = st { idx = st.idx + 1, line = st.line + 1, col = 1 }

skipLineComment :: LexState -> LexState
skipLineComment st = case peek st of
  Nothing -> st
  Just '\n' -> st
  Just _ -> skipLineComment (advance st)

skipBlockComment :: LexState -> Int -> Either String LexState
skipBlockComment st depth = case peek st of
  Nothing -> Left (locErr st "unterminated block comment")
  Just '\n' -> skipBlockComment (advanceNewline st) depth
  Just '{' | peekAt st 1 == Just '-' ->
    skipBlockComment (advance (advance st)) (depth + 1)
  Just '-' | peekAt st 1 == Just '}' ->
    let st1 = advance (advance st)
    in if depth == 1 then Right st1 else skipBlockComment st1 (depth - 1)
  Just _ -> skipBlockComment (advance st) depth

lexString :: LexState -> Array Char -> Either String { value :: String, next :: LexState }
lexString st acc = case peek st of
  Nothing -> Left (locErr st "unterminated string literal")
  Just '\n' -> Left (locErr st "unterminated string literal before newline")
  Just '"' -> Right { value: CU.fromCharArray acc, next: advance st }
  Just '\\' ->
    case lexEscape (advance st) of
      Left err -> Left err
      Right { ch, next } -> lexString next (Array.snoc acc ch)
  Just c -> lexString (advance st) (Array.snoc acc c)

lexChar :: LexState -> Either String { value :: Char, next :: LexState }
lexChar st = case peek st of
  Nothing -> Left (locErr st "unterminated char literal")
  Just '\n' -> Left (locErr st "unterminated char literal")
  Just '\'' -> Left (locErr st "empty char literal")
  Just '\\' -> do
    { ch, next } <- lexEscape (advance st)
    expectClosingQuote ch next
  Just c -> expectClosingQuote c (advance st)
  where
  expectClosingQuote ch st1 = case peek st1 of
    Just '\'' -> Right { value: ch, next: advance st1 }
    _ -> Left (locErr st1 "expected closing single quote in char literal")

lexEscape :: LexState -> Either String { ch :: Char, next :: LexState }
lexEscape st = case peek st of
  Nothing -> Left (locErr st "unterminated escape sequence")
  Just 'n' -> Right { ch: '\n', next: advance st }
  Just 'r' -> Right { ch: '\r', next: advance st }
  Just 't' -> Right { ch: '\t', next: advance st }
  Just '"' -> Right { ch: '"', next: advance st }
  Just '\'' -> Right { ch: '\'', next: advance st }
  Just '\\' -> Right { ch: '\\', next: advance st }
  Just other -> Left (locErr st ("unsupported escape sequence: \\" <> CU.singleton other))

lexInt :: LexState -> { text :: String, next :: LexState }
lexInt st0 = loop st0 []
  where
  loop st acc = case peek st of
    Just c | isDigit c -> loop (advance st) (Array.snoc acc c)
    _ -> { text: CU.fromCharArray acc, next: st }

lexIdent :: LexState -> { text :: String, next :: LexState }
lexIdent st0 = loop st0 []
  where
  loop st acc = case peek st of
    Just c | isIdentChar c -> loop (advance st) (Array.snoc acc c)
    _ -> { text: CU.fromCharArray acc, next: st }

lexOp :: LexState -> { text :: String, next :: LexState }
lexOp st0 = loop st0 []
  where
  loop st acc = case peek st of
    Just c | isOpChar c -> loop (advance st) (Array.snoc acc c)
    _ -> { text: CU.fromCharArray acc, next: st }

keywordOrLower :: String -> TokenKind
keywordOrLower = case _ of
  "module" -> TokModule
  "where" -> TokWhere
  "import" -> TokImport
  "foreign" -> TokForeign
  "data" -> TokData
  "newtype" -> TokNewtype
  "type" -> TokType
  "class" -> TokClass
  "instance" -> TokInstance
  "derive" -> TokDerive
  "infix" -> TokInfix
  "infixl" -> TokInfixl
  "infixr" -> TokInfixr
  "case" -> TokCase
  "of" -> TokOf
  "forall" -> TokForall
  "let" -> TokLet
  "in" -> TokIn
  "do" -> TokDo
  "if" -> TokIf
  "then" -> TokThen
  "else" -> TokElse
  "true" -> TokTrue
  "false" -> TokFalse
  "_" -> TokUnderscore
  ident -> TokLower ident

reservedOrOp :: String -> TokenKind
reservedOrOp = case _ of
  "::" -> TokDoubleColon
  ":" -> TokColon
  "->" -> TokArrow
  "<-" -> TokLeftArrow
  "=>" -> TokFatArrow
  "<=" -> TokLeftFatArrow
  "=" -> TokEquals
  "|" -> TokPipe
  "\\" -> TokBackslash
  "@" -> TokAt
  "." -> TokDot
  ".." -> TokDotDot
  op -> TokOp op

isOpChar :: Char -> Boolean
isOpChar c = case c of
  '!' -> true
  '#' -> true
  '$' -> true
  '%' -> true
  '&' -> true
  '*' -> true
  '+' -> true
  '.' -> true
  '/' -> true
  '<' -> true
  '=' -> true
  '>' -> true
  '?' -> true
  '@' -> true
  '\\' -> true
  '^' -> true
  '|' -> true
  '-' -> true
  '~' -> true
  ':' -> true
  _ -> false

maybeIsOpChar :: Maybe Char -> Boolean
maybeIsOpChar = case _ of
  Just c -> isOpChar c
  Nothing -> false

maybeIsDigit :: Maybe Char -> Boolean
maybeIsDigit = case _ of
  Just c -> isDigit c
  Nothing -> false

isDigit :: Char -> Boolean
isDigit c =
  let n = toCharCode c
  in n >= 48 && n <= 57

isUpper :: Char -> Boolean
isUpper c =
  let n = toCharCode c
  in n >= 65 && n <= 90

isLower :: Char -> Boolean
isLower c =
  let n = toCharCode c
  in n >= 97 && n <= 122

isIdentChar :: Char -> Boolean
isIdentChar c = isLower c || isUpper c || isDigit c || c == '_' || c == '\''

mkSpan :: LexState -> LexState -> SourceSpan
mkSpan s1 s2 =
  { name: s1.file
  , start: { line: s1.line, column: s1.col }
  , end: { line: s2.line, column: s2.col }
  }

locErr :: LexState -> String -> String
locErr st msg =
  st.file <> ":" <> show st.line <> ":" <> show st.col <> ": lex error: " <> msg
