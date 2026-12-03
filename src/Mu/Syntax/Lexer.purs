module Mu.Syntax.Lexer
  ( tokenize
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Int as Int
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Mu.FFI.Host as Host
import Mu.Syntax.Token (Token(..), TokenKind(..))

type LexPos =
  { idx :: Int
  , line :: Int
  , col :: Int
  }

data ChunkList
  = CNil
  | CCons (Array Token) ChunkList

type TokenAcc =
  { chunks :: ChunkList
  , cur :: Array Token
  , last :: Maybe Token
  }

emptyAcc :: TokenAcc
emptyAcc = { chunks: CNil, cur: [], last: Nothing }

pushTok :: TokenAcc -> Token -> TokenAcc
pushTok acc tok =
  if Array.length acc.cur >= 64 then
    { chunks: CCons acc.cur acc.chunks
    , cur: [ tok ]
    , last: Just tok
    }
  else
    { chunks: acc.chunks
    , cur: Array.snoc acc.cur tok
    , last: Just tok
    }

finishAcc :: TokenAcc -> Array Token
finishAcc acc =
  Array.concat (revChunks (CCons acc.cur acc.chunks) [])
  where
  revChunks cs out = case cs of
    CNil -> out
    CCons c rest -> revChunks rest (Array.cons c out)

tokenize :: String -> String -> Either String (Array Token)
tokenize file src =
  go { idx: 0, line: 1, col: 1 } emptyAcc
  where
  cps = Host.stringToCodePoints src
  peek st = Host.codePointAt st.idx cps
  peekAt st offset = Host.codePointAt (st.idx + offset) cps
  mkSpan s1 s2 =
    { name: file
    , start: { line: s1.line, column: s1.col }
    , end: { line: s2.line, column: s2.col }
    }
  locErr st msg =
    file <> ":" <> show st.line <> ":" <> show st.col <> ": lex error: " <> msg

  go st acc =
    let c = peek st
    in
      if c < 0 then
        Right (finishAcc (pushTok acc (Token TokEOF (mkSpan st st))))
      else if c == 32 || c == 9 || c == 13 then
        go (advance st) acc
      else if c == 10 then
        go (advanceNewline st) acc
      else if c == 45 && peekAt st 1 == 45 then
        go (skipLineComment cps st) acc
      else if c == 123 && peekAt st 1 == 45 then
        case skipBlockComment file cps (advance (advance st)) 1 of
          Left err -> Left err
          Right st1 -> go st1 acc
      else if c == 0x2200 then
        let st1 = advance st
        in go st1 (pushTok acc (Token TokForall (mkSpan st st1)))
      else if c == 46 && isAdjacentUpper acc st && isOpChar (peekAt st 1) then
        let st1 = advance st
        in go st1 (pushTok acc (Token TokDot (mkSpan st st1)))
      else if c == 40 then
        let st1 = advance st
        in go st1 (pushTok acc (Token TokLParen (mkSpan st st1)))
      else if c == 41 then
        let st1 = advance st
        in go st1 (pushTok acc (Token TokRParen (mkSpan st st1)))
      else if c == 91 then
        let st1 = advance st
        in go st1 (pushTok acc (Token TokLBracket (mkSpan st st1)))
      else if c == 93 then
        let st1 = advance st
        in go st1 (pushTok acc (Token TokRBracket (mkSpan st st1)))
      else if c == 123 then
        let st1 = advance st
        in go st1 (pushTok acc (Token TokLBrace (mkSpan st st1)))
      else if c == 125 then
        let st1 = advance st
        in go st1 (pushTok acc (Token TokRBrace (mkSpan st st1)))
      else if c == 44 then
        let st1 = advance st
        in go st1 (pushTok acc (Token TokComma (mkSpan st st1)))
      else if c == 96 then
        let st1 = advance st
        in go st1 (pushTok acc (Token TokBacktick (mkSpan st st1)))
      else if c == 34 && peekAt st 1 == 34 && peekAt st 2 == 34 then
        let stStart = advance (advance (advance st))
        in case lexTripleString file cps stStart stStart.idx of
          Left err -> Left err
          Right { value, next } ->
            go next (pushTok acc (Token (TokString value) (mkSpan st next)))
      else if c == 34 then
        let stStart = advance st
        in case lexString file cps stStart stStart.idx [] of
          Left err -> Left err
          Right { value, next } ->
            go next (pushTok acc (Token (TokString value) (mkSpan st next)))
      else if c == 39 then
        case lexChar file cps (advance st) of
          Left err -> Left err
          Right { value, next } ->
            go next (pushTok acc (Token (TokChar value) (mkSpan st next)))
      else if c == 45 && isDigit (peekAt st 1) && prevAllowsUnaryMinus acc then
        case lexNumberOrInt file cps true (advance st) of
          Left err -> Left err
          Right { kind, next } ->
            go next (pushTok acc (Token kind (mkSpan st next)))
      else if isDigit c then
        case lexNumberOrInt file cps false st of
          Left err -> Left err
          Right { kind, next } ->
            go next (pushTok acc (Token kind (mkSpan st next)))
      else if isLower c || c == 95 then
        let
          res = lexIdent cps st
          kind = keywordOrLower res.text
        in
          go res.next (pushTok acc (Token kind (mkSpan st res.next)))
      else if isUpper c then
        let res = lexIdent cps st
        in go res.next (pushTok acc (Token (TokUpper res.text) (mkSpan st res.next)))
      else if isOpChar c then
        let
          res = lexOp cps st
          kind = reservedOrOp res.text
        in
          go res.next (pushTok acc (Token kind (mkSpan st res.next)))
      else
        Left (locErr st ("unexpected character: " <> Host.codePointsToString [ c ]))

-- | Only treat `-42` as a negative literal when the preceding token cannot end an expression.
prevAllowsUnaryMinus :: TokenAcc -> Boolean
prevAllowsUnaryMinus acc = case acc.last of
  Nothing -> true
  Just (Token kind _) -> case kind of
    TokLower _ -> false
    TokUpper _ -> false
    TokInt _ -> false
    TokNumber _ -> false
    TokString _ -> false
    TokChar _ -> false
    TokTrue -> false
    TokFalse -> false
    TokRParen -> false
    TokRBracket -> false
    TokRBrace -> false
    _ -> true

advance :: LexPos -> LexPos
advance st = { idx: st.idx + 1, line: st.line, col: st.col + 1 }

advanceNewline :: LexPos -> LexPos
advanceNewline st = { idx: st.idx + 1, line: st.line + 1, col: 1 }

skipLineComment :: Array Int -> LexPos -> LexPos
skipLineComment cps st =
  let c = Host.codePointAt st.idx cps
  in
    if c < 0 || c == 10 then st
    else skipLineComment cps (advance st)

skipBlockComment :: String -> Array Int -> LexPos -> Int -> Either String LexPos
skipBlockComment file cps st depth =
  let c = Host.codePointAt st.idx cps
  in
    if c < 0 then Left (lexErr file st "unterminated block comment")
    else if c == 10 then skipBlockComment file cps (advanceNewline st) depth
    else if c == 123 && Host.codePointAt (st.idx + 1) cps == 45 then
      skipBlockComment file cps (advance (advance st)) (depth + 1)
    else if c == 45 && Host.codePointAt (st.idx + 1) cps == 125 then
      let st1 = advance (advance st)
      in if depth == 1 then Right st1 else skipBlockComment file cps st1 (depth - 1)
    else
      skipBlockComment file cps (advance st) depth

lexTripleString :: String -> Array Int -> LexPos -> Int -> Either String { value :: String, next :: LexPos }
lexTripleString file cps st startIdx =
  let c = Host.codePointAt st.idx cps
  in
    if c < 0 then Left (lexErr file st "unterminated triple-quoted string literal")
    else if c == 34 && Host.codePointAt (st.idx + 1) cps == 34 && Host.codePointAt (st.idx + 2) cps == 34 then
      if Host.codePointAt (st.idx + 3) cps == 34 then
        lexTripleString file cps (advance st) startIdx
      else
        Right
          { value: Host.sliceCodePoints startIdx st.idx cps
          , next: advance (advance (advance st))
          }
    else if c == 10 then
      lexTripleString file cps (advanceNewline st) startIdx
    else
      lexTripleString file cps (advance st) startIdx

lexString :: String -> Array Int -> LexPos -> Int -> Array Int -> Either String { value :: String, next :: LexPos }
lexString file cps st startIdx acc =
  let c = Host.codePointAt st.idx cps
  in
    if c < 0 then Left (lexErr file st "unterminated string literal")
    else if c == 10 then Left (lexErr file st "unterminated string literal before newline")
    else if c == 34 then
      let
        value =
          if startIdx >= 0 && Array.null acc then
            Host.sliceCodePoints startIdx st.idx cps
          else
            Host.codePointsToString acc
      in
        Right { value, next: advance st }
    else if c == 92 then
      let
        -- Materialize any prefix scanned so far before the first escape
        baseAcc =
          if startIdx >= 0 then
            Array.slice startIdx st.idx cps
          else
            acc
        st1 = advance st
        c1 = Host.codePointAt st1.idx cps
      in
        if c1 == 32 || c1 == 9 || c1 == 13 || c1 == 10 then
          case skipStringGap file cps st1 of
            Left err -> Left err
            Right st2 -> lexString file cps st2 (-1) baseAcc
        else
          case lexEscape file cps st1 of
            Left err -> Left err
            Right { ch, next } -> lexString file cps next (-1) (Array.snoc baseAcc ch)
    else if startIdx >= 0 then
      lexString file cps (advance st) startIdx acc
    else
      lexString file cps (advance st) (-1) (Array.snoc acc c)

skipStringGap :: String -> Array Int -> LexPos -> Either String LexPos
skipStringGap file cps st =
  let c = Host.codePointAt st.idx cps
  in
    if c < 0 then Left (lexErr file st "unterminated string gap")
    else if c == 92 then Right (advance st)
    else if c == 10 then skipStringGap file cps (advanceNewline st)
    else if c == 32 || c == 9 || c == 13 then skipStringGap file cps (advance st)
    else Left (lexErr file st "expected closing `\\` in string gap")

lexChar :: String -> Array Int -> LexPos -> Either String { value :: Char, next :: LexPos }
lexChar file cps st =
  let c = Host.codePointAt st.idx cps
  in
    if c < 0 || c == 10 then Left (lexErr file st "unterminated char literal")
    else if c == 39 then Left (lexErr file st "empty char literal")
    else if c == 92 then do
      { ch, next } <- lexEscape file cps (advance st)
      expectClosingQuote (Host.charFromCode ch) next
    else
      expectClosingQuote (Host.charFromCode c) (advance st)
  where
  expectClosingQuote ch st1 =
    if Host.codePointAt st1.idx cps == 39 then Right { value: ch, next: advance st1 }
    else Left (lexErr file st1 "expected closing single quote in char literal")

lexEscape :: String -> Array Int -> LexPos -> Either String { ch :: Int, next :: LexPos }
lexEscape file cps st =
  let c = Host.codePointAt st.idx cps
  in
    if c < 0 then Left (lexErr file st "unterminated escape sequence")
    else if c == 110 then Right { ch: 10, next: advance st }
    else if c == 114 then Right { ch: 13, next: advance st }
    else if c == 116 then Right { ch: 9, next: advance st }
    else if c == 48 then Right { ch: 0, next: advance st }
    else if c == 98 then Right { ch: 8, next: advance st }
    else if c == 102 then Right { ch: 12, next: advance st }
    else if c == 118 then Right { ch: 11, next: advance st }
    else if c == 34 then Right { ch: 34, next: advance st }
    else if c == 39 then Right { ch: 39, next: advance st }
    else if c == 92 then Right { ch: 92, next: advance st }
    else if c == 120 then
      let
        st1 = advance st
        res = lexHexDigits cps st1
      in
        if res.text == "" then Left (lexErr file st "expected hex digits after \\x")
        else case Host.parseHexInt res.text of
          Nothing -> Left (lexErr file st ("invalid hex escape: \\x" <> res.text))
          Just code -> Right { ch: code, next: res.next }
    else
      Left (lexErr file st ("unsupported escape sequence: \\" <> Host.codePointsToString [ c ]))

lexHexDigits :: Array Int -> LexPos -> { text :: String, next :: LexPos }
lexHexDigits cps st0 = loop st0 0
  where
  loop st count =
    if count >= 6 then { text: Host.sliceCodePoints st0.idx st.idx cps, next: st }
    else if isHexDigit (Host.codePointAt st.idx cps) then loop (advance st) (count + 1)
    else { text: Host.sliceCodePoints st0.idx st.idx cps, next: st }

lexNumberOrInt :: String -> Array Int -> Boolean -> LexPos -> Either String { kind :: TokenKind, next :: LexPos }
lexNumberOrInt file cps isNeg st0 =
  if Host.codePointAt st0.idx cps == 48 && (Host.codePointAt (st0.idx + 1) cps == 120 || Host.codePointAt (st0.idx + 1) cps == 88) then
    let
      hexStart = advance (advance st0)
      hexRes = scanHex hexStart []
      prefix = if isNeg then "-" else ""
    in
      case Host.parseHexInt (prefix <> hexRes.text) of
        Nothing -> Left (lexErr file st0 ("invalid hex integer literal: 0x" <> hexRes.text))
        Just n -> Right { kind: TokInt n, next: hexRes.next }
  else
    let
      intRes = scanDigits st0 []
      Tuple hasDot fracRes =
        if Host.codePointAt intRes.next.idx cps == 46 && isDigit (Host.codePointAt (intRes.next.idx + 1) cps) then
          Tuple true (scanDigits (advance intRes.next) (Array.snoc intRes.chars 46))
        else
          Tuple false intRes
      Tuple hasExp expRes =
        let e = Host.codePointAt fracRes.next.idx cps
        in
          if e == 101 || e == 69 then
            let
              stE = advance fracRes.next
              s = Host.codePointAt stE.idx cps
              Tuple signChars stAfterSign =
                if s == 43 then Tuple [ 101, 43 ] (advance stE)
                else if s == 45 then Tuple [ 101, 45 ] (advance stE)
                else Tuple [ 101 ] stE
            in
              if isDigit (Host.codePointAt stAfterSign.idx cps) then
                Tuple true (scanDigits stAfterSign (fracRes.chars <> signChars))
              else
                Tuple false fracRes
          else
            Tuple false fracRes
      raw = Host.codePointsToString expRes.chars
      text = if isNeg then "-" <> raw else raw
    in
      if hasDot || hasExp then
        case Host.parseNumber text of
          Nothing -> Left (lexErr file st0 ("invalid number literal: " <> text))
          Just n -> Right { kind: TokNumber n, next: expRes.next }
      else
        case Int.fromString text of
          Nothing -> Left (lexErr file st0 ("invalid integer literal: " <> text))
          Just n -> Right { kind: TokInt n, next: expRes.next }
  where
  scanDigits st chars =
    let c = Host.codePointAt st.idx cps
    in
      if isDigit c then scanDigits (advance st) (Array.snoc chars c)
      else if c == 95 && isDigit (Host.codePointAt (st.idx + 1) cps) then scanDigits (advance st) chars
      else { chars, next: st }
  scanHex st chars =
    let c = Host.codePointAt st.idx cps
    in
      if isHexDigit c then scanHex (advance st) (Array.snoc chars c)
      else if c == 95 then scanHex (advance st) chars
      else { text: Host.codePointsToString chars, next: st }

lexIdent :: Array Int -> LexPos -> { text :: String, next :: LexPos }
lexIdent cps st0 = loop st0
  where
  loop st =
    if isIdentChar (Host.codePointAt st.idx cps) then loop (advance st)
    else { text: Host.sliceCodePoints st0.idx st.idx cps, next: st }

lexOp :: Array Int -> LexPos -> { text :: String, next :: LexPos }
lexOp cps st0 = loop st0
  where
  loop st =
    if isOpChar (Host.codePointAt st.idx cps) then loop (advance st)
    else { text: Host.sliceCodePoints st0.idx st.idx cps, next: st }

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
  "ado" -> TokAdo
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
  "∷" -> TokDoubleColon
  ":" -> TokColon
  "->" -> TokArrow
  "→" -> TokArrow
  "<-" -> TokLeftArrow
  "←" -> TokLeftArrow
  "=>" -> TokFatArrow
  "⇒" -> TokFatArrow
  "<=" -> TokLeftFatArrow
  "⇐" -> TokLeftFatArrow
  "=" -> TokEquals
  "|" -> TokPipe
  "\\" -> TokBackslash
  "@" -> TokAt
  "." -> TokDot
  ".." -> TokDotDot
  op -> TokOp op

isAdjacentUpper :: TokenAcc -> LexPos -> Boolean
isAdjacentUpper acc st = case acc.last of
  Just (Token (TokUpper _) sp) -> sp.end.line == st.line && sp.end.column == st.col
  _ -> false

isOpChar :: Int -> Boolean
isOpChar c =
  if c < 128 then
    c == 33 || c == 35 || c == 36 || c == 37 || c == 38
      || c == 42 || c == 43 || c == 45 || c == 46 || c == 47
      || c == 58 || c == 60 || c == 61 || c == 62 || c == 63
      || c == 64 || c == 92 || c == 94 || c == 124 || c == 126
  else
    c /= 0x2200 && Host.isUnicodeOp c

isDigit :: Int -> Boolean
isDigit n = n >= 48 && n <= 57

isHexDigit :: Int -> Boolean
isHexDigit n = (n >= 48 && n <= 57) || (n >= 65 && n <= 70) || (n >= 97 && n <= 102)

isUpper :: Int -> Boolean
isUpper n =
  if n < 128 then n >= 65 && n <= 90
  else Host.isUnicodeUpper n

isLower :: Int -> Boolean
isLower n =
  if n < 128 then n >= 97 && n <= 122
  else Host.isUnicodeLower n

isIdentChar :: Int -> Boolean
isIdentChar c = isLower c || isUpper c || isDigit c || c == 95 || c == 39

lexErr :: String -> LexPos -> String -> String
lexErr file st msg =
  file <> ":" <> show st.line <> ":" <> show st.col <> ": lex error: " <> msg
