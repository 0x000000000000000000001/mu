module Mu.Syntax.Lexer
  ( tokenize
  , tokenizeWith
  , extractLeadingComments
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Int as Int
import Data.Maybe (Maybe(..))
import Data.String.CodeUnits as SCU
import Data.Tuple (Tuple(..))
import Mu.CoreFn.Types (Comment(..))
import Mu.Pure (ChunkBuf, MuPerfOps, emptyBuf, finishBuf, purePerfOps, pushBuf)
import Mu.Syntax.Token (Token(..), TokenKind(..))

-- | Extract all leading line and block comments before the first token (`module`).
-- | Matches PureScript CoreFn's `module.comments` field (used by PBO `-- @inline` directives).
extractLeadingComments :: String -> Array Comment
extractLeadingComments src = go 0 []
  where
  len = SCU.length src

  go i acc
    | i >= len = acc
    | otherwise = case SCU.charAt i src of
        Just ' ' -> go (i + 1) acc
        Just '\t' -> go (i + 1) acc
        Just '\r' -> go (i + 1) acc
        Just '\n' -> go (i + 1) acc
        Just '-' | SCU.charAt (i + 1) src == Just '-' ->
          let
            endIdx = scanLine (i + 2)
            textEnd =
              if endIdx > i + 2 && SCU.charAt (endIdx - 1) src == Just '\r' then endIdx - 1
              else endIdx
            nextIdx = if endIdx < len && SCU.charAt endIdx src == Just '\n' then endIdx + 1 else endIdx
          in
            go nextIdx (Array.snoc acc (LineComment (SCU.slice (i + 2) textEnd src)))
        Just '{' | SCU.charAt (i + 1) src == Just '-' ->
          case scanBlock (i + 2) 1 of
            Nothing -> acc
            Just closeIdx ->
              go (closeIdx + 2) (Array.snoc acc (BlockComment (SCU.slice (i + 2) closeIdx src)))
        _ -> acc

  scanLine j
    | j >= len = j
    | SCU.charAt j src == Just '\n' = j
    | otherwise = scanLine (j + 1)

  scanBlock j depth
    | j >= len = Nothing
    | SCU.charAt j src == Just '{' && SCU.charAt (j + 1) src == Just '-' =
        scanBlock (j + 2) (depth + 1)
    | SCU.charAt j src == Just '-' && SCU.charAt (j + 1) src == Just '}' =
        if depth == 1 then Just j else scanBlock (j + 2) (depth - 1)
    | otherwise = scanBlock (j + 1) depth

type LexPos =
  { idx :: Int
  , line :: Int
  , col :: Int
  }

type TokenAcc =
  { buf :: ChunkBuf Token
  , last :: Maybe Token
  }

pushTok :: TokenAcc -> Token -> TokenAcc
pushTok acc tok =
  { buf: pushBuf acc.buf tok
  , last: Just tok
  }

finishAcc :: TokenAcc -> Array Token
finishAcc acc = finishBuf acc.buf

cpAt :: Int -> Array Int -> Int
cpAt idx cps = case Array.index cps idx of
  Just c -> c
  Nothing -> 0 - 1

sliceArrRange :: Array Int -> Int -> Int -> Array Int
sliceArrRange cps s e = go s []
  where
  go i acc =
    if i >= e then acc
    else go (i + 1) (Array.snoc acc (cpAt i cps))

tokenize :: String -> String -> Either String (Array Token)
tokenize = tokenizeWith purePerfOps

tokenizeWith :: MuPerfOps -> String -> String -> Either String (Array Token)
tokenizeWith perf file src =
  let cpSrc = perf.mkCodePointSource src
  in tokenizeLoop perf file cpSrc.slice cpSrc.cps

tokenizeLoop :: MuPerfOps -> String -> (Int -> Int -> String) -> Array Int -> Either String (Array Token)
tokenizeLoop perf file sliceFn cps =
  go { idx: 0, line: 1, col: 1 } { buf: emptyBuf, last: Nothing }
  where
  peek st = cpAt st.idx cps
  peekAt st offset = cpAt (st.idx + offset) cps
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
      else if c == 46 && isAdjacentUpper acc st && isOpChar perf (peekAt st 1) then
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
        in case lexTripleString file sliceFn cps stStart stStart.idx of
          Left err -> Left err
          Right { value, next } ->
            go next (pushTok acc (Token (TokString value) (mkSpan st next)))
      else if c == 34 then
        let stStart = advance st
        in case lexString perf file sliceFn cps stStart stStart.idx [] of
          Left err -> Left err
          Right { value, next } ->
            go next (pushTok acc (Token (TokString value) (mkSpan st next)))
      else if c == 39 then
        case lexChar perf file sliceFn cps (advance st) of
          Left err -> Left err
          Right { value, next } ->
            go next (pushTok acc (Token (TokChar value) (mkSpan st next)))
      else if c == 45 && isDigit (peekAt st 1) && prevAllowsUnaryMinus acc then
        case lexNumberOrInt perf file cps true (advance st) of
          Left err -> Left err
          Right { kind, next } ->
            go next (pushTok acc (Token kind (mkSpan st next)))
      else if isDigit c then
        case lexNumberOrInt perf file cps false st of
          Left err -> Left err
          Right { kind, next } ->
            go next (pushTok acc (Token kind (mkSpan st next)))
      else if isLower perf c || c == 95 then
        let
          res = lexIdent perf sliceFn cps st
          kind = keywordOrLower res.text
        in
          go res.next (pushTok acc (Token kind (mkSpan st res.next)))
      else if isUpper perf c then
        let res = lexIdent perf sliceFn cps st
        in go res.next (pushTok acc (Token (TokUpper res.text) (mkSpan st res.next)))
      else if isOpChar perf c then
        let
          res = lexOp perf sliceFn cps st
          kind = reservedOrOp res.text
        in
          go res.next (pushTok acc (Token kind (mkSpan st res.next)))
      else
        Left (locErr st ("unexpected character: " <> perf.codePointsToString [ c ]))

-- | Only treat `-42` as a negative literal when the preceding token cannot end an expression.
prevAllowsUnaryMinus :: TokenAcc -> Boolean
prevAllowsUnaryMinus acc = case acc.last of
  Nothing -> true
  Just (Token kind _) -> case kind of
    TokLower _ -> false
    TokUpper _ -> false
    TokInt _ -> false
    TokBigInt _ -> false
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
  let c = cpAt st.idx cps
  in
    if c < 0 || c == 10 then st
    else skipLineComment cps (advance st)

skipBlockComment :: String -> Array Int -> LexPos -> Int -> Either String LexPos
skipBlockComment file cps st depth =
  let c = cpAt st.idx cps
  in
    if c < 0 then Left (lexErr file st "unterminated block comment")
    else if c == 10 then skipBlockComment file cps (advanceNewline st) depth
    else if c == 123 && cpAt (st.idx + 1) cps == 45 then
      skipBlockComment file cps (advance (advance st)) (depth + 1)
    else if c == 45 && cpAt (st.idx + 1) cps == 125 then
      let st1 = advance (advance st)
      in if depth == 1 then Right st1 else skipBlockComment file cps st1 (depth - 1)
    else
      skipBlockComment file cps (advance st) depth

lexTripleString :: String -> (Int -> Int -> String) -> Array Int -> LexPos -> Int -> Either String { value :: String, next :: LexPos }
lexTripleString file sliceFn cps st startIdx =
  let c = cpAt st.idx cps
  in
    if c < 0 then Left (lexErr file st "unterminated triple-quoted string literal")
    else if c == 34 && cpAt (st.idx + 1) cps == 34 && cpAt (st.idx + 2) cps == 34 then
      let
        extra =
          if cpAt (st.idx + 3) cps == 34 then
            if cpAt (st.idx + 4) cps == 34 then 2 else 1
          else 0
        endIdx = st.idx + extra
        nextSt =
          if extra == 2 then advance (advance (advance (advance (advance st))))
          else if extra == 1 then advance (advance (advance (advance st)))
          else advance (advance (advance st))
      in
        Right
          { value: sliceFn startIdx endIdx
          , next: nextSt
          }
    else if c == 10 then
      lexTripleString file sliceFn cps (advanceNewline st) startIdx
    else
      lexTripleString file sliceFn cps (advance st) startIdx

lexString :: MuPerfOps -> String -> (Int -> Int -> String) -> Array Int -> LexPos -> Int -> Array Int -> Either String { value :: String, next :: LexPos }
lexString perf file sliceFn cps st startIdx acc =
  let c = cpAt st.idx cps
  in
    if c < 0 then Left (lexErr file st "unterminated string literal")
    else if c == 10 then Left (lexErr file st "unterminated string literal before newline")
    else if c == 34 then
      let
        value =
          if startIdx >= 0 && Array.null acc then
            sliceFn startIdx st.idx
          else
            perf.codePointsToString acc
      in
        Right { value, next: advance st }
    else if c == 92 then
      let
        baseAcc =
          if startIdx >= 0 then
            sliceArrRange cps startIdx st.idx
          else
            acc
        st1 = advance st
        c1 = cpAt st1.idx cps
      in
        if c1 == 32 || c1 == 9 || c1 == 13 || c1 == 10 then
          case skipStringGap file cps st1 of
            Left err -> Left err
            Right st2 -> lexString perf file sliceFn cps st2 (0 - 1) baseAcc
        else
          case lexEscape perf file sliceFn cps st1 of
            Left err -> Left err
            Right { ch, next } -> lexString perf file sliceFn cps next (0 - 1) (Array.snoc baseAcc ch)
    else if startIdx >= 0 then
      lexString perf file sliceFn cps (advance st) startIdx acc
    else
      lexString perf file sliceFn cps (advance st) (0 - 1) (Array.snoc acc c)

skipStringGap :: String -> Array Int -> LexPos -> Either String LexPos
skipStringGap file cps st =
  let c = cpAt st.idx cps
  in
    if c < 0 then Left (lexErr file st "unterminated string gap")
    else if c == 92 then Right (advance st)
    else if c == 10 then skipStringGap file cps (advanceNewline st)
    else if c == 32 || c == 9 || c == 13 then skipStringGap file cps (advance st)
    else Left (lexErr file st "expected closing `\\` in string gap")

lexChar :: MuPerfOps -> String -> (Int -> Int -> String) -> Array Int -> LexPos -> Either String { value :: Char, next :: LexPos }
lexChar perf file sliceFn cps st =
  let c = cpAt st.idx cps
  in
    if c < 0 || c == 10 then Left (lexErr file st "unterminated char literal")
    else if c == 39 then Left (lexErr file st "empty char literal")
    else if c == 92 then do
      { ch, next } <- lexEscape perf file sliceFn cps (advance st)
      expectClosingQuote (perf.charFromCode ch) next
    else
      expectClosingQuote (perf.charFromCode c) (advance st)
  where
  expectClosingQuote ch st1 =
    if cpAt st1.idx cps == 39 then Right { value: ch, next: advance st1 }
    else Left (lexErr file st1 "expected closing single quote in char literal")

lexEscape :: MuPerfOps -> String -> (Int -> Int -> String) -> Array Int -> LexPos -> Either String { ch :: Int, next :: LexPos }
lexEscape perf file sliceFn cps st =
  let c = cpAt st.idx cps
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
        res = lexHexDigits sliceFn cps st1
      in
        if res.text == "" then Left (lexErr file st "expected hex digits after \\x")
        else case perf.parseHexInt res.text of
          Nothing -> Left (lexErr file st ("invalid hex escape: \\x" <> res.text))
          Just code -> Right { ch: code, next: res.next }
    else
      Left (lexErr file st ("unsupported escape sequence: \\" <> perf.codePointsToString [ c ]))

lexHexDigits :: (Int -> Int -> String) -> Array Int -> LexPos -> { text :: String, next :: LexPos }
lexHexDigits sliceFn cps st0 = loop st0 0
  where
  loop st count =
    if count >= 6 then { text: sliceFn st0.idx st.idx, next: st }
    else if isHexDigit (cpAt st.idx cps) then loop (advance st) (count + 1)
    else { text: sliceFn st0.idx st.idx, next: st }

lexNumberOrInt :: MuPerfOps -> String -> Array Int -> Boolean -> LexPos -> Either String { kind :: TokenKind, next :: LexPos }
lexNumberOrInt perf file cps isNeg st0 =
  if cpAt st0.idx cps == 48 && (cpAt (st0.idx + 1) cps == 120 || cpAt (st0.idx + 1) cps == 88) then
    let
      hexStart = advance (advance st0)
      hexRes = scanHex hexStart []
      prefix = if isNeg then "-" else ""
    in
      case perf.parseHexInt (prefix <> hexRes.text) of
        Nothing -> Left (lexErr file st0 ("invalid hex integer literal: 0x" <> hexRes.text))
        Just n -> Right { kind: TokInt n, next: hexRes.next }
  else
    let
      intRes = scanDigits st0 []
      Tuple hasDot fracRes =
        if cpAt intRes.next.idx cps == 46 && isDigit (cpAt (intRes.next.idx + 1) cps) then
          Tuple true (scanDigits (advance intRes.next) (Array.snoc intRes.chars 46))
        else
          Tuple false intRes
      Tuple hasExp expRes =
        let e = cpAt fracRes.next.idx cps
        in
          if e == 101 || e == 69 then
            let
              stE = advance fracRes.next
              s = cpAt stE.idx cps
              Tuple signChars stAfterSign =
                if s == 43 then Tuple [ 101, 43 ] (advance stE)
                else if s == 45 then Tuple [ 101, 45 ] (advance stE)
                else Tuple [ 101 ] stE
            in
              if isDigit (cpAt stAfterSign.idx cps) then
                Tuple true (scanDigits stAfterSign (fracRes.chars <> signChars))
              else
                Tuple false fracRes
          else
            Tuple false fracRes
      raw = perf.codePointsToString expRes.chars
      text = if isNeg then "-" <> raw else raw
    in
      if hasDot || hasExp then
        case perf.parseNumber text of
          Nothing -> Left (lexErr file st0 ("invalid number literal: " <> text))
          Just n -> Right { kind: TokNumber n, next: expRes.next }
      else
        case Int.fromString text of
          Nothing -> Right { kind: TokBigInt text, next: expRes.next }
          Just n -> Right { kind: TokInt n, next: expRes.next }
  where
  scanDigits st chars =
    let c = cpAt st.idx cps
    in
      if isDigit c then scanDigits (advance st) (Array.snoc chars c)
      else if c == 95 && isDigit (cpAt (st.idx + 1) cps) then scanDigits (advance st) chars
      else { chars, next: st }
  scanHex st chars =
    let c = cpAt st.idx cps
    in
      if isHexDigit c then scanHex (advance st) (Array.snoc chars c)
      else if c == 95 then scanHex (advance st) chars
      else { text: perf.codePointsToString chars, next: st }

lexIdent :: MuPerfOps -> (Int -> Int -> String) -> Array Int -> LexPos -> { text :: String, next :: LexPos }
lexIdent perf sliceFn cps st0 = loop st0
  where
  loop st =
    if isIdentChar perf (cpAt st.idx cps) then loop (advance st)
    else { text: sliceFn st0.idx st.idx, next: st }

lexOp :: MuPerfOps -> (Int -> Int -> String) -> Array Int -> LexPos -> { text :: String, next :: LexPos }
lexOp perf sliceFn cps st0 = loop st0
  where
  loop st =
    if isOpChar perf (cpAt st.idx cps) then loop (advance st)
    else { text: sliceFn st0.idx st.idx, next: st }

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

isOpChar :: MuPerfOps -> Int -> Boolean
isOpChar perf c =
  if c < 128 then
    c == 33 || c == 35 || c == 36 || c == 37 || c == 38
      || c == 42 || c == 43 || c == 45 || c == 46 || c == 47
      || c == 58 || c == 60 || c == 61 || c == 62 || c == 63
      || c == 64 || c == 92 || c == 94 || c == 124 || c == 126
  else
    c /= 0x2200 && perf.isUnicodeOp c

isDigit :: Int -> Boolean
isDigit n = n >= 48 && n <= 57

isHexDigit :: Int -> Boolean
isHexDigit n = (n >= 48 && n <= 57) || (n >= 65 && n <= 70) || (n >= 97 && n <= 102)

isUpper :: MuPerfOps -> Int -> Boolean
isUpper perf n =
  if n < 128 then n >= 65 && n <= 90
  else perf.isUnicodeUpper n

isLower :: MuPerfOps -> Int -> Boolean
isLower perf n =
  if n < 128 then n >= 97 && n <= 122
  else perf.isUnicodeLower n

isIdentChar :: MuPerfOps -> Int -> Boolean
isIdentChar perf c = isLower perf c || isUpper perf c || isDigit c || c == 95 || c == 39

lexErr :: String -> LexPos -> String -> String
lexErr file st msg =
  file <> ":" <> show st.line <> ":" <> show st.col <> ": lex error: " <> msg
