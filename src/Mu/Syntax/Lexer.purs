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
extractLeadingComments src =
  case SCU.charAt 0 src of
    Just c | c /= ' ' && c /= '\t' && c /= '\r' && c /= '\n' && c /= '-' && c /= '{' -> []
    Nothing -> []
    _ ->
      let
        prefixLen = 4096
      in
        if SCU.length src <= prefixLen then
          extractLeadingCommentsChars (SCU.toCharArray src) false
        else
          case extractLeadingCommentsCharsMaybe (SCU.toCharArray (SCU.take prefixLen src)) true of
            Just cs -> cs
            Nothing -> extractLeadingCommentsChars (SCU.toCharArray src) false

extractLeadingCommentsChars :: Array Char -> Boolean -> Array Comment
extractLeadingCommentsChars cs _ = case extractLeadingCommentsCharsMaybe cs false of
  Just res -> res
  Nothing -> []

extractLeadingCommentsCharsMaybe :: Array Char -> Boolean -> Maybe (Array Comment)
extractLeadingCommentsCharsMaybe cs truncated = go 0 []
  where
  len = Array.length cs
  ch i = Array.index cs i

  go i acc
    | i >= len = if truncated then Nothing else Just acc
    | otherwise = case ch i of
        Just ' ' -> go (i + 1) acc
        Just '\t' -> go (i + 1) acc
        Just '\r' -> go (i + 1) acc
        Just '\n' -> go (i + 1) acc
        Just '-' | ch (i + 1) == Just '-' ->
          let
            endIdx = scanLine (i + 2)
          in
            if truncated && endIdx >= len then Nothing
            else
              let
                textEnd =
                  if endIdx > i + 2 && ch (endIdx - 1) == Just '\r' then endIdx - 1
                  else endIdx
                nextIdx = if endIdx < len && ch endIdx == Just '\n' then endIdx + 1 else endIdx
              in
                go nextIdx (Array.snoc acc (LineComment (SCU.fromCharArray (Array.slice (i + 2) textEnd cs))))
        Just '{' | ch (i + 1) == Just '-' ->
          case scanBlock (i + 2) 1 of
            Nothing -> if truncated then Nothing else Just acc
            Just closeIdx ->
              go (closeIdx + 2) (Array.snoc acc (BlockComment (SCU.fromCharArray (Array.slice (i + 2) closeIdx cs))))
        _ ->
          if truncated && i + 2 >= len then Nothing else Just acc

  scanLine j
    | j >= len = j
    | ch j == Just '\n' = j
    | otherwise = scanLine (j + 1)

  scanBlock j depth
    | j >= len = Nothing
    | ch j == Just '{' && ch (j + 1) == Just '-' =
        scanBlock (j + 2) (depth + 1)
    | ch j == Just '-' && ch (j + 1) == Just '}' =
        if depth == 1 then Just j else scanBlock (j + 2) (depth - 1)
    | otherwise = scanBlock (j + 1) depth

type LexPos =
  { idx :: Int
  , line :: Int
  , col :: Int
  }

cpAt :: Int -> Array Int -> Int
cpAt idx cps = case Array.index cps idx of
  Just c -> c
  Nothing -> 0 - 1

sliceArrRange :: Array Int -> Int -> Int -> Array Int
sliceArrRange cps s e = Array.slice s e cps

tokenize :: String -> String -> Either String (Array Token)
tokenize = tokenizeWith purePerfOps

tokenizeWith :: MuPerfOps -> String -> String -> Either String (Array Token)
tokenizeWith perf file src =
  let cpSrc = perf.mkCodePointSource src
  in tokenizeLoop perf file cpSrc.slice cpSrc.cps

tokenizeLoop :: MuPerfOps -> String -> (Int -> Int -> String) -> Array Int -> Either String (Array Token)
tokenizeLoop perf file sliceFn cps =
  go 0 1 1 emptyBuf false true
  where
  mkSpan l1 c1 l2 c2 =
    { name: file
    , start: { line: l1, column: c1 }
    , end: { line: l2, column: c2 }
    }
  locErr line col msg =
    file <> ":" <> show line <> ":" <> show col <> ": lex error: " <> msg

  scanSpaces idx =
    let c = cpAt idx cps
    in if c == 32 || c == 9 || c == 13 then scanSpaces (idx + 1) else idx

  scanLineEnd idx =
    let c = cpAt idx cps
    in if c < 0 || c == 10 then idx else scanLineEnd (idx + 1)

  scanIdentEnd idx =
    if isIdentChar perf (cpAt idx cps) then scanIdentEnd (idx + 1) else idx

  scanOpEnd idx =
    if isOpChar perf (cpAt idx cps) then scanOpEnd (idx + 1) else idx

  -- Fast path for plain strings without escapes or newlines: scans raw indices.
  scanPlainString idx =
    let c = cpAt idx cps
    in if c == 34 || c == 92 || c == 10 || c < 0 then idx else scanPlainString (idx + 1)

  -- Fast path for plain decimal integer literals without `_`, `.`, `e`/`E`, or `0x`.
  scanPlainDigits idx =
    let c = cpAt idx cps
    in if c >= 48 && c <= 57 then scanPlainDigits (idx + 1) else idx

  -- IMPORTANT: keep `go` strictly self-tail-recursive (no mutual recursion via a helper
  -- like `emit1 -> go`) so AOT backends (purust/gopurs) lower `go` to an O(1)-stack loop.
  -- Track `adjUpper` (whether the immediately preceding char was the end of a `TokUpper`
  -- with no intervening whitespace/comment) and `allowsMinus` (unboxed booleans instead
  -- of allocating `Just tok` and cloning `Token` on every single token).
  go :: Int -> Int -> Int -> ChunkBuf Token -> Boolean -> Boolean -> Either String (Array Token)
  go idx line col buf adjUpper allowsMinus =
    let c = cpAt idx cps
    in
      if c < 0 then
        Right (finishBuf (pushBuf buf (Token TokEOF (mkSpan line col line col))))
      else if c == 32 || c == 9 || c == 13 then
        let endIdx = scanSpaces (idx + 1)
        in go endIdx line (col + (endIdx - idx)) buf false allowsMinus
      else if c == 10 then
        go (idx + 1) (line + 1) 1 buf false allowsMinus
      else if c == 45 && cpAt (idx + 1) cps == 45 then
        let endIdx = scanLineEnd (idx + 2)
        in go endIdx line (col + (endIdx - idx)) buf false allowsMinus
      else if c == 123 && cpAt (idx + 1) cps == 45 then
        case skipBlockComment file cps { idx: idx + 2, line, col: col + 2 } 1 of
          Left err -> Left err
          Right st1 -> go st1.idx st1.line st1.col buf false allowsMinus
      else if (c >= 97 && c <= 122) || c == 95 then
        let
          endIdx = scanIdentEnd (idx + 1)
          col2 = col + (endIdx - idx)
          kind = keywordOrLower (sliceFn idx endIdx)
          tok = Token kind (mkSpan line col line col2)
        in
          go endIdx line col2 (pushBuf buf tok) false (kindAllowsUnaryMinus kind)
      else if c >= 65 && c <= 90 then
        let
          endIdx = scanIdentEnd (idx + 1)
          col2 = col + (endIdx - idx)
          tok = Token (TokUpper (sliceFn idx endIdx)) (mkSpan line col line col2)
        in
          go endIdx line col2 (pushBuf buf tok) true false
      else if c == 40 || c == 41 || c == 91 || c == 93 || c == 123 || c == 125 || c == 44 || c == 96 || c == 0x2200 then
        let
          col1 = col + 1
          kind = singleCharKind c
          tok = Token kind (mkSpan line col line col1)
        in
          go (idx + 1) line col1 (pushBuf buf tok) false (c /= 41 && c /= 93 && c /= 125)
      else if c == 46 && adjUpper && isOpChar perf (cpAt (idx + 1) cps) then
        let
          col1 = col + 1
          tok = Token TokDot (mkSpan line col line col1)
        in
          go (idx + 1) line col1 (pushBuf buf tok) false true
      else if c == 34 then
        if cpAt (idx + 1) cps == 34 && cpAt (idx + 2) cps == 34 then
          let stStart = { idx: idx + 3, line, col: col + 3 }
          in case lexTripleString file sliceFn cps stStart stStart.idx of
            Left err -> Left err
            Right { value, next } ->
              let tok = Token (TokString value) (mkSpan line col next.line next.col)
              in go next.idx next.line next.col (pushBuf buf tok) false false
        else
          let
            startIdx = idx + 1
            endIdx = scanPlainString startIdx
            stopCh = cpAt endIdx cps
          in
            if stopCh == 34 then
              let
                nextIdx = endIdx + 1
                col2 = col + (nextIdx - idx)
                tok = Token (TokString (sliceFn startIdx endIdx)) (mkSpan line col line col2)
              in
                go nextIdx line col2 (pushBuf buf tok) false false
            else
              let stStart = { idx: startIdx, line, col: col + 1 }
              in case lexString perf file sliceFn cps stStart startIdx [] of
                Left err -> Left err
                Right { value, next } ->
                  let tok = Token (TokString value) (mkSpan line col next.line next.col)
                  in go next.idx next.line next.col (pushBuf buf tok) false false
      else if c == 39 then
        case lexChar perf file sliceFn cps { idx: idx + 1, line, col: col + 1 } of
          Left err -> Left err
          Right { value, next } ->
            let tok = Token (TokChar value) (mkSpan line col next.line next.col)
            in go next.idx next.line next.col (pushBuf buf tok) false false
      else if c == 45 && isDigit (cpAt (idx + 1) cps) && allowsMinus then
        let
          dStart = idx + 1
          dEnd = scanPlainDigits (dStart + 1)
          after = cpAt dEnd cps
        in
          if not (c == 45 && cpAt dStart cps == 48 && (after == 120 || after == 88))
            && after /= 46 && after /= 101 && after /= 69 && after /= 95 then
            let
              text = sliceFn idx dEnd
              kind = case Int.fromString text of
                Nothing -> TokBigInt text
                Just n -> TokInt n
              col2 = col + (dEnd - idx)
              tok = Token kind (mkSpan line col line col2)
            in
              go dEnd line col2 (pushBuf buf tok) false false
          else
            case lexNumberOrInt perf file cps true { idx: dStart, line, col: col + 1 } of
              Left err -> Left err
              Right { kind, next } ->
                let tok = Token kind (mkSpan line col next.line next.col)
                in go next.idx next.line next.col (pushBuf buf tok) false false
      else if isDigit c then
        let
          dEnd = scanPlainDigits (idx + 1)
          after = cpAt dEnd cps
        in
          if not (c == 48 && (after == 120 || after == 88))
            && after /= 46 && after /= 101 && after /= 69 && after /= 95 then
            let
              text = sliceFn idx dEnd
              kind = case Int.fromString text of
                Nothing -> TokBigInt text
                Just n -> TokInt n
              col2 = col + (dEnd - idx)
              tok = Token kind (mkSpan line col line col2)
            in
              go dEnd line col2 (pushBuf buf tok) false false
          else
            case lexNumberOrInt perf file cps false { idx, line, col } of
              Left err -> Left err
              Right { kind, next } ->
                let tok = Token kind (mkSpan line col next.line next.col)
                in go next.idx next.line next.col (pushBuf buf tok) false false
      else if isOpChar perf c then
        let
          endIdx = scanOpEnd (idx + 1)
          col2 = col + (endIdx - idx)
          kind = reservedOrOp (sliceFn idx endIdx)
          tok = Token kind (mkSpan line col line col2)
        in
          go endIdx line col2 (pushBuf buf tok) false true
      else if c >= 128 && isLower perf c then
        let
          endIdx = scanIdentEnd (idx + 1)
          col2 = col + (endIdx - idx)
          kind = keywordOrLower (sliceFn idx endIdx)
          tok = Token kind (mkSpan line col line col2)
        in
          go endIdx line col2 (pushBuf buf tok) false (kindAllowsUnaryMinus kind)
      else if c >= 128 && isUpper perf c then
        let
          endIdx = scanIdentEnd (idx + 1)
          col2 = col + (endIdx - idx)
          tok = Token (TokUpper (sliceFn idx endIdx)) (mkSpan line col line col2)
        in
          go endIdx line col2 (pushBuf buf tok) true false
      else
        Left (locErr line col ("unexpected character: " <> perf.codePointsToString [ c ]))

kindAllowsUnaryMinus :: TokenKind -> Boolean
kindAllowsUnaryMinus = case _ of
  TokLower _ -> false
  TokTrue -> false
  TokFalse -> false
  _ -> true

singleCharKind :: Int -> TokenKind
singleCharKind = case _ of
  40 -> TokLParen
  41 -> TokRParen
  91 -> TokLBracket
  93 -> TokRBracket
  123 -> TokLBrace
  125 -> TokRBrace
  44 -> TokComma
  96 -> TokBacktick
  _ -> TokForall

advance :: LexPos -> LexPos
advance st = { idx: st.idx + 1, line: st.line, col: st.col + 1 }

advanceNewline :: LexPos -> LexPos
advanceNewline st = { idx: st.idx + 1, line: st.line + 1, col: 1 }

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
          if extra == 2 then { idx: st.idx + 5, line: st.line, col: st.col + 5 }
          else if extra == 1 then { idx: st.idx + 4, line: st.line, col: st.col + 4 }
          else { idx: st.idx + 3, line: st.line, col: st.col + 3 }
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
isIdentChar perf c =
  if c < 128 then
    (c >= 97 && c <= 122) || (c >= 65 && c <= 90) || (c >= 48 && c <= 57) || c == 95 || c == 39
  else
    perf.isUnicodeLower c || perf.isUnicodeUpper c

lexErr :: String -> LexPos -> String -> String
lexErr file st msg =
  file <> ":" <> show st.line <> ":" <> show st.col <> ": lex error: " <> msg
