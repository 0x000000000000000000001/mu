module Mu.Pure
  ( PtrMemo(..)
  , purePtrMemo
  , ptrMemoApply
  , StrInterner(..)
  , pureStrInterner
  , internStr
  , ChunkList
  , BufTail
  , ChunkBuf
  , emptyBuf
  , pushBuf
  , finishBuf
  , DagPlan
  , CodePointSource
  , MuPerfOps
  , purePerfOps
  , joinStrings
  , joinInts
  , escapeJsonString
  , escapeLine
  , unescapeLine
  , splitLines
  , parseHexInt
  , parseNumber
  , charFromCode
  , stringToCodePoints
  , codePointsToString
  , mkCodePointSource
  , isUnicodeLower
  , isUnicodeUpper
  , isUnicodeOp
  , buildDagPlan
  , computeAncestors
  , runDagPure
  ) where

import Prelude

import Data.Array as Array
import Data.Char as Char
import Data.Foldable (foldl)
import Data.Int as Int
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set as Set
import Data.String.CodeUnits as SCU
import Data.Tuple (Tuple(..))

--------------------------------------------------------------------------------
-- Pointer-identity memoization capability (pure fallback = direct pass-through)
--------------------------------------------------------------------------------

newtype PtrMemo = PtrMemo (forall a b. (a -> b) -> a -> b)

purePtrMemo :: PtrMemo
purePtrMemo = PtrMemo (\f x -> f x)

ptrMemoApply :: forall a b. PtrMemo -> (a -> b) -> a -> b
ptrMemoApply (PtrMemo run) f x = run f x

-- Keep as a 1-constructor `data` (not `newtype`) so `Int -> StrInterner`
-- preserves arity 1 across AOT backends and `perf.newStrInterner cap` cannot
-- be eta-expanded into allocating a fresh interner on every `internStr` call.
data StrInterner = StrInterner (String -> String)

pureStrInterner :: StrInterner
pureStrInterner = StrInterner identity

internStr :: StrInterner -> String -> String
internStr (StrInterner f) s = f s

--------------------------------------------------------------------------------
-- Pure O(1)-amortized chunked array builder
--------------------------------------------------------------------------------

data BufTail a
  = BT0
  | BT1 a
  | BT2 a a
  | BT3 a a a
  | BT4 a a a a
  | BT5 a a a a a
  | BT6 a a a a a a
  | BT7 a a a a a a a

data ChunkList a
  = CLNil
  | CLCons (Array a) (ChunkList a)

type ChunkBuf a =
  { chunks :: ChunkList a
  , tail :: BufTail a
  , len :: Int
  }

emptyBuf :: forall a. ChunkBuf a
emptyBuf = { chunks: CLNil, tail: BT0, len: 0 }

pushBuf :: forall a. ChunkBuf a -> a -> ChunkBuf a
pushBuf b x = case b.tail of
  BT0 -> { chunks: b.chunks, tail: BT1 x, len: b.len + 1 }
  BT1 a0 -> { chunks: b.chunks, tail: BT2 a0 x, len: b.len + 1 }
  BT2 a0 a1 -> { chunks: b.chunks, tail: BT3 a0 a1 x, len: b.len + 1 }
  BT3 a0 a1 a2 -> { chunks: b.chunks, tail: BT4 a0 a1 a2 x, len: b.len + 1 }
  BT4 a0 a1 a2 a3 -> { chunks: b.chunks, tail: BT5 a0 a1 a2 a3 x, len: b.len + 1 }
  BT5 a0 a1 a2 a3 a4 -> { chunks: b.chunks, tail: BT6 a0 a1 a2 a3 a4 x, len: b.len + 1 }
  BT6 a0 a1 a2 a3 a4 a5 -> { chunks: b.chunks, tail: BT7 a0 a1 a2 a3 a4 a5 x, len: b.len + 1 }
  BT7 a0 a1 a2 a3 a4 a5 a6 ->
    { chunks: CLCons [ a0, a1, a2, a3, a4, a5, a6, x ] b.chunks, tail: BT0, len: b.len + 1 }

tailToArray :: forall a. BufTail a -> Array a
tailToArray = case _ of
  BT0 -> []
  BT1 a0 -> [ a0 ]
  BT2 a0 a1 -> [ a0, a1 ]
  BT3 a0 a1 a2 -> [ a0, a1, a2 ]
  BT4 a0 a1 a2 a3 -> [ a0, a1, a2, a3 ]
  BT5 a0 a1 a2 a3 a4 -> [ a0, a1, a2, a3, a4 ]
  BT6 a0 a1 a2 a3 a4 a5 -> [ a0, a1, a2, a3, a4, a5 ]
  BT7 a0 a1 a2 a3 a4 a5 a6 -> [ a0, a1, a2, a3, a4, a5, a6 ]

finishBuf :: forall a. ChunkBuf a -> Array a
finishBuf b =
  if b.len == 0 then []
  else case b.chunks of
    CLNil -> tailToArray b.tail
    _ ->
      let
        withTail = case b.tail of
          BT0 -> b.chunks
          _ -> CLCons (tailToArray b.tail) b.chunks
      in
        flattenCL (revCL withTail CLNil)
  where
  revCL cs acc = case cs of
    CLNil -> acc
    CLCons c rest -> revCL rest (CLCons c acc)

  flattenCL cs = case cs of
    CLNil -> []
    CLCons a CLNil -> a
    CLCons a (CLCons b1 CLNil) -> a <> b1
    CLCons a (CLCons b1 (CLCons c CLNil)) -> Array.concat [ a, b1, c ]
    CLCons a (CLCons b1 (CLCons c (CLCons d CLNil))) -> Array.concat [ a, b1, c, d ]
    CLCons a (CLCons b1 (CLCons c (CLCons d (CLCons e CLNil)))) -> Array.concat [ a, b1, c, d, e ]
    CLCons a (CLCons b1 (CLCons c (CLCons d (CLCons e (CLCons f CLNil))))) -> Array.concat [ a, b1, c, d, e, f ]
    CLCons a (CLCons b1 (CLCons c (CLCons d (CLCons e (CLCons f (CLCons g CLNil)))))) -> Array.concat [ a, b1, c, d, e, f, g ]
    CLCons a (CLCons b1 (CLCons c (CLCons d (CLCons e (CLCons f (CLCons g (CLCons h CLNil))))))) -> Array.concat [ a, b1, c, d, e, f, g, h ]
    _ -> flattenCL (revCL (group8 cs CLNil) CLNil)

  group8 cs acc = case cs of
    CLNil -> acc
    CLCons a (CLCons b1 (CLCons c (CLCons d (CLCons e (CLCons f (CLCons g (CLCons h rest))))))) ->
      group8 rest (CLCons (Array.concat [ a, b1, c, d, e, f, g, h ]) acc)
    CLCons a (CLCons b1 (CLCons c (CLCons d (CLCons e (CLCons f (CLCons g CLNil)))))) ->
      CLCons (Array.concat [ a, b1, c, d, e, f, g ]) acc
    CLCons a (CLCons b1 (CLCons c (CLCons d (CLCons e (CLCons f CLNil))))) ->
      CLCons (Array.concat [ a, b1, c, d, e, f ]) acc
    CLCons a (CLCons b1 (CLCons c (CLCons d (CLCons e CLNil)))) ->
      CLCons (Array.concat [ a, b1, c, d, e ]) acc
    CLCons a (CLCons b1 (CLCons c (CLCons d CLNil))) ->
      CLCons (Array.concat [ a, b1, c, d ]) acc
    CLCons a (CLCons b1 (CLCons c CLNil)) ->
      CLCons (Array.concat [ a, b1, c ]) acc
    CLCons a (CLCons b1 CLNil) ->
      CLCons (a <> b1) acc
    CLCons a CLNil ->
      CLCons a acc

--------------------------------------------------------------------------------
-- DAG Plan & Overridable Algorithmic Performance Hooks
--------------------------------------------------------------------------------

type DagPlan =
  { depFlat :: Array Int
  , depOffsets :: Array Int
  , order :: Array Int
  }

type CodePointSource =
  { cps :: Array Int
  , slice :: Int -> Int -> String
  }

type MuPerfOps =
  { newPtrMemo :: Int -> PtrMemo
  , newStrInterner :: Int -> StrInterner
  , joinStrings :: String -> Array String -> String
  , joinInts :: String -> Array Int -> String
  , escapeJsonString :: String -> String
  , escapeLine :: String -> String
  , unescapeLine :: String -> String
  , splitLines :: String -> Array String
  , parseNumber :: String -> Maybe Number
  , parseHexInt :: String -> Maybe Int
  , charFromCode :: Int -> Char
  , mkCodePointSource :: String -> CodePointSource
  , codePointsToString :: Array Int -> String
  , isUnicodeLower :: Int -> Boolean
  , isUnicodeUpper :: Int -> Boolean
  , isUnicodeOp :: Int -> Boolean
  , buildDagPlan :: Array String -> Array String -> DagPlan
  , computeAncestors :: Array Int -> Array Int -> Array Int -> Array Boolean
  }

-- | 100% pure PureScript implementation of all algorithmic helpers (zero FFI).
purePerfOps :: MuPerfOps
purePerfOps =
  { newPtrMemo: \_ -> purePtrMemo
  , newStrInterner: \_ -> pureStrInterner
  , joinStrings
  , joinInts
  , escapeJsonString
  , escapeLine
  , unescapeLine
  , splitLines
  , parseNumber
  , parseHexInt
  , charFromCode
  , mkCodePointSource
  , codePointsToString
  , isUnicodeLower
  , isUnicodeUpper
  , isUnicodeOp
  , buildDagPlan
  , computeAncestors
  }

--------------------------------------------------------------------------------
-- String Joining & Escaping (Pure O(n log n) / O(n))
--------------------------------------------------------------------------------

-- | Balanced binary-tree join: O(n log n) total copying even on large arrays.
joinStrings :: String -> Array String -> String
joinStrings sep xs =
  let n = Array.length xs
  in if n == 0 then "" else go 0 n
  where
  at i = case Array.index xs i of
    Just s -> s
    Nothing -> ""
  go lo hi =
    let len = hi - lo
    in
      if len == 1 then at lo
      else if len == 2 then at lo <> sep <> at (lo + 1)
      else
        let mid = lo + (len / 2)
        in go lo mid <> sep <> go mid hi

joinInts :: String -> Array Int -> String
joinInts sep xs = joinStrings sep (map show xs)

hexDigitStr :: Int -> String
hexDigitStr n = case n of
  0 -> "0"
  1 -> "1"
  2 -> "2"
  3 -> "3"
  4 -> "4"
  5 -> "5"
  6 -> "6"
  7 -> "7"
  8 -> "8"
  9 -> "9"
  10 -> "a"
  11 -> "b"
  12 -> "c"
  13 -> "d"
  14 -> "e"
  _ -> "f"

escapeJsonString :: String -> String
escapeJsonString s =
  let
    cs = SCU.toCharArray s
    n = Array.length cs
    hex4 c =
      let
        d0 = c / 4096
        r0 = c - d0 * 4096
        d1 = r0 / 256
        r1 = r0 - d1 * 256
        d2 = r1 / 16
        d3 = r1 - d2 * 16
      in
        "\\u" <> hexDigitStr d0 <> hexDigitStr d1 <> hexDigitStr d2 <> hexDigitStr d3
    needs i =
      if i >= n then false
      else case Array.index cs i of
        Nothing -> false
        Just ch ->
          let c = Char.toCharCode ch
          in if c < 32 || c == 34 || c == 92 || (c >= 0xD800 && c <= 0xDFFF) then true else needs (i + 1)
  in
    if not (needs 0) then s
    else
      let
        go i segStart out =
          if i >= n then
            let
              out' =
                if segStart < n then pushBuf out (SCU.fromCharArray (Array.slice segStart n cs))
                else out
            in
              joinStrings "" (finishBuf out')
          else case Array.index cs i of
            Nothing -> go n segStart out
            Just ch ->
              let c = Char.toCharCode ch
              in
                if c >= 0xD800 && c <= 0xDBFF then
                  let
                    isValidPair = case Array.index cs (i + 1) of
                      Just ch2 ->
                        let c2 = Char.toCharCode ch2
                        in c2 >= 0xDC00 && c2 <= 0xDFFF
                      Nothing -> false
                  in
                    if isValidPair then
                      go (i + 2) segStart out
                    else
                      let
                        out1 =
                          if segStart < i then pushBuf out (SCU.fromCharArray (Array.slice segStart i cs))
                          else out
                      in
                        go (i + 1) (i + 1) (pushBuf out1 (hex4 c))
                else if c >= 0xDC00 && c <= 0xDFFF then
                  let
                    out1 =
                      if segStart < i then pushBuf out (SCU.fromCharArray (Array.slice segStart i cs))
                      else out
                  in
                    go (i + 1) (i + 1) (pushBuf out1 (hex4 c))
                else if c >= 32 && c /= 34 && c /= 92 then
                  go (i + 1) segStart out
                else
                  let
                    out1 =
                      if segStart < i then pushBuf out (SCU.fromCharArray (Array.slice segStart i cs))
                      else out
                    esc =
                      if c == 34 then "\\\""
                      else if c == 92 then "\\\\"
                      else if c == 10 then "\\n"
                      else if c == 13 then "\\r"
                      else if c == 9 then "\\t"
                      else
                        let
                          hi = c / 16
                          lo = c - hi * 16
                        in
                          "\\u00" <> hexDigitStr hi <> hexDigitStr lo
                  in
                    go (i + 1) (i + 1) (pushBuf out1 esc)
      in
        go 0 0 emptyBuf

escapeLine :: String -> String
escapeLine s =
  let
    cs = SCU.toCharArray s
    n = Array.length cs
    needs i =
      if i >= n then false
      else case Array.index cs i of
        Nothing -> false
        Just ch ->
          let c = Char.toCharCode ch
          in if c == 92 || c == 10 || c == 13 || c == 9 then true else needs (i + 1)
  in
    if not (needs 0) then s
    else
      let
        go i segStart out =
          if i >= n then
            let
              out' =
                if segStart < n then pushBuf out (SCU.fromCharArray (Array.slice segStart n cs))
                else out
            in
              joinStrings "" (finishBuf out')
          else case Array.index cs i of
            Nothing -> go n segStart out
            Just ch ->
              let c = Char.toCharCode ch
              in
                if c /= 92 && c /= 10 && c /= 13 && c /= 9 then
                  go (i + 1) segStart out
                else
                  let
                    out1 =
                      if segStart < i then pushBuf out (SCU.fromCharArray (Array.slice segStart i cs))
                      else out
                    esc =
                      if c == 92 then "\\\\"
                      else if c == 10 then "\\n"
                      else if c == 13 then "\\r"
                      else "\\t"
                  in
                    go (i + 1) (i + 1) (pushBuf out1 esc)
      in
        go 0 0 emptyBuf

unescapeLine :: String -> String
unescapeLine s =
  let
    cs = SCU.toCharArray s
    n = Array.length cs
    hasSlash i =
      if i >= n then false
      else case Array.index cs i of
        Just '\\' -> true
        _ -> hasSlash (i + 1)
  in
    if not (hasSlash 0) then s
    else
      let
        go i segStart out =
          if i >= n then
            let
              out' =
                if segStart < n then pushBuf out (SCU.fromCharArray (Array.slice segStart n cs))
                else out
            in
              joinStrings "" (finishBuf out')
          else case Array.index cs i of
            Just '\\' | i + 1 < n ->
              let
                out1 =
                  if segStart < i then pushBuf out (SCU.fromCharArray (Array.slice segStart i cs))
                  else out
                rep = case Array.index cs (i + 1) of
                  Just 'n' -> "\n"
                  Just 'r' -> "\r"
                  Just 't' -> "\t"
                  Just '\\' -> "\\"
                  Just other -> "\\" <> SCU.singleton other
                  Nothing -> "\\"
              in
                go (i + 2) (i + 2) (pushBuf out1 rep)
            _ -> go (i + 1) segStart out
      in
        go 0 0 emptyBuf

splitLines :: String -> Array String
splitLines s =
  let
    cs = SCU.toCharArray s
    n = Array.length cs
    go i segStart out =
      if i >= n then
        finishBuf (pushBuf out (SCU.fromCharArray (Array.slice segStart n cs)))
      else case Array.index cs i of
        Just '\n' ->
          let line = SCU.fromCharArray (Array.slice segStart i cs)
          in go (i + 1) (i + 1) (pushBuf out line)
        _ -> go (i + 1) segStart out
  in
    go 0 0 emptyBuf

--------------------------------------------------------------------------------
-- Pure Number & Hex Parsing
--------------------------------------------------------------------------------

hexVal :: Int -> Maybe Int
hexVal c =
  if c >= 48 && c <= 57 then Just (c - 48)
  else if c >= 65 && c <= 70 then Just (c - 55)
  else if c >= 97 && c <= 102 then Just (c - 87)
  else Nothing

parseHexInt :: String -> Maybe Int
parseHexInt s =
  let
    cs = SCU.toCharArray s
    n = Array.length cs
  in
    if n == 0 then Nothing
    else
      let
        Tuple isNeg startIdx = case Array.index cs 0 of
          Just '-' -> Tuple true 1
          Just '+' -> Tuple false 1
          _ -> Tuple false 0
        go i acc digits =
          if i >= n then
            if digits == 0 then Nothing
            else Just (if isNeg then 0 - acc else acc)
          else case Array.index cs i of
            Nothing -> Nothing
            Just ch -> case hexVal (Char.toCharCode ch) of
              Nothing -> Nothing
              Just d -> go (i + 1) (acc * 16 + d) (digits + 1)
      in
        go startIdx 0 0

pow10 :: Int -> Number
pow10 = go 1.0 10.0
  where
  go acc base e =
    if e <= 0 then acc
    else
      let
        half = e / 2
        isOdd = e - half * 2 == 1
        acc' = if isOdd then acc * base else acc
      in
        go acc' (base * base) half

scalePow10 :: Number -> Int -> Number
scalePow10 x p =
  if p == 0 || x == 0.0 then x
  else if p > 0 then
    if p > 300 then (x * pow10 300) * pow10 (p - 300)
    else x * pow10 p
  else
    let q = 0 - p
    in
      if q > 300 then (x / pow10 300) / pow10 (q - 300)
      else x / pow10 q

parseNumber :: String -> Maybe Number
parseNumber s =
  let
    cs = SCU.toCharArray s
    n = Array.length cs
  in
    if n == 0 then Nothing
    else
      let
        Tuple isNeg i0 = case Array.index cs 0 of
          Just '-' -> Tuple true 1
          Just '+' -> Tuple false 1
          _ -> Tuple false 0

        codeAt i = case Array.index cs i of
          Just ch -> Char.toCharCode ch
          Nothing -> 0 - 1

        readIntPart i acc count =
          let c = codeAt i
          in
            if c >= 48 && c <= 57 then
              readIntPart (i + 1) (acc * 10.0 + Int.toNumber (c - 48)) (count + 1)
            else
              { idx: i, val: acc, count }

        readFracPart i acc fCount =
          let c = codeAt i
          in
            if c >= 48 && c <= 57 then
              readFracPart (i + 1) (acc * 10.0 + Int.toNumber (c - 48)) (fCount + 1)
            else
              { idx: i, val: acc, fCount }

        readExpDigits i acc count =
          let c = codeAt i
          in
            if c >= 48 && c <= 57 then
              readExpDigits (i + 1) (acc * 10 + (c - 48)) (count + 1)
            else
              { idx: i, val: acc, count }

        p1 = readIntPart i0 0.0 0
        p2 =
          if codeAt p1.idx == 46 then
            readFracPart (p1.idx + 1) p1.val 0
          else
            { idx: p1.idx, val: p1.val, fCount: 0 }
        totalDigits = p1.count + p2.fCount
      in
        if totalDigits == 0 then Nothing
        else
          let
            ec = codeAt p2.idx
          in
            if ec == 101 || ec == 69 then
              let
                Tuple expNeg eStart =
                  let sc = codeAt (p2.idx + 1)
                  in
                    if sc == 45 then Tuple true (p2.idx + 2)
                    else if sc == 43 then Tuple false (p2.idx + 2)
                    else Tuple false (p2.idx + 1)
                pe = readExpDigits eStart 0 0
              in
                if pe.count == 0 || pe.idx /= n then Nothing
                else
                  let
                    eVal = if expNeg then 0 - pe.val else pe.val
                    scaled = scalePow10 p2.val (eVal - p2.fCount)
                  in
                    if scaled - scaled /= 0.0 then Nothing
                    else Just (if isNeg then (0.0 - 1.0) * scaled else scaled)
            else if p2.idx /= n then Nothing
            else
              let scaled = scalePow10 p2.val (0 - p2.fCount)
              in
                if scaled - scaled /= 0.0 then Nothing
                else Just (if isNeg then (0.0 - 1.0) * scaled else scaled)

--------------------------------------------------------------------------------
-- Pure CodePoints & Character Classification
--------------------------------------------------------------------------------

asciiChars :: Array Char
asciiChars =
  [ '\x00', '\x01', '\x02', '\x03', '\x04', '\x05', '\x06', '\x07'
  , '\x08', '\x09', '\x0a', '\x0b', '\x0c', '\x0d', '\x0e', '\x0f'
  , '\x10', '\x11', '\x12', '\x13', '\x14', '\x15', '\x16', '\x17'
  , '\x18', '\x19', '\x1a', '\x1b', '\x1c', '\x1d', '\x1e', '\x1f'
  , ' ', '!', '"', '#', '$', '%', '&', '\''
  , '(', ')', '*', '+', ',', '-', '.', '/'
  , '0', '1', '2', '3', '4', '5', '6', '7'
  , '8', '9', ':', ';', '<', '=', '>', '?'
  , '@', 'A', 'B', 'C', 'D', 'E', 'F', 'G'
  , 'H', 'I', 'J', 'K', 'L', 'M', 'N', 'O'
  , 'P', 'Q', 'R', 'S', 'T', 'U', 'V', 'W'
  , 'X', 'Y', 'Z', '[', '\\', ']', '^', '_'
  , '`', 'a', 'b', 'c', 'd', 'e', 'f', 'g'
  , 'h', 'i', 'j', 'k', 'l', 'm', 'n', 'o'
  , 'p', 'q', 'r', 's', 't', 'u', 'v', 'w'
  , 'x', 'y', 'z', '{', '|', '}', '~', '\x7f'
  ]

charFromCode :: Int -> Char
charFromCode code =
  if code >= 0 && code < 128 then
    case Array.index asciiChars code of
      Just ch -> ch
      Nothing -> '?'
  else case code of
    0x00a0 -> '\x00a0'
    0x00b7 -> '\x00b7'
    0x00d7 -> '\x00d7'
    0x00f7 -> '\x00f7'
    0x03bb -> '\x03bb'
    0x03bc -> '\x03bc'
    0x2018 -> '\x2018'
    0x2019 -> '\x2019'
    0x201c -> '\x201c'
    0x201d -> '\x201d'
    0x2026 -> '\x2026'
    0x2190 -> '\x2190'
    0x2192 -> '\x2192'
    0x21d0 -> '\x21d0'
    0x21d2 -> '\x21d2'
    0x2200 -> '\x2200'
    0x2218 -> '\x2218'
    0x2237 -> '\x2237'
    0x2260 -> '\x2260'
    0x2264 -> '\x2264'
    0x2265 -> '\x2265'
    _ -> '\xfffd'

stringToCodePoints :: String -> Array Int
stringToCodePoints s =
  let
    cs = SCU.toCharArray s
    n = Array.length cs
    go i acc =
      if i >= n then finishBuf acc
      else case Array.index cs i of
        Nothing -> finishBuf acc
        Just ch ->
          let c = Char.toCharCode ch
          in
            if c >= 0xd800 && c <= 0xdbff && i + 1 < n then
              case Array.index cs (i + 1) of
                Just ch2 ->
                  let c2 = Char.toCharCode ch2
                  in
                    if c2 >= 0xdc00 && c2 <= 0xdfff then
                      let cp = 0x10000 + (c - 0xd800) * 1024 + (c2 - 0xdc00)
                      in go (i + 2) (pushBuf acc cp)
                    else
                      go (i + 1) (pushBuf acc c)
                Nothing -> go (i + 1) (pushBuf acc c)
            else
              go (i + 1) (pushBuf acc c)
  in
    go 0 emptyBuf

codePointsToString :: Array Int -> String
codePointsToString cps =
  let
    go i acc =
      case Array.index cps i of
        Nothing -> SCU.fromCharArray (finishBuf acc)
        Just cp ->
          if cp > 0xffff then
            let
              u = cp - 0x10000
              hi = 0xd800 + (u / 1024)
              lo = 0xdc00 + (u - (u / 1024) * 1024)
            in
              go (i + 1) (pushBuf (pushBuf acc (charFromCode hi)) (charFromCode lo))
          else
            go (i + 1) (pushBuf acc (charFromCode cp))
  in
    go 0 emptyBuf

mkCodePointSource :: String -> CodePointSource
mkCodePointSource src =
  let
    cps = stringToCodePoints src
    n = Array.length cps
    isBmp = SCU.length src == n
  in
    { cps
    , slice: \start end ->
        let
          s = if start < 0 then 0 else start
          e = if end > n then n else end
        in
          if s >= e then ""
          else sliceRangePure src isBmp cps s e
    }

sliceRangePure :: String -> Boolean -> Array Int -> Int -> Int -> String
sliceRangePure src isBmp cps s e = go s true emptyBuf
  where
  go i allAscii acc =
    if i >= e then
      if allAscii || not isBmp then
        SCU.fromCharArray (finishBuf acc)
      else
        SCU.slice s e src
    else case Array.index cps i of
      Nothing ->
        if allAscii || not isBmp then SCU.fromCharArray (finishBuf acc) else SCU.slice s e src
      Just cp ->
        if cp >= 0 && cp < 128 then
          go (i + 1) allAscii (pushBuf acc (charFromCode cp))
        else if isBmp then
          SCU.slice s e src
        else if cp > 0xffff then
          let
            u = cp - 0x10000
            hi = 0xd800 + (u / 1024)
            lo = 0xdc00 + (u - (u / 1024) * 1024)
          in
            go (i + 1) false (pushBuf (pushBuf acc (charFromCode hi)) (charFromCode lo))
        else
          go (i + 1) false (pushBuf acc (charFromCode cp))

isUnicodeLower :: Int -> Boolean
isUnicodeLower cp =
  (cp >= 0x00df && cp <= 0x00f6)
    || (cp >= 0x00f8 && cp <= 0x00ff)
    || (cp >= 0x0101 && cp <= 0x017f)
    || (cp >= 0x03b1 && cp <= 0x03c9)
    || (cp >= 0x03ac && cp <= 0x03ce)
    || (cp >= 0x0430 && cp <= 0x044f)

isUnicodeUpper :: Int -> Boolean
isUnicodeUpper cp =
  (cp >= 0x00c0 && cp <= 0x00d6)
    || (cp >= 0x00d8 && cp <= 0x00de)
    || (cp >= 0x0391 && cp <= 0x03a9)
    || (cp >= 0x0410 && cp <= 0x042f)

isUnicodeOp :: Int -> Boolean
isUnicodeOp cp =
  (cp >= 0x00a1 && cp <= 0x00bf)
    || cp == 0x00d7
    || cp == 0x00f7
    || (cp >= 0x2010 && cp <= 0x206f)
    || (cp >= 0x2190 && cp <= 0x23ff)
    || (cp >= 0x25a0 && cp <= 0x27ff)
    || (cp >= 0x2900 && cp <= 0x2bff)

--------------------------------------------------------------------------------
-- Pure Deterministic Kahn Topological Sort (buildDagPlan) & Graph Helpers
--------------------------------------------------------------------------------

data MinHeap a
  = HLeaf
  | HNode Int a (MinHeap a) (MinHeap a)

heapRank :: forall a. MinHeap a -> Int
heapRank = case _ of
  HLeaf -> 0
  HNode r _ _ _ -> r

heapMake :: forall a. a -> MinHeap a -> MinHeap a -> MinHeap a
heapMake x a b =
  if heapRank a >= heapRank b then HNode (heapRank b + 1) x a b
  else HNode (heapRank a + 1) x b a

heapMerge :: forall a. Ord a => MinHeap a -> MinHeap a -> MinHeap a
heapMerge h1 h2 = case h1, h2 of
  HLeaf, _ -> h2
  _, HLeaf -> h1
  HNode _ x a1 b1, HNode _ y a2 b2 ->
    if x <= y then heapMake x a1 (heapMerge b1 h2)
    else heapMake y a2 (heapMerge h1 b2)

heapPush :: forall a. Ord a => a -> MinHeap a -> MinHeap a
heapPush x h = heapMerge (HNode 1 x HLeaf HLeaf) h

heapPop :: forall a. Ord a => MinHeap a -> Maybe (Tuple a (MinHeap a))
heapPop = case _ of
  HLeaf -> Nothing
  HNode _ x a b -> Just (Tuple x (heapMerge a b))

splitCsv :: String -> Array String
splitCsv s =
  if s == "" then []
  else
    let
      cs = SCU.toCharArray s
      n = Array.length cs
      go i segStart out =
        if i >= n then
          let out' = if segStart < n then pushBuf out (SCU.fromCharArray (Array.slice segStart n cs)) else out
          in finishBuf out'
        else case Array.index cs i of
          Just ',' ->
            let
              out' =
                if segStart < i then pushBuf out (SCU.fromCharArray (Array.slice segStart i cs))
                else out
            in
              go (i + 1) (i + 1) out'
          _ -> go (i + 1) segStart out
    in
      go 0 0 emptyBuf

-- | Pure O((V + E) log V) deterministic Kahn topological sort matching `Host.buildDagPlan`.
buildDagPlan :: Array String -> Array String -> DagPlan
buildDagPlan names depCsvs =
  let
    n = Array.length names
  in
    if n == 0 then
      { order: [], depOffsets: [ 0 ], depFlat: [] }
    else
      let
        nameToIdx :: Map String Int
        nameToIdx =
          foldl
            (\m (Tuple i nm) -> Map.insert nm i m)
            Map.empty
            (Array.mapWithIndex Tuple names)

        nameAt i = case Array.index names i of
          Just nm -> nm
          Nothing -> ""

        csvAt i = case Array.index depCsvs i of
          Just c -> c
          Nothing -> ""

        buildEdges i localMap revMap indegMap =
          if i >= n then { localMap, revMap, indegMap }
          else
            let
              depsRaw = splitCsv (csvAt i)
              step acc depName =
                case Map.lookup depName nameToIdx of
                  Nothing -> acc
                  Just dIdx ->
                    if dIdx == i || Set.member dIdx acc.seen then acc
                    else
                      { seen: Set.insert dIdx acc.seen
                      , deps: pushBuf acc.deps dIdx
                      , rev:
                          let
                            prev = case Map.lookup dIdx acc.rev of
                              Just xs -> xs
                              Nothing -> emptyBuf
                          in
                            Map.insert dIdx (pushBuf prev i) acc.rev
                      , deg: acc.deg + 1
                      }
              r = foldl step { seen: Set.empty, deps: emptyBuf, rev: revMap, deg: 0 } depsRaw
            in
              buildEdges
                (i + 1)
                (Map.insert i (finishBuf r.deps) localMap)
                r.rev
                (Map.insert i r.deg indegMap)

        g = buildEdges 0 Map.empty Map.empty Map.empty

        initHeap i h =
          if i >= n then h
          else
            let
              deg = case Map.lookup i g.indegMap of
                Just d -> d
                Nothing -> 0
              h' = if deg == 0 then heapPush (Tuple (nameAt i) i) h else h
            in
              initHeap (i + 1) h'

        kahn heap indeg orderBuf posMap count =
          case heapPop heap of
            Nothing -> { order: finishBuf orderBuf, posMap, count }
            Just (Tuple (Tuple _ u) heap1) ->
              let
                posMap' = Map.insert u count posMap
                orderBuf' = pushBuf orderBuf u
                revs = case Map.lookup u g.revMap of
                  Just buf -> finishBuf buf
                  Nothing -> []
                upd st v =
                  let
                    d = case Map.lookup v st.indeg of
                      Just k -> k - 1
                      Nothing -> 0
                    indeg' = Map.insert v d st.indeg
                    heap' = if d == 0 then heapPush (Tuple (nameAt v) v) st.heap else st.heap
                  in
                    { indeg: indeg', heap: heap' }
                st2 = foldl upd { indeg, heap: heap1 } revs
              in
                kahn st2.heap st2.indeg orderBuf' posMap' (count + 1)

        res = kahn (initHeap 0 HLeaf) g.indegMap emptyBuf Map.empty 0
      in
        if res.count < n then
          { order: [ 0 - 1 ], depOffsets: [ 0 ], depFlat: [] }
        else
          let
            buildCsr newIdx flatBuf offBuf flatLen =
              if newIdx >= n then
                { order: res.order, depOffsets: finishBuf offBuf, depFlat: finishBuf flatBuf }
              else
                let
                  origIdx = case Array.index res.order newIdx of
                    Just idx -> idx
                    Nothing -> 0
                  deps = case Map.lookup origIdx g.localMap of
                    Just ds -> ds
                    Nothing -> []
                  step acc d =
                    let
                      p = case Map.lookup d res.posMap of
                        Just pos -> pos
                        Nothing -> 0
                    in
                      { flat: pushBuf acc.flat p, len: acc.len + 1 }
                  r2 = foldl step { flat: flatBuf, len: flatLen } deps
                in
                  buildCsr (newIdx + 1) r2.flat (pushBuf offBuf r2.len) r2.len
          in
            buildCsr 0 emptyBuf (pushBuf emptyBuf 0) 0

-- | Pure O(V + E) CSR ancestor reachability (matching `Host.computeAncestors`).
computeAncestors :: Array Int -> Array Int -> Array Int -> Array Boolean
computeAncestors depOffsets depFlat seeds =
  let
    n = Array.length depOffsets - 1
  in
    if n <= 0 then []
    else
      let
        offAt i = case Array.index depOffsets i of
          Just x -> x
          Nothing -> 0
        flatAt i = case Array.index depFlat i of
          Just x -> x
          Nothing -> 0 - 1
        seedInit =
          foldl
            (\st s ->
              if s >= 0 && s < n && not (Set.member s st.vis) then
                { vis: Set.insert s st.vis, stack: Array.cons s st.stack }
              else st
            )
            { vis: Set.empty, stack: [] }
            seeds
        dfs vis stack = case Array.uncons stack of
          Nothing -> vis
          Just { head: u, tail } ->
            let
              start = offAt u
              end = offAt (u + 1)
              pushDeps k v st =
                if k >= end then { vis: v, stack: st }
                else
                  let d = flatAt k
                  in
                    if d >= 0 && d < n && not (Set.member d v) then
                      pushDeps (k + 1) (Set.insert d v) (Array.cons d st)
                    else
                      pushDeps (k + 1) v st
              nxt = pushDeps start vis tail
            in
              dfs nxt.vis nxt.stack
        visited = dfs seedInit.vis seedInit.stack
        buildOut i acc =
          if i >= n then finishBuf acc
          else buildOut (i + 1) (pushBuf acc (Set.member i visited))
      in
        buildOut 0 emptyBuf

-- | Pure sequential fallback for `runDag` (topological order 0..n-1).
runDagPure
  :: forall env res
   . Int
  -> Array Int
  -> Array Int
  -> Array Int
  -> env
  -> (env -> Int -> res)
  -> (res -> env -> env)
  -> (res -> Boolean)
  -> Array res
runDagPure _ _ _ priorities initEnv worker commit isErr =
  let
    n = Array.length priorities
    go i env acc =
      if i >= n then finishBuf acc
      else
        let res = worker env i
        in
          if isErr res then [ res ]
          else go (i + 1) (commit res env) (pushBuf acc res)
  in
    go 0 initEnv emptyBuf
