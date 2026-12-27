module Mu.Diagnostic
  ( DiagnosticSeverity(..)
  , Diagnostic
  , mkError
  , mkWarning
  , mkErrorAt
  , mkWarningAt
  , diagnosticFromErrorString
  , formatDiagnosticText
  , diagnosticToPursJson
  , diagnosticsToPursJson
  ) where

import Prelude

import Data.Maybe (Maybe(..))
import Data.String.CodeUnits as SCU
import Mu.CoreFn.Types (SourceSpan)
import Mu.Pure as Pure

data DiagnosticSeverity
  = SevError
  | SevWarning

derive instance Eq DiagnosticSeverity

type Diagnostic =
  { severity :: DiagnosticSeverity
  , code :: String
  , message :: String
  , moduleName :: Maybe String
  , filename :: Maybe String
  , span :: Maybe SourceSpan
  }

mkError :: String -> String -> Diagnostic
mkError code message =
  { severity: SevError
  , code
  , message
  , moduleName: Nothing
  , filename: Nothing
  , span: Nothing
  }

mkWarning :: String -> String -> Diagnostic
mkWarning code message =
  { severity: SevWarning
  , code
  , message
  , moduleName: Nothing
  , filename: Nothing
  , span: Nothing
  }

mkErrorAt :: String -> String -> String -> SourceSpan -> String -> Diagnostic
mkErrorAt code modName filePath span message =
  { severity: SevError
  , code
  , message
  , moduleName: Just modName
  , filename: Just filePath
  , span: Just span
  }

mkWarningAt :: String -> String -> String -> SourceSpan -> String -> Diagnostic
mkWarningAt code modName filePath span message =
  { severity: SevWarning
  , code
  , message
  , moduleName: Just modName
  , filename: Just filePath
  , span: Just span
  }

-- | Parse a legacy `"file:line:col: ..."` error string into a structured `Diagnostic`
-- | carrying exact source position and standard PureScript `errorCode`.
diagnosticFromErrorString :: Maybe String -> Maybe String -> String -> Diagnostic
diagnosticFromErrorString mModName mFile raw =
  case parseLocPrefix raw of
    Just loc ->
      let
        sp =
          { name: loc.file
          , start: { line: loc.line, column: loc.col }
          , end: { line: loc.line, column: loc.col }
          }
      in
        { severity: SevError
        , code: classifyErrorCode loc.body
        , message: loc.body
        , moduleName: mModName
        , filename: Just loc.file
        , span: Just sp
        }
    Nothing ->
      { severity: SevError
      , code: classifyErrorCode raw
      , message: raw
      , moduleName: mModName
      , filename: mFile
      , span: Nothing
      }

classifyErrorCode :: String -> String
classifyErrorCode msg =
  if containsSub "lex error:" msg || containsSub "parse error:" msg || containsSub "unexpected token" msg || containsSub "unexpected EOF" msg then
    "ErrorParsingModule"
  else if containsSub "cannot unify" msg then
    "TypesDoNotUnify"
  else if containsSub "infinite type" msg then
    "InfiniteType"
  else if containsSub "no type class instance found" msg || containsSub "instance resolution depth exceeded" msg then
    "NoInstanceFound"
  else if containsSub "missing method" msg then
    "MissingClassMember"
  else if containsSub "unknown imported module" msg then
    "ModuleNotFound"
  else if containsSub "unknown identifier" msg || containsSub "unknown constructor" msg || containsSub "unknown type" msg || containsSub "unknown class" msg || containsSub "unknown operator" msg || containsSub "unknown fixity target" msg then
    "UnknownName"
  else if containsSub "ambiguous/non-associative operator" msg then
    "MixedAssociativityError"
  else if containsSub "cyclic type synonym" msg then
    "CycleInTypeSynonym"
  else if containsSub "cyclic module import" msg then
    "CycleInModules"
  else if containsSub "missing required fields" msg || containsSub "record row mismatch" msg then
    "PropertyIsMissing"
  else if containsSub "expects " msg && containsSub " argument" msg then
    "IncorrectConstructorArity"
  else if containsSub "PartialCase" msg || containsSub "cover all inputs" msg then
    "PartialCase"
  else if containsSub "has escaped its scope" msg then
    "EscapedSkolem"
  else if containsSub "cannot be exported without its sibling data constructors" msg then
    "TransitiveDctorExportError"
  else if containsSub "requires the following to also be exported" msg then
    "TransitiveExportError"
  else
    "MuError"

-- | Extract `file:line:col: rest` when `line` and `col` are positive decimal integers.
parseLocPrefix :: String -> Maybe { file :: String, line :: Int, col :: Int, body :: String }
parseLocPrefix s =
  let
    len = SCU.length s
    findColonSpace i =
      if i + 1 >= len then Nothing
      else if SCU.slice i (i + 2) s == ": " then Just i
      else findColonSpace (i + 1)
  in
    case findColonSpace 0 of
      Nothing -> Nothing
      Just endPrefix ->
        let
          prefix = SCU.slice 0 endPrefix s
          body = SCU.drop (endPrefix + 2) s
        in
          case findLastColon prefix (SCU.length prefix - 1) of
            Nothing -> Nothing
            Just c2 ->
              let colStr = SCU.drop (c2 + 1) prefix
              in case parseNat colStr of
                Nothing -> Nothing
                Just col ->
                  let prefix2 = SCU.take c2 prefix
                  in case findLastColon prefix2 (SCU.length prefix2 - 1) of
                    Nothing -> Nothing
                    Just c1 ->
                      let
                        lineStr = SCU.drop (c1 + 1) prefix2
                        file = SCU.take c1 prefix2
                      in
                        case parseNat lineStr of
                          Nothing -> Nothing
                          Just line ->
                            if file == "" then Nothing
                            else Just { file, line, col, body }
  where
  findLastColon str i =
    if i < 0 then Nothing
    else case SCU.charAt i str of
      Just ':' -> Just i
      _ -> findLastColon str (i - 1)

  parseNat str =
    let n = SCU.length str
    in if n == 0 then Nothing else goNat str 0 n 0

  goNat str i n acc =
    if i >= n then Just acc
    else case SCU.charAt i str of
      Just c ->
        case digitVal c of
          Nothing -> Nothing
          Just d -> goNat str (i + 1) n (acc * 10 + d)
      Nothing -> Nothing

  digitVal :: Char -> Maybe Int
  digitVal = case _ of
    '0' -> Just 0
    '1' -> Just 1
    '2' -> Just 2
    '3' -> Just 3
    '4' -> Just 4
    '5' -> Just 5
    '6' -> Just 6
    '7' -> Just 7
    '8' -> Just 8
    '9' -> Just 9
    _ -> Nothing

containsSub :: String -> String -> Boolean
containsSub needle hay =
  let
    nLen = SCU.length needle
    hLen = SCU.length hay
  in
    if nLen == 0 then true
    else if nLen > hLen then false
    else go 0 (hLen - nLen)
  where
  go i lim =
    if i > lim then false
    else if SCU.slice i (i + SCU.length needle) hay == needle then true
    else go (i + 1) lim

formatDiagnosticText :: Diagnostic -> String
formatDiagnosticText d =
  let
    kind = case d.severity of
      SevError -> "error"
      SevWarning -> "warning"
    loc = case d.span of
      Just sp | sp.start.line > 0 ->
        let
          fname =
            if sp.name /= "" then sp.name
            else case d.filename of
              Just f -> f
              Nothing -> "<unknown>"
        in
          fname <> ":" <> show sp.start.line <> ":" <> show sp.start.column <> ": "
      _ ->
        case d.filename of
          Just f | f /= "" -> f <> ": "
          _ -> ""
  in
    loc <> kind <> " [" <> d.code <> "]: " <> d.message

diagnosticsToPursJson :: Array Diagnostic -> Array Diagnostic -> String
diagnosticsToPursJson warnings errors =
  "{\"warnings\":["
    <> Pure.joinStrings "," (map diagnosticToPursJson warnings)
    <> "],\"errors\":["
    <> Pure.joinStrings "," (map diagnosticToPursJson errors)
    <> "]}"

diagnosticToPursJson :: Diagnostic -> String
diagnosticToPursJson d =
  let
    posJson = case d.span of
      Just sp | sp.start.line > 0 ->
        "{\"startLine\":" <> show sp.start.line
          <> ",\"startColumn\":" <> show sp.start.column
          <> ",\"endLine\":" <> show (if sp.end.line > 0 then sp.end.line else sp.start.line)
          <> ",\"endColumn\":" <> show (if sp.end.column > 0 then sp.end.column else sp.start.column)
          <> "}"
      _ -> "null"
    spansJson = case d.span of
      Just sp | sp.start.line > 0 ->
        let
          fname =
            if sp.name /= "" then sp.name
            else case d.filename of
              Just f -> f
              Nothing -> ""
        in
          "[{\"name\":" <> quoteJson fname
            <> ",\"start\":[" <> show sp.start.line <> "," <> show sp.start.column <> "]"
            <> ",\"end\":[" <> show (if sp.end.line > 0 then sp.end.line else sp.start.line) <> "," <> show (if sp.end.column > 0 then sp.end.column else sp.start.column) <> "]"
            <> "}]"
      _ -> "[]"
    errLink =
      "https://github.com/purescript/documentation/blob/master/errors/" <> d.code <> ".md"
  in
    "{\"message\":" <> quoteJson d.message
      <> ",\"errorCode\":" <> quoteJson d.code
      <> ",\"errorLink\":" <> quoteJson errLink
      <> ",\"moduleName\":" <> optStrJson d.moduleName
      <> ",\"filename\":" <> optStrJson d.filename
      <> ",\"position\":" <> posJson
      <> ",\"suggestion\":null"
      <> ",\"allSpans\":" <> spansJson
      <> "}"

optStrJson :: Maybe String -> String
optStrJson = case _ of
  Nothing -> "null"
  Just s -> quoteJson s

quoteJson :: String -> String
quoteJson s = "\"" <> Pure.escapeJsonString s <> "\""
