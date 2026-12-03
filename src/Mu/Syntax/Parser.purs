module Mu.Syntax.Parser
  ( parseModule
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Mu.CoreFn.Types (ModuleName, SourceSpan)
import Mu.Syntax.Ast (CaseBranch, DataCtorDecl, Decl(..), ImportDecl, LetBinding, SurfaceBinder(..), SurfaceExpr(..), SurfaceModule, TypeExpr(..))
import Mu.Syntax.Token (Token, TokenKind(..))

type ParseState =
  { tokens :: Array Token
  , pos :: Int
  }

type P a = ParseState -> Either String (Tuple a ParseState)

parseModule :: Array Token -> Either String SurfaceModule
parseModule tokens =
  let st0 = { tokens, pos: 0 }
  in
    case pModule st0 of
      Left err -> Left err
      Right (Tuple mod _) -> Right mod

pModule :: P SurfaceModule
pModule st0 = do
  Tuple startTok st1 <- expect TokModule st0
  Tuple name st2 <- pModuleName st1
  -- Skip optional export list `(...)` for Milestone 1
  Tuple _ st3 <- skipOptionalParens startTok.span st2
  Tuple _ st4 <- expect TokWhere st3
  Tuple imports st5 <- pImports st4 []
  Tuple decls st6 <- pDecls st5 []
  Tuple endTok _ <- expect TokEOF st6
  Right (Tuple { span: mergeSpan startTok.span endTok.span, name, imports, decls } st6)

pModuleName :: P ModuleName
pModuleName st0 = do
  Tuple first st1 <- expectUpper st0
  loop [ first.name ] st1
  where
  loop acc st = case peekKind st of
    TokDot ->
      case peekTokenAt st 1 of
        Just nextTok -> case nextTok.kind of
          TokUpper seg -> loop (Array.snoc acc seg) (advance (advance st))
          _ -> Right (Tuple acc st)
        Nothing -> Right (Tuple acc st)
    _ -> Right (Tuple acc st)

pImports :: ParseState -> Array ImportDecl -> Either String (Tuple (Array ImportDecl) ParseState)
pImports st acc = case peekKind st of
  TokImport -> do
    Tuple impTok st1 <- expect TokImport st
    Tuple mn st2 <- pModuleName st1
    Tuple endSpan st3 <- skipOptionalParens impTok.span st2
    -- Also skip optional `as Alias`
    let
      Tuple endSpan2 st4 = case peekKind st3 of
        TokLower "as" ->
          case peekTokenAt st3 1 of
            Just aliasTok -> case aliasTok.kind of
              TokUpper _ -> Tuple aliasTok.span (advance (advance st3))
              _ -> Tuple endSpan st3
            Nothing -> Tuple endSpan st3
        _ -> Tuple endSpan st3
    let decl = { span: mergeSpan impTok.span endSpan2, moduleName: mn }
    pImports st4 (Array.snoc acc decl)
  _ -> Right (Tuple acc st)

skipOptionalParens :: SourceSpan -> ParseState -> Either String (Tuple SourceSpan ParseState)
skipOptionalParens fallback st = case peekKind st of
  TokLParen -> skipParens (advance st) 1
  _ -> Right (Tuple fallback st)
  where
  skipParens s depth = case peekToken s of
    Nothing -> Left "unexpected EOF in parenthesized list"
    Just tok -> case tok.kind of
      TokLParen -> skipParens (advance s) (depth + 1)
      TokRParen ->
        if depth == 1 then Right (Tuple tok.span (advance s))
        else skipParens (advance s) (depth - 1)
      TokEOF -> Left (spanErr tok.span "unterminated parenthesized list")
      _ -> skipParens (advance s) depth

-- | Top-level declarations (all start at column 1; continuations have minCol = 2).
pDecls :: ParseState -> Array Decl -> Either String (Tuple (Array Decl) ParseState)
pDecls st acc = case peekKind st of
  TokEOF -> Right (Tuple acc st)
  TokForeign -> do
    Tuple d st1 <- pForeignImport st
    pDecls st1 (Array.snoc acc d)
  TokData -> do
    Tuple d st1 <- pDataDecl st
    pDecls st1 (Array.snoc acc d)
  TokType -> do
    Tuple d st1 <- pTypeSynonym st
    pDecls st1 (Array.snoc acc d)
  TokLower _ -> do
    Tuple d st1 <- pValueOrSig st
    pDecls st1 (Array.snoc acc d)
  _ -> Left (unexpectedErr st "top-level declaration")

pForeignImport :: P Decl
pForeignImport st0 = do
  Tuple fTok st1 <- expect TokForeign st0
  Tuple _ st2 <- expect TokImport st1
  Tuple nameTok st3 <- expectLower st2
  Tuple _ st4 <- expect TokDoubleColon st3
  Tuple ty st5 <- pType 2 st4
  Right (Tuple (DeclForeignImport (mergeSpan fTok.span (typeSpan ty)) nameTok.name ty) st5)

pDataDecl :: P Decl
pDataDecl st0 = do
  Tuple dataTok st1 <- expect TokData st0
  Tuple nameTok st2 <- expectUpper st1
  Tuple vars st3 <- pLowerNames 2 st2 []
  case peekKind st3 of
    TokEquals -> do
      Tuple _ st4 <- expect TokEquals st3
      Tuple ctors st5 <- pDataCtors 2 st4 []
      let endSp = case Array.last ctors of
            Just lastCtor -> lastCtor.span
            Nothing -> nameTok.span
      Right (Tuple (DeclData (mergeSpan dataTok.span endSp) nameTok.name vars ctors) st5)
    _ ->
      Right (Tuple (DeclData (mergeSpan dataTok.span nameTok.span) nameTok.name vars []) st3)

pDataCtors :: Int -> ParseState -> Array DataCtorDecl -> Either String (Tuple (Array DataCtorDecl) ParseState)
pDataCtors minCol st0 acc = do
  Tuple ctor st1 <- pDataCtor minCol st0
  let acc' = Array.snoc acc ctor
  if peekCol st1 >= minCol && peekKind st1 == TokPipe then
    pDataCtors minCol (advance st1) acc'
  else
    Right (Tuple acc' st1)

pDataCtor :: Int -> P DataCtorDecl
pDataCtor minCol st0 = do
  Tuple nameTok st1 <- expectUpper st0
  Tuple fields st2 <- pCtorFields minCol st1 []
  let endSp = case Array.last fields of
        Just lastTy -> typeSpan lastTy
        Nothing -> nameTok.span
  Right (Tuple { span: mergeSpan nameTok.span endSp, name: nameTok.name, fields } st2)

pCtorFields :: Int -> ParseState -> Array TypeExpr -> Either String (Tuple (Array TypeExpr) ParseState)
pCtorFields minCol st acc =
  if peekCol st >= minCol && isTypeAtomStart (peekKind st) then do
    Tuple fieldTy st1 <- pTypeAtom st
    pCtorFields minCol st1 (Array.snoc acc fieldTy)
  else
    Right (Tuple acc st)

pTypeSynonym :: P Decl
pTypeSynonym st0 = do
  Tuple typeTok st1 <- expect TokType st0
  Tuple nameTok st2 <- expectUpper st1
  Tuple vars st3 <- pLowerNames 2 st2 []
  Tuple _ st4 <- expect TokEquals st3
  Tuple rhs st5 <- pType 2 st4
  Right (Tuple (DeclTypeSynonym (mergeSpan typeTok.span (typeSpan rhs)) nameTok.name vars rhs) st5)

pLowerNames :: Int -> ParseState -> Array String -> Either String (Tuple (Array String) ParseState)
pLowerNames minCol st acc =
  if peekCol st >= minCol then
    case peekKind st of
      TokLower name -> pLowerNames minCol (advance st) (Array.snoc acc name)
      _ -> Right (Tuple acc st)
  else
    Right (Tuple acc st)

pValueOrSig :: P Decl
pValueOrSig st0 = do
  Tuple nameTok st1 <- expectLower st0
  case peekKind st1 of
    TokDoubleColon -> do
      Tuple _ st2 <- expect TokDoubleColon st1
      Tuple ty st3 <- pType 2 st2
      Right (Tuple (DeclTypeSig (mergeSpan nameTok.span (typeSpan ty)) nameTok.name ty) st3)
    _ -> do
      Tuple params st2 <- pBinderAtoms 2 st1 []
      Tuple _ st3 <- expect TokEquals st2
      Tuple body st4 <- pExpr 2 st3
      Tuple whereBinds st5 <- pOptionalWhere 2 st4
      let
        endSp = case Array.last whereBinds of
          Just b -> b.span
          Nothing -> exprSpan body
      Right (Tuple (DeclValue (mergeSpan nameTok.span endSp) nameTok.name params body whereBinds) st5)

pOptionalWhere :: Int -> ParseState -> Either String (Tuple (Array LetBinding) ParseState)
pOptionalWhere minCol st =
  if peekCol st >= minCol && peekKind st == TokWhere then
    let st1 = advance st
    in
      case peekToken st1 of
        Nothing -> Right (Tuple [] st1)
        Just tok ->
          if tok.kind == TokEOF || tok.span.start.column < minCol then
            Right (Tuple [] st1)
          else
            pLayoutBindings tok.span.start.column false st1 []
  else
    Right (Tuple [] st)

-- | Layout-aligned local bindings for `let ... in` and `where`.
pLayoutBindings
  :: Int
  -> Boolean -- stopAtIn
  -> ParseState
  -> Array LetBinding
  -> Either String (Tuple (Array LetBinding) ParseState)
pLayoutBindings bindCol stopAtIn st acc =
  case peekToken st of
    Nothing -> Right (Tuple acc st)
    Just tok ->
      if tok.kind == TokEOF
        || (stopAtIn && tok.kind == TokIn)
        || tok.span.start.column /= bindCol then
        Right (Tuple acc st)
      else do
        Tuple maybeBinding st1 <- pSingleLocalBinding bindCol st Nothing
        case maybeBinding of
          Just b -> pLayoutBindings bindCol stopAtIn st1 (Array.snoc acc b)
          Nothing -> Right (Tuple acc st1)

pSingleLocalBinding
  :: Int
  -> ParseState
  -> Maybe { name :: String, sig :: TypeExpr }
  -> Either String (Tuple (Maybe LetBinding) ParseState)
pSingleLocalBinding bindCol st0 mPendingSig = do
  Tuple nameTok st1 <- expectLower st0
  case peekKind st1 of
    TokDoubleColon -> do
      Tuple _ st2 <- expect TokDoubleColon st1
      Tuple ty st3 <- pType (bindCol + 1) st2
      pSingleLocalBinding bindCol st3 (Just { name: nameTok.name, sig: ty })
    _ -> do
      Tuple params st2 <- pBinderAtoms (bindCol + 1) st1 []
      Tuple _ st3 <- expect TokEquals st2
      Tuple val st4 <- pExpr (bindCol + 1) st3
      let
        sig = case mPendingSig of
          Just ps | ps.name == nameTok.name -> Just ps.sig
          _ -> Nothing
        binding =
          { span: mergeSpan nameTok.span (exprSpan val)
          , name: nameTok.name
          , params
          , sig
          , value: val
          }
      Right (Tuple (Just binding) st4)

-- | Types: `forall a b. Type`, right-associative arrows, applications, records, atoms.
pType :: Int -> P TypeExpr
pType minCol st0 = case peekKind st0 of
  TokForall -> do
    Tuple fTok st1 <- expect TokForall st0
    Tuple vars st2 <- pLowerNames minCol st1 []
    if Array.null vars then
      Left (spanErr fTok.span "forall requires at least one type variable")
    else do
      Tuple _ st3 <- expect TokDot st2
      Tuple body st4 <- pType minCol st3
      Right (Tuple (TyForall (mergeSpan fTok.span (typeSpan body)) vars body) st4)
  _ -> do
    Tuple lhs st1 <- pTypeApp minCol st0
    if peekCol st1 >= minCol && peekKind st1 == TokArrow then do
      Tuple _ st2 <- expect TokArrow st1
      Tuple rhs st3 <- pType minCol st2
      Right (Tuple (TyArrow (mergeSpan (typeSpan lhs) (typeSpan rhs)) lhs rhs) st3)
    else
      Right (Tuple lhs st1)

pTypeApp :: Int -> P TypeExpr
pTypeApp minCol st0 = do
  Tuple headTy st1 <- pTypeAtom st0
  loop headTy st1
  where
  loop acc st =
    if peekCol st >= minCol && isTypeAtomStart (peekKind st) then do
      Tuple arg st1 <- pTypeAtom st
      loop (TyApp (mergeSpan (typeSpan acc) (typeSpan arg)) acc arg) st1
    else
      Right (Tuple acc st)

pTypeAtom :: P TypeExpr
pTypeAtom st = case peekToken st of
  Nothing -> Left "unexpected EOF in type"
  Just tok -> case tok.kind of
    TokUpper _ -> do
      Tuple q st1 <- pQualifiedUpper st
      Right (Tuple (TyCon q.span q.modName q.name) st1)
    TokLower name ->
      Right (Tuple (TyVar tok.span name) (advance st))
    TokLParen -> do
      Tuple inner st1 <- pType 1 (advance st)
      Tuple endTok st2 <- expect TokRParen st1
      Right (Tuple (setTypeSpan (mergeSpan tok.span endTok.span) inner) st2)
    TokLBrace ->
      pRecordType tok.span (advance st)
    _ -> Left (spanErr tok.span "expected type")

pRecordType :: SourceSpan -> P TypeExpr
pRecordType startSpan st0 = case peekKind st0 of
  TokRBrace -> do
    Tuple endTok st1 <- expect TokRBrace st0
    Right (Tuple (TyRecord (mergeSpan startSpan endTok.span) [] Nothing) st1)
  TokPipe -> do
    Tuple tailTy st1 <- pType 1 (advance st0)
    Tuple endTok st2 <- expect TokRBrace st1
    Right (Tuple (TyRecord (mergeSpan startSpan endTok.span) [] (Just tailTy)) st2)
  _ ->
    loop [] st0
  where
  loop acc st = do
    Tuple labelTok st1 <- expectLower st
    Tuple _ st2 <- expect TokDoubleColon st1
    Tuple fieldTy st3 <- pType 1 st2
    let acc' = Array.snoc acc (Tuple labelTok.name fieldTy)
    case peekKind st3 of
      TokComma -> loop acc' (advance st3)
      TokPipe -> do
        Tuple tailTy st4 <- pType 1 (advance st3)
        Tuple endTok st5 <- expect TokRBrace st4
        Right (Tuple (TyRecord (mergeSpan startSpan endTok.span) acc' (Just tailTy)) st5)
      TokRBrace -> do
        Tuple endTok st4 <- expect TokRBrace st3
        Right (Tuple (TyRecord (mergeSpan startSpan endTok.span) acc' Nothing) st4)
      _ -> Left (unexpectedErr st3 "`,`, `|`, or `}` in record type")

isTypeAtomStart :: TokenKind -> Boolean
isTypeAtomStart = case _ of
  TokUpper _ -> true
  TokLower _ -> true
  TokLParen -> true
  TokLBrace -> true
  _ -> false

-- | Binders (patterns) for case alternatives, function parameters, and lambdas.
pBinder :: Int -> P SurfaceBinder
pBinder minCol st0 = case peekToken st0 of
  Nothing -> Left "unexpected EOF in pattern"
  Just tok -> case tok.kind of
    TokUpper _ -> do
      Tuple q st1 <- pQualifiedUpper st0
      Tuple args st2 <- pBinderAtoms minCol st1 []
      let endSp = case Array.last args of
            Just lastB -> binderSpan lastB
            Nothing -> q.span
      Right (Tuple (PatCtor (mergeSpan q.span endSp) q.modName q.name args) st2)
    _ -> pBinderAtom st0

pBinderAtoms :: Int -> ParseState -> Array SurfaceBinder -> Either String (Tuple (Array SurfaceBinder) ParseState)
pBinderAtoms minCol st acc =
  if peekCol st >= minCol && isBinderAtomStart (peekKind st) then do
    Tuple b st1 <- pBinderAtom st
    pBinderAtoms minCol st1 (Array.snoc acc b)
  else
    Right (Tuple acc st)

pBinderAtom :: P SurfaceBinder
pBinderAtom st = case peekToken st of
  Nothing -> Left "unexpected EOF in pattern"
  Just tok -> case tok.kind of
    TokUnderscore -> Right (Tuple (PatWildcard tok.span) (advance st))
    TokInt n -> Right (Tuple (PatInt tok.span n) (advance st))
    TokString s -> Right (Tuple (PatString tok.span s) (advance st))
    TokChar c -> Right (Tuple (PatChar tok.span c) (advance st))
    TokTrue -> Right (Tuple (PatBool tok.span true) (advance st))
    TokFalse -> Right (Tuple (PatBool tok.span false) (advance st))
    TokLower name ->
      let st1 = advance st
      in case peekKind st1 of
        TokAt -> do
          Tuple inner st2 <- pBinderAtom (advance st1)
          Right (Tuple (PatNamed (mergeSpan tok.span (binderSpan inner)) name inner) st2)
        _ -> Right (Tuple (PatVar tok.span name) st1)
    TokUpper _ -> do
      Tuple q st1 <- pQualifiedUpper st
      Right (Tuple (PatCtor q.span q.modName q.name []) st1)
    TokLParen -> do
      Tuple inner st1 <- pBinder 1 (advance st)
      Tuple _ st2 <- expect TokRParen st1
      Right (Tuple inner st2)
    _ -> Left (spanErr tok.span "expected pattern")

isBinderAtomStart :: TokenKind -> Boolean
isBinderAtomStart = case _ of
  TokUnderscore -> true
  TokInt _ -> true
  TokString _ -> true
  TokChar _ -> true
  TokTrue -> true
  TokFalse -> true
  TokLower _ -> true
  TokUpper _ -> true
  TokLParen -> true
  _ -> false

-- | Expressions: lambda, let, if-then-else, case, left-associative application, record access.
pExpr :: Int -> P SurfaceExpr
pExpr minCol st = case peekKind st of
  TokBackslash -> pLam minCol st
  TokLet -> pLet minCol st
  TokIf -> pIf minCol st
  TokCase -> pCase minCol st
  _ -> pApp minCol st

pLam :: Int -> P SurfaceExpr
pLam minCol st0 = do
  Tuple bsTok st1 <- expect TokBackslash st0
  Tuple params st2 <- pBinderAtoms minCol st1 []
  if Array.null params then
    Left (spanErr bsTok.span "lambda requires at least one parameter")
  else do
    Tuple _ st3 <- expect TokArrow st2
    Tuple body st4 <- pExpr minCol st3
    Right (Tuple (ExprLam (mergeSpan bsTok.span (exprSpan body)) params body) st4)

pLet :: Int -> P SurfaceExpr
pLet minCol st0 = do
  Tuple letTok st1 <- expect TokLet st0
  case peekToken st1 of
    Nothing -> Left (spanErr letTok.span "unexpected EOF after `let`")
    Just firstTok -> do
      let bindCol = firstTok.span.start.column
      Tuple bindings st2 <- pLayoutBindings bindCol true st1 []
      if Array.null bindings then
        Left (spanErr letTok.span "`let` block requires at least one binding")
      else do
        Tuple _ st3 <- expect TokIn st2
        Tuple body st4 <- pExpr minCol st3
        Right (Tuple (ExprLet (mergeSpan letTok.span (exprSpan body)) bindings body) st4)

pIf :: Int -> P SurfaceExpr
pIf minCol st0 = do
  Tuple ifTok st1 <- expect TokIf st0
  Tuple cond st2 <- pExpr minCol st1
  Tuple _ st3 <- expect TokThen st2
  Tuple thenE st4 <- pExpr minCol st3
  Tuple _ st5 <- expect TokElse st4
  Tuple elseE st6 <- pExpr minCol st5
  Right (Tuple (ExprIf (mergeSpan ifTok.span (exprSpan elseE)) cond thenE elseE) st6)

pCase :: Int -> P SurfaceExpr
pCase minCol st0 = do
  Tuple caseTok st1 <- expect TokCase st0
  Tuple scrutinees st2 <- pCaseScrutinees minCol st1 []
  Tuple _ st3 <- expect TokOf st2
  case peekToken st3 of
    Nothing -> Left (spanErr caseTok.span "unexpected EOF after `of`")
    Just firstAltTok -> do
      let altCol = firstAltTok.span.start.column
      Tuple branches st4 <- pCaseBranches altCol st3 []
      if Array.null branches then
        Left (spanErr caseTok.span "`case` requires at least one branch")
      else
        let endSp = case Array.last branches of
              Just lastBr -> lastBr.span
              Nothing -> caseTok.span
        in Right (Tuple (ExprCase (mergeSpan caseTok.span endSp) scrutinees branches) st4)

pCaseScrutinees :: Int -> ParseState -> Array SurfaceExpr -> Either String (Tuple (Array SurfaceExpr) ParseState)
pCaseScrutinees minCol st0 acc = do
  Tuple expr st1 <- pExpr minCol st0
  let acc' = Array.snoc acc expr
  case peekKind st1 of
    TokComma -> pCaseScrutinees minCol (advance st1) acc'
    _ -> Right (Tuple acc' st1)

pCaseBranches :: Int -> ParseState -> Array CaseBranch -> Either String (Tuple (Array CaseBranch) ParseState)
pCaseBranches altCol st acc =
  case peekToken st of
    Nothing -> Right (Tuple acc st)
    Just tok ->
      if tok.kind == TokEOF
        || tok.kind == TokRParen
        || tok.kind == TokRBracket
        || tok.kind == TokRBrace
        || tok.kind == TokIn
        || tok.kind == TokThen
        || tok.kind == TokElse
        || tok.kind == TokWhere
        || tok.span.start.column /= altCol then
        Right (Tuple acc st)
      else do
        Tuple binders st1 <- pBranchBinders (altCol + 1) st []
        Tuple _ st2 <- expect TokArrow st1
        Tuple body st3 <- pExpr (altCol + 1) st2
        let br = { span: mergeSpan tok.span (exprSpan body), binders, body }
        pCaseBranches altCol st3 (Array.snoc acc br)

pBranchBinders :: Int -> ParseState -> Array SurfaceBinder -> Either String (Tuple (Array SurfaceBinder) ParseState)
pBranchBinders minCol st0 acc = do
  Tuple b st1 <- pBinder minCol st0
  let acc' = Array.snoc acc b
  case peekKind st1 of
    TokComma -> pBranchBinders minCol (advance st1) acc'
    _ -> Right (Tuple acc' st1)

pApp :: Int -> P SurfaceExpr
pApp minCol st0 = do
  Tuple fn st1 <- pAccess st0
  loop fn st1
  where
  loop acc st =
    if peekCol st >= minCol && isExprAtomStart (peekKind st) then do
      Tuple arg st1 <- pAccess st
      loop (ExprApp (mergeSpan (exprSpan acc) (exprSpan arg)) acc arg) st1
    else
      Right (Tuple acc st)

pAccess :: P SurfaceExpr
pAccess st0 = do
  Tuple base st1 <- pAtom st0
  loop base st1
  where
  loop acc st = case peekKind st of
    TokDot ->
      case peekTokenAt st 1 of
        Just fieldTok -> case fieldTok.kind of
          TokLower field ->
            loop (ExprAccess (mergeSpan (exprSpan acc) fieldTok.span) acc field) (advance (advance st))
          _ -> Right (Tuple acc st)
        Nothing -> Right (Tuple acc st)
    _ -> Right (Tuple acc st)

pAtom :: P SurfaceExpr
pAtom st = case peekToken st of
  Nothing -> Left "unexpected EOF in expression"
  Just tok -> case tok.kind of
    TokInt n -> Right (Tuple (ExprInt tok.span n) (advance st))
    TokString s -> Right (Tuple (ExprString tok.span s) (advance st))
    TokChar c -> Right (Tuple (ExprChar tok.span c) (advance st))
    TokTrue -> Right (Tuple (ExprBool tok.span true) (advance st))
    TokFalse -> Right (Tuple (ExprBool tok.span false) (advance st))
    TokLower name -> Right (Tuple (ExprVar tok.span Nothing name) (advance st))
    TokUpper _ -> pQualifiedUpperOrLowerExpr st
    TokLParen -> do
      Tuple inner st1 <- pExpr 1 (advance st)
      Tuple _ st2 <- expect TokRParen st1
      Right (Tuple inner st2)
    TokLBracket ->
      pArrayLiteral tok.span (advance st)
    TokLBrace ->
      pRecordLiteral tok.span (advance st)
    _ -> Left (spanErr tok.span "expected expression")

pArrayLiteral :: SourceSpan -> P SurfaceExpr
pArrayLiteral startSpan st0 = case peekKind st0 of
  TokRBracket -> do
    Tuple endTok st1 <- expect TokRBracket st0
    Right (Tuple (ExprArray (mergeSpan startSpan endTok.span) []) st1)
  _ -> loop [] st0
  where
  loop acc st = do
    Tuple elem st1 <- pExpr 1 st
    let acc' = Array.snoc acc elem
    case peekKind st1 of
      TokComma -> loop acc' (advance st1)
      TokRBracket -> do
        Tuple endTok st2 <- expect TokRBracket st1
        Right (Tuple (ExprArray (mergeSpan startSpan endTok.span) acc') st2)
      _ -> Left (unexpectedErr st1 "`,` or `]` in array literal")

pRecordLiteral :: SourceSpan -> P SurfaceExpr
pRecordLiteral startSpan st0 = case peekKind st0 of
  TokRBrace -> do
    Tuple endTok st1 <- expect TokRBrace st0
    Right (Tuple (ExprRecord (mergeSpan startSpan endTok.span) []) st1)
  _ -> loop [] st0
  where
  loop acc st = do
    Tuple labelTok st1 <- expectLower st
    Tuple val st2 <- case peekKind st1 of
      TokColon -> pExpr 1 (advance st1)
      _ -> Right (Tuple (ExprVar labelTok.span Nothing labelTok.name) st1)
    let acc' = Array.snoc acc (Tuple labelTok.name val)
    case peekKind st2 of
      TokComma -> loop acc' (advance st2)
      TokRBrace -> do
        Tuple endTok st3 <- expect TokRBrace st2
        Right (Tuple (ExprRecord (mergeSpan startSpan endTok.span) acc') st3)
      _ -> Left (unexpectedErr st2 "`,` or `}` in record literal")

pQualifiedUpper :: P { span :: SourceSpan, modName :: Maybe ModuleName, name :: String }
pQualifiedUpper st0 = do
  Tuple first st1 <- expectUpper st0
  loop first.span [] first.name st1
  where
  loop startSp mods cur st = case peekKind st of
    TokDot ->
      case peekTokenAt st 1 of
        Just nextTok -> case nextTok.kind of
          TokUpper seg ->
            loop (mergeSpan startSp nextTok.span) (Array.snoc mods cur) seg (advance (advance st))
          _ -> done startSp mods cur st
        Nothing -> done startSp mods cur st
    _ -> done startSp mods cur st
  done sp mods name st =
    let mMod = if Array.null mods then Nothing else Just mods
    in Right (Tuple { span: sp, modName: mMod, name } st)

pQualifiedUpperOrLowerExpr :: P SurfaceExpr
pQualifiedUpperOrLowerExpr st0 = do
  Tuple first st1 <- expectUpper st0
  loop first.span [] first.name st1
  where
  loop sp mods cur st = case peekKind st of
    TokDot ->
      case peekTokenAt st 1 of
        Just nextTok -> case nextTok.kind of
          TokUpper seg ->
            loop (mergeSpan sp nextTok.span) (Array.snoc mods cur) seg (advance (advance st))
          TokLower ident ->
            let
              fullMod = Array.snoc mods cur
              fullSp = mergeSpan sp nextTok.span
            in
              Right (Tuple (ExprVar fullSp (Just fullMod) ident) (advance (advance st)))
          _ -> done sp mods cur st
        Nothing -> done sp mods cur st
    _ -> done sp mods cur st
  done sp mods ctor st =
    let mMod = if Array.null mods then Nothing else Just mods
    in Right (Tuple (ExprCtor sp mMod ctor) st)

isExprAtomStart :: TokenKind -> Boolean
isExprAtomStart = case _ of
  TokInt _ -> true
  TokString _ -> true
  TokChar _ -> true
  TokTrue -> true
  TokFalse -> true
  TokLower _ -> true
  TokUpper _ -> true
  TokLParen -> true
  TokLBracket -> true
  TokLBrace -> true
  _ -> false

-- | Token stream utilities.

peekToken :: ParseState -> Maybe Token
peekToken st = Array.index st.tokens st.pos

peekTokenAt :: ParseState -> Int -> Maybe Token
peekTokenAt st offset = Array.index st.tokens (st.pos + offset)

peekKind :: ParseState -> TokenKind
peekKind st = case peekToken st of
  Nothing -> TokEOF
  Just t -> t.kind

peekCol :: ParseState -> Int
peekCol st = case peekToken st of
  Nothing -> 0
  Just t ->
    if t.kind == TokEOF then 0 else t.span.start.column

advance :: ParseState -> ParseState
advance st = st { pos = st.pos + 1 }

expect :: TokenKind -> P Token
expect wanted st = case peekToken st of
  Nothing -> Left "unexpected EOF"
  Just tok ->
    if tok.kind == wanted then Right (Tuple tok (advance st))
    else Left (spanErr tok.span "unexpected token")

expectUpper :: P { name :: String, span :: SourceSpan }
expectUpper st = case peekToken st of
  Just tok -> case tok.kind of
    TokUpper name -> Right (Tuple { name, span: tok.span } (advance st))
    _ -> Left (spanErr tok.span "expected uppercase identifier")
  Nothing -> Left "unexpected EOF, expected uppercase identifier"

expectLower :: P { name :: String, span :: SourceSpan }
expectLower st = case peekToken st of
  Just tok -> case tok.kind of
    TokLower name -> Right (Tuple { name, span: tok.span } (advance st))
    _ -> Left (spanErr tok.span "expected lowercase identifier")
  Nothing -> Left "unexpected EOF, expected lowercase identifier"

unexpectedErr :: ParseState -> String -> String
unexpectedErr st expected = case peekToken st of
  Nothing -> "unexpected EOF, expected " <> expected
  Just tok -> spanErr tok.span ("unexpected token, expected " <> expected)

spanErr :: SourceSpan -> String -> String
spanErr sp msg =
  sp.name <> ":" <> show sp.start.line <> ":" <> show sp.start.column <> ": parse error: " <> msg

mergeSpan :: SourceSpan -> SourceSpan -> SourceSpan
mergeSpan a b =
  { name: if a.name == "" then b.name else a.name
  , start: a.start
  , end: b.end
  }

typeSpan :: TypeExpr -> SourceSpan
typeSpan = case _ of
  TyCon sp _ _ -> sp
  TyVar sp _ -> sp
  TyApp sp _ _ -> sp
  TyArrow sp _ _ -> sp
  TyForall sp _ _ -> sp
  TyRecord sp _ _ -> sp

setTypeSpan :: SourceSpan -> TypeExpr -> TypeExpr
setTypeSpan sp = case _ of
  TyCon _ m n -> TyCon sp m n
  TyVar _ v -> TyVar sp v
  TyApp _ a b -> TyApp sp a b
  TyArrow _ a b -> TyArrow sp a b
  TyForall _ vs b -> TyForall sp vs b
  TyRecord _ fs t -> TyRecord sp fs t

binderSpan :: SurfaceBinder -> SourceSpan
binderSpan = case _ of
  PatWildcard sp -> sp
  PatVar sp _ -> sp
  PatInt sp _ -> sp
  PatString sp _ -> sp
  PatChar sp _ -> sp
  PatBool sp _ -> sp
  PatCtor sp _ _ _ -> sp
  PatNamed sp _ _ -> sp

exprSpan :: SurfaceExpr -> SourceSpan
exprSpan = case _ of
  ExprInt sp _ -> sp
  ExprString sp _ -> sp
  ExprChar sp _ -> sp
  ExprBool sp _ -> sp
  ExprArray sp _ -> sp
  ExprRecord sp _ -> sp
  ExprAccess sp _ _ -> sp
  ExprVar sp _ _ -> sp
  ExprCtor sp _ _ -> sp
  ExprApp sp _ _ -> sp
  ExprLam sp _ _ -> sp
  ExprLet sp _ _ -> sp
  ExprIf sp _ _ _ -> sp
  ExprCase sp _ _ -> sp
