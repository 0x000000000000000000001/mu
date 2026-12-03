module Mu.Syntax.Parser
  ( parseModule
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Mu.CoreFn.Types (ModuleName, SourceSpan)
import Mu.Syntax.Ast (Associativity(..), CaseBranch, ClassMemberDecl, ConstraintExpr, DataCtorDecl, Decl(..), DoStmt(..), ExportItem(..), ImportDecl, ImportItem(..), InstanceMethodDecl, LetBinding(..), SurfaceBinder(..), SurfaceExpr(..), SurfaceModule, TypeExpr(..))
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
  Tuple exports st3 <- pOptionalExportList st2
  Tuple _ st4 <- expect TokWhere st3
  Tuple imports st5 <- pImports st4 []
  Tuple decls st6 <- pDecls st5 []
  Tuple endTok _ <- expect TokEOF st6
  Right (Tuple { span: mergeSpan startTok.span endTok.span, name, exports, imports, decls } st6)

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

-- | Export list: `(foo, Bar(..), Baz(A, B), class Eq, (===))`
pOptionalExportList :: P (Maybe (Array ExportItem))
pOptionalExportList st = case peekKind st of
  TokLParen -> do
    Tuple items st1 <- pParenCommaList pExportItem (advance st)
    Right (Tuple (Just items) st1)
  _ -> Right (Tuple Nothing st)

pExportItem :: P ExportItem
pExportItem st = case peekKind st of
  TokModule -> do
    Tuple mn st1 <- pModuleName (advance st)
    Right (Tuple (ExportModule mn) st1)
  TokClass -> do
    Tuple nameTok st1 <- expectUpper (advance st)
    Right (Tuple (ExportClass nameTok.name) st1)
  TokLParen -> do
    Tuple op st1 <- expectOpName (advance st)
    Tuple _ st2 <- expect TokRParen st1
    Right (Tuple (ExportOp op) st2)
  TokUpper _ -> do
    Tuple nameTok st1 <- expectUpper st
    Tuple ctors st2 <- pOptionalCtorList st1
    Right (Tuple (ExportType nameTok.name ctors) st2)
  TokLower _ -> do
    Tuple nameTok st1 <- expectLower st
    Right (Tuple (ExportValue nameTok.name) st1)
  _ -> Left (unexpectedErr st "export item")

pOptionalCtorList :: P (Maybe (Array String))
pOptionalCtorList st = case peekKind st of
  TokLParen ->
    let st1 = advance st
    in case peekKind st1 of
      TokDotDot -> do
        Tuple _ st2 <- expect TokRParen (advance st1)
        Right (Tuple (Just []) st2) -- Just [] represents `(..)`
      TokRParen ->
        Right (Tuple Nothing (advance st1))
      _ -> do
        Tuple names st2 <- pParenCommaList (\s -> map (\(Tuple t s') -> Tuple t.name s') (expectUpper s)) st1
        Right (Tuple (Just names) st2)
  _ -> Right (Tuple Nothing st)

pImports :: ParseState -> Array ImportDecl -> Either String (Tuple (Array ImportDecl) ParseState)
pImports st acc = case peekKind st of
  TokImport -> do
    Tuple impTok st1 <- expect TokImport st
    Tuple mn st2 <- pModuleName st1
    let
      Tuple isHiding st3 = case peekKind st2 of
        TokLower "hiding" -> Tuple true (advance st2)
        _ -> Tuple false st2
    Tuple items st4 <- case peekKind st3 of
      TokLParen -> do
        Tuple xs st' <- pParenCommaList pImportItem (advance st3)
        Right (Tuple (Just xs) st')
      _ -> Right (Tuple Nothing st3)
    Tuple alias st5 <- case peekKind st4 of
      TokLower "as" -> do
        Tuple al st' <- pModuleName (advance st4)
        Right (Tuple (Just al) st')
      _ -> Right (Tuple Nothing st4)
    let
      decl :: ImportDecl
      decl =
        { span: impTok.span
        , moduleName: mn
        , hiding: isHiding
        , items
        , alias
        }
    pImports st5 (Array.snoc acc decl)
  _ -> Right (Tuple acc st)

pImportItem :: P ImportItem
pImportItem st = case peekKind st of
  TokClass -> do
    Tuple nameTok st1 <- expectUpper (advance st)
    Right (Tuple (ImportClass nameTok.name) st1)
  TokLParen -> do
    Tuple op st1 <- expectOpName (advance st)
    Tuple _ st2 <- expect TokRParen st1
    Right (Tuple (ImportOp op) st2)
  TokUpper _ -> do
    Tuple nameTok st1 <- expectUpper st
    Tuple ctors st2 <- pOptionalCtorList st1
    Right (Tuple (ImportType nameTok.name ctors) st2)
  TokLower _ -> do
    Tuple nameTok st1 <- expectLower st
    Right (Tuple (ImportValue nameTok.name) st1)
  _ -> Left (unexpectedErr st "import item")

pParenCommaList :: forall a. P a -> P (Array a)
pParenCommaList itemP st0 = case peekKind st0 of
  TokRParen -> Right (Tuple [] (advance st0))
  _ -> loop [] st0
  where
  loop acc st = do
    Tuple item st1 <- itemP st
    let acc' = Array.snoc acc item
    case peekKind st1 of
      TokComma -> loop acc' (advance st1)
      TokRParen -> Right (Tuple acc' (advance st1))
      _ -> Left (unexpectedErr st1 "`,` or `)`")

-- | Top-level declarations (start at column 1; continuations have minCol = 2).
pDecls :: ParseState -> Array Decl -> Either String (Tuple (Array Decl) ParseState)
pDecls st acc = case peekKind st of
  TokEOF -> Right (Tuple acc st)
  TokForeign -> do
    Tuple d st1 <- pForeignDecl st
    pDecls st1 (Array.snoc acc d)
  TokData -> do
    Tuple d st1 <- pDataDecl st
    pDecls st1 (Array.snoc acc d)
  TokNewtype -> do
    Tuple d st1 <- pNewtypeDecl st
    pDecls st1 (Array.snoc acc d)
  TokType -> do
    Tuple d st1 <- pTypeSynonym st
    pDecls st1 (Array.snoc acc d)
  TokClass -> do
    Tuple d st1 <- pClassDecl st
    pDecls st1 (Array.snoc acc d)
  TokInstance -> do
    Tuple d st1 <- pInstanceDecl st
    pDecls st1 (Array.snoc acc d)
  TokDerive -> do
    Tuple d st1 <- pDeriveDecl st
    pDecls st1 (Array.snoc acc d)
  TokInfix -> do
    Tuple d st1 <- pFixityDecl InfixNone st
    pDecls st1 (Array.snoc acc d)
  TokInfixl -> do
    Tuple d st1 <- pFixityDecl InfixLeft st
    pDecls st1 (Array.snoc acc d)
  TokInfixr -> do
    Tuple d st1 <- pFixityDecl InfixRight st
    pDecls st1 (Array.snoc acc d)
  TokLower _ -> do
    Tuple d st1 <- pValueOrSig st
    pDecls st1 (Array.snoc acc d)
  _ -> Left (unexpectedErr st "top-level declaration")

pForeignDecl :: P Decl
pForeignDecl st0 = do
  Tuple fTok st1 <- expect TokForeign st0
  Tuple _ st2 <- expect TokImport st1
  case peekKind st2 of
    TokData -> do
      Tuple nameTok st3 <- expectUpper (advance st2)
      Tuple _ st4 <- expect TokDoubleColon st3
      Tuple kindTy st5 <- pType 2 st4
      Right (Tuple (DeclForeignData (mergeSpan fTok.span (typeSpan kindTy)) nameTok.name) st5)
    _ -> do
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

pNewtypeDecl :: P Decl
pNewtypeDecl st0 = do
  Tuple ntTok st1 <- expect TokNewtype st0
  Tuple nameTok st2 <- expectUpper st1
  Tuple vars st3 <- pLowerNames 2 st2 []
  Tuple _ st4 <- expect TokEquals st3
  Tuple ctorTok st5 <- expectUpper st4
  Tuple fieldTy st6 <- pTypeAtom st5
  Right (Tuple (DeclNewtype (mergeSpan ntTok.span (typeSpan fieldTy)) nameTok.name vars ctorTok.name fieldTy) st6)

pTypeSynonym :: P Decl
pTypeSynonym st0 = do
  Tuple typeTok st1 <- expect TokType st0
  Tuple nameTok st2 <- expectUpper st1
  Tuple vars st3 <- pLowerNames 2 st2 []
  Tuple _ st4 <- expect TokEquals st3
  Tuple rhs st5 <- pType 2 st4
  Right (Tuple (DeclTypeSynonym (mergeSpan typeTok.span (typeSpan rhs)) nameTok.name vars rhs) st5)

-- | `class [Super <=] ClassName vars [where members...]`
pClassDecl :: P Decl
pClassDecl st0 = do
  Tuple clsTok st1 <- expect TokClass st0
  -- Speculatively check for superclass constraint(s) followed by `<=`
  Tuple supers st2 <-
    case pSuperConstraints st1 of
      Right (Tuple cs stAfterArrow) -> Right (Tuple cs stAfterArrow)
      Left _ -> Right (Tuple [] st1)
  Tuple nameTok st3 <- expectUpper st2
  Tuple vars st4 <- pLowerNames 2 st3 []
  Tuple members st5 <-
    if peekCol st4 >= 2 && peekKind st4 == TokWhere then
      let stW = advance st4
      in case peekToken stW of
        Just firstM | firstM.kind /= TokEOF && firstM.span.start.column >= 2 ->
          pClassMembers firstM.span.start.column stW []
        _ -> Right (Tuple [] stW)
    else
      Right (Tuple [] st4)
  let
    endSp = case Array.last members of
      Just m -> m.span
      Nothing -> nameTok.span
  Right (Tuple (DeclClass (mergeSpan clsTok.span endSp) supers nameTok.name vars members) st5)

pSuperConstraints :: P (Array ConstraintExpr)
pSuperConstraints st0 = do
  Tuple cs st1 <- pConstraintGroup 2 st0
  Tuple _ st2 <- expect TokLeftFatArrow st1
  Right (Tuple cs st2)

pClassMembers :: Int -> ParseState -> Array ClassMemberDecl -> Either String (Tuple (Array ClassMemberDecl) ParseState)
pClassMembers memCol st acc = case peekToken st of
  Nothing -> Right (Tuple acc st)
  Just tok ->
    if tok.kind == TokEOF || tok.span.start.column /= memCol then
      Right (Tuple acc st)
    else do
      Tuple nameTok st1 <- expectLower st
      Tuple _ st2 <- expect TokDoubleColon st1
      Tuple ty st3 <- pType (memCol + 1) st2
      let m = { span: mergeSpan nameTok.span (typeSpan ty), name: nameTok.name, ty }
      pClassMembers memCol st3 (Array.snoc acc m)

-- | `instance [name ::] [Constraints =>] ClassName args... [where methods...]`
pInstanceDecl :: P Decl
pInstanceDecl st0 = do
  Tuple instTok st1 <- expect TokInstance st0
  -- Optional explicit name `foo ::`
  Tuple instName st2 <- case peekKind st1 of
    TokLower n ->
      case peekTokenAt st1 1 of
        Just nextTok | nextTok.kind == TokDoubleColon ->
          Right (Tuple n (advance (advance st1)))
        _ -> Right (Tuple "" st1)
    _ -> Right (Tuple "" st1)
  -- Optional chain of `Constraint =>` (supports both `(C1 a, C2 b) =>` and `C1 a => C2 b =>`)
  Tuple constraints st3 <- pInstanceConstraints st2 []
  Tuple headC st4 <- pSingleConstraint 2 st3
  let
    finalName =
      if instName /= "" then instName
      else "inst_" <> headC.className <> "_" <> show instTok.span.start.line
  Tuple methods st5 <-
    if peekCol st4 >= 2 && peekKind st4 == TokWhere then
      let stW = advance st4
      in case peekToken stW of
        Just firstM | firstM.kind /= TokEOF && firstM.span.start.column >= 2 ->
          pInstanceMethods firstM.span.start.column stW []
        _ -> Right (Tuple [] stW)
    else
      Right (Tuple [] st4)
  let
    endSp = case Array.last methods of
      Just m -> m.span
      Nothing -> headC.span
  Right (Tuple (DeclInstance (mergeSpan instTok.span endSp) finalName constraints headC.classMod headC.className headC.args methods) st5)

pDeriveDecl :: P Decl
pDeriveDecl st0 = do
  Tuple dTok st1 <- expect TokDerive st0
  Tuple _ st2 <- expect TokInstance st1
  Tuple instName st3 <- case peekKind st2 of
    TokLower n ->
      case peekTokenAt st2 1 of
        Just nextTok | nextTok.kind == TokDoubleColon ->
          Right (Tuple n (advance (advance st2)))
        _ -> Right (Tuple "" st2)
    _ -> Right (Tuple "" st2)
  Tuple constraints st4 <- pInstanceConstraints st3 []
  Tuple headC st5 <- pSingleConstraint 2 st4
  let
    finalName =
      if instName /= "" then instName
      else "derived_" <> headC.className <> "_" <> show dTok.span.start.line
  Right (Tuple (DeclDerive (mergeSpan dTok.span headC.span) finalName constraints headC.classMod headC.className headC.args) st5)

pInstanceConstraints :: ParseState -> Array ConstraintExpr -> Either String (Tuple (Array ConstraintExpr) ParseState)
pInstanceConstraints st acc =
  case pConstraintFatArrow 2 st of
    Right (Tuple cs st1) -> pInstanceConstraints st1 (acc <> cs)
    Left _ -> Right (Tuple acc st)

pConstraintFatArrow :: Int -> P (Array ConstraintExpr)
pConstraintFatArrow minCol st0 = do
  Tuple cs st1 <- pConstraintGroup minCol st0
  Tuple _ st2 <- expect TokFatArrow st1
  Right (Tuple cs st2)

pConstraintGroup :: Int -> P (Array ConstraintExpr)
pConstraintGroup minCol st = case peekKind st of
  TokLParen -> pParenCommaList (pSingleConstraint 1) (advance st)
  _ -> do
    Tuple c st1 <- pSingleConstraint minCol st
    Right (Tuple [ c ] st1)

pSingleConstraint :: Int -> P ConstraintExpr
pSingleConstraint minCol st0 = do
  Tuple q st1 <- pQualifiedUpper st0
  Tuple args st2 <- pCtorFields minCol st1 []
  let
    endSp = case Array.last args of
      Just lastTy -> typeSpan lastTy
      Nothing -> q.span
  Right (Tuple { span: mergeSpan q.span endSp, classMod: q.modName, className: q.name, args } st2)

pInstanceMethods :: Int -> ParseState -> Array InstanceMethodDecl -> Either String (Tuple (Array InstanceMethodDecl) ParseState)
pInstanceMethods memCol st acc = case peekToken st of
  Nothing -> Right (Tuple acc st)
  Just tok ->
    if tok.kind == TokEOF || tok.span.start.column /= memCol then
      Right (Tuple acc st)
    else do
      Tuple nameTok st1 <- expectLower st
      Tuple params st2 <- pBinderAtoms (memCol + 1) st1 []
      Tuple _ st3 <- expect TokEquals st2
      Tuple body st4 <- pExpr (memCol + 1) st3
      Tuple whereBinds st5 <- pOptionalWhere (memCol + 1) st4
      let
        endSp = case Array.last whereBinds of
          Just b -> letBindingSpan b
          Nothing -> exprSpan body
        m = { span: mergeSpan nameTok.span endSp, name: nameTok.name, params, body, whereBinds }
      pInstanceMethods memCol st5 (Array.snoc acc m)

-- | `infix[l|r] <prec> [Mod.]target as <op>`
pFixityDecl :: Associativity -> P Decl
pFixityDecl assoc st0 = do
  let startSpan = case peekToken st0 of
        Just t -> t.span
        Nothing -> { name: "", start: { line: 0, column: 0 }, end: { line: 0, column: 0 } }
  let st1 = advance st0
  Tuple precTok st2 <- expectInt st1
  Tuple target st3 <- pFixityTarget st2
  Tuple _ st4 <- expectLowerExact "as" st3
  Tuple opTok st5 <- expectOpTok st4
  Right (Tuple (DeclFixity (mergeSpan startSpan opTok.span) assoc precTok.val target.modName target.name opTok.op) st5)

pFixityTarget :: P { modName :: Maybe ModuleName, name :: String }
pFixityTarget st = case peekKind st of
  TokLower n -> Right (Tuple { modName: Nothing, name: n } (advance st))
  TokUpper _ -> do
    Tuple expr st1 <- pQualifiedUpperOrLowerExpr st
    case expr of
      ExprVar _ m n -> Right (Tuple { modName: m, name: n } st1)
      ExprCtor _ m n -> Right (Tuple { modName: m, name: n } st1)
      _ -> Left (unexpectedErr st "fixity target")
  _ -> Left (unexpectedErr st "fixity target")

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
          Just b -> letBindingSpan b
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

-- | Layout-aligned local bindings for `let ... in`, `do let`, and `where`.
pLayoutBindings
  :: Int
  -> Boolean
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
pSingleLocalBinding bindCol st0 mPendingSig =
  case peekKind st0 of
    TokLower _ | hasPendingSig mPendingSig || isSimpleValBindAhead st0 -> do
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
            binding = LetVal
              { span: mergeSpan nameTok.span (exprSpan val)
              , name: nameTok.name
              , params
              , sig
              , value: val
              }
          Right (Tuple (Just binding) st4)
    _ -> do
      Tuple pat st1 <- pBinder (bindCol + 1) st0
      Tuple _ st2 <- expect TokEquals st1
      Tuple val st3 <- pExpr (bindCol + 1) st2
      Right (Tuple (Just (LetPat (mergeSpan (binderSpan pat) (exprSpan val)) pat val)) st3)

hasPendingSig :: forall a. Maybe a -> Boolean
hasPendingSig = case _ of
  Just _ -> true
  Nothing -> false

isSimpleValBindAhead :: ParseState -> Boolean
isSimpleValBindAhead st = case peekTokenAt st 1 of
  Just t -> t.kind /= TokAt
  Nothing -> false

-- | Types: `forall a b. Type`, `C a => Type`, arrows, applications, records, atoms.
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
  _ ->
    -- Speculatively check for `Constraint => Type` or `(C1, C2) => Type`
    case pConstraintFatArrow minCol st0 of
      Right (Tuple cs st1) -> do
        Tuple body st2 <- pType minCol st1
        let
          startSp = case Array.head cs of
            Just c -> c.span
            Nothing -> typeSpan body
        Right (Tuple (TyConstrained (mergeSpan startSp (typeSpan body)) cs body) st2)
      Left _ -> do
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
  _ -> loop [] st0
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

-- | Binders (patterns).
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
    TokLBracket ->
      pArrayBinder tok.span (advance st)
    TokLBrace ->
      pRecordBinder tok.span (advance st)
    _ -> Left (spanErr tok.span "expected pattern")

pArrayBinder :: SourceSpan -> P SurfaceBinder
pArrayBinder startSpan st0 = case peekKind st0 of
  TokRBracket -> do
    Tuple endTok st1 <- expect TokRBracket st0
    Right (Tuple (PatArray (mergeSpan startSpan endTok.span) []) st1)
  _ -> loop [] st0
  where
  loop acc st = do
    Tuple elem st1 <- pBinder 1 st
    let acc' = Array.snoc acc elem
    case peekKind st1 of
      TokComma -> loop acc' (advance st1)
      TokRBracket -> do
        Tuple endTok st2 <- expect TokRBracket st1
        Right (Tuple (PatArray (mergeSpan startSpan endTok.span) acc') st2)
      _ -> Left (unexpectedErr st1 "`,` or `]` in array pattern")

pRecordBinder :: SourceSpan -> P SurfaceBinder
pRecordBinder startSpan st0 = case peekKind st0 of
  TokRBrace -> do
    Tuple endTok st1 <- expect TokRBrace st0
    Right (Tuple (PatRecord (mergeSpan startSpan endTok.span) []) st1)
  _ -> loop [] st0
  where
  loop acc st = do
    Tuple labelTok st1 <- expectLower st
    Tuple pat st2 <- case peekKind st1 of
      TokColon -> pBinder 1 (advance st1)
      _ -> Right (Tuple (PatVar labelTok.span labelTok.name) st1)
    let acc' = Array.snoc acc (Tuple labelTok.name pat)
    case peekKind st2 of
      TokComma -> loop acc' (advance st2)
      TokRBrace -> do
        Tuple endTok st3 <- expect TokRBrace st2
        Right (Tuple (PatRecord (mergeSpan startSpan endTok.span) acc') st3)
      _ -> Left (unexpectedErr st2 "`,` or `}` in record pattern")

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
  TokLBracket -> true
  TokLBrace -> true
  _ -> false

-- | Expressions: keywords, operator chains, application, access/record-update, atoms.
pExpr :: Int -> P SurfaceExpr
pExpr minCol st = case peekKind st of
  TokBackslash -> pLam minCol st
  TokLet -> pLet minCol st
  TokDo -> pDo minCol st
  TokIf -> pIf minCol st
  TokCase -> pCase minCol st
  _ -> pOpChain minCol st

pOpChain :: Int -> P SurfaceExpr
pOpChain minCol st0 = do
  Tuple first st1 <- pApp minCol st0
  Tuple segs st2 <- loop [] st1
  if Array.null segs then
    Right (Tuple first st2)
  else
    let
      endSp = case Array.last segs of
        Just lastS -> exprSpan lastS.rhs
        Nothing -> exprSpan first
    in
      Right (Tuple (ExprOpChain (mergeSpan (exprSpan first) endSp) first segs) st2)
  where
  loop acc st =
    if peekCol st >= minCol then
      case peekOpToken st of
        Just { op, span } -> do
          let st1 = advance st
          Tuple rhs st2 <- pOpRhs minCol st1
          loop (Array.snoc acc { span, modName: Nothing, op, rhs }) st2
        Nothing -> Right (Tuple acc st)
    else
      Right (Tuple acc st)

pOpRhs :: Int -> P SurfaceExpr
pOpRhs minCol st = case peekKind st of
  TokBackslash -> pLam minCol st
  TokLet -> pLet minCol st
  TokDo -> pDo minCol st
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

pDo :: Int -> P SurfaceExpr
pDo _ st0 = do
  Tuple doTok st1 <- expect TokDo st0
  case peekToken st1 of
    Nothing -> Left (spanErr doTok.span "unexpected EOF after `do`")
    Just firstTok -> do
      let stmtCol = firstTok.span.start.column
      Tuple stmts st2 <- pDoStmts stmtCol st1 []
      if Array.null stmts then
        Left (spanErr doTok.span "`do` block requires at least one statement")
      else
        let endSp = case Array.last stmts of
              Just s -> doStmtSpan s
              Nothing -> doTok.span
        in Right (Tuple (ExprDo (mergeSpan doTok.span endSp) stmts) st2)

pDoStmts :: Int -> ParseState -> Array DoStmt -> Either String (Tuple (Array DoStmt) ParseState)
pDoStmts stmtCol st acc = case peekToken st of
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
      || tok.span.start.column /= stmtCol then
      Right (Tuple acc st)
    else case tok.kind of
      TokLet -> do
        let st1 = advance st
        case peekToken st1 of
          Nothing -> Left (spanErr tok.span "unexpected EOF after `let` in `do`")
          Just firstB -> do
            Tuple binds st2 <- pLayoutBindings firstB.span.start.column false st1 []
            let endSp = case Array.last binds of
                  Just b -> letBindingSpan b
                  Nothing -> tok.span
            pDoStmts stmtCol st2 (Array.snoc acc (DoLet (mergeSpan tok.span endSp) binds))
      _ ->
        -- Speculatively try `binder <- expr`; fallback to plain `expr`
        case tryDoBind stmtCol st of
          Right (Tuple stmt st1) -> pDoStmts stmtCol st1 (Array.snoc acc stmt)
          Left _ -> do
            Tuple expr st1 <- pExpr (stmtCol + 1) st
            pDoStmts stmtCol st1 (Array.snoc acc (DoExpr (exprSpan expr) expr))

tryDoBind :: Int -> P DoStmt
tryDoBind stmtCol st0 = do
  Tuple pat st1 <- pBinder (stmtCol + 1) st0
  Tuple _ st2 <- expect TokLeftArrow st1
  Tuple rhs st3 <- pExpr (stmtCol + 1) st2
  Right (Tuple (DoBind (mergeSpan (binderSpan pat) (exprSpan rhs)) pat rhs) st3)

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
  -- Support `case _ of ...` lambda-case sugar!
  case peekKind st1 of
    TokUnderscore -> do
      let st2 = advance st1
      Tuple _ st3 <- expect TokOf st2
      Tuple branches st4 <- pCaseBlock caseTok.span st3
      let
        endSp = case Array.last branches of
          Just lastBr -> lastBr.span
          Nothing -> caseTok.span
        sp = mergeSpan caseTok.span endSp
        argVar = "$case_arg"
      Right (Tuple (ExprLam sp [ PatVar sp argVar ] (ExprCase sp [ ExprVar sp Nothing argVar ] branches)) st4)
    _ -> do
      Tuple scrutinees st2 <- pCaseScrutinees minCol st1 []
      Tuple _ st3 <- expect TokOf st2
      Tuple branches st4 <- pCaseBlock caseTok.span st3
      let
        endSp = case Array.last branches of
          Just lastBr -> lastBr.span
          Nothing -> caseTok.span
      Right (Tuple (ExprCase (mergeSpan caseTok.span endSp) scrutinees branches) st4)

pCaseBlock :: SourceSpan -> P (Array CaseBranch)
pCaseBlock caseSpan st = case peekToken st of
  Nothing -> Left (spanErr caseSpan "unexpected EOF after `of`")
  Just firstAltTok -> do
    let altCol = firstAltTok.span.start.column
    Tuple branches st1 <- pCaseBranches altCol st []
    if Array.null branches then
      Left (spanErr caseSpan "`case` requires at least one branch")
    else
      Right (Tuple branches st1)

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
        case peekKind st1 of
          TokPipe -> do
            Tuple guards st2 <- pBranchGuards (altCol + 1) st1 []
            let endSp = case Array.last guards of
                  Just (Tuple _ e) -> exprSpan e
                  Nothing -> tok.span
            let br = { span: mergeSpan tok.span endSp, binders, guards, body: Nothing }
            pCaseBranches altCol st2 (Array.snoc acc br)
          _ -> do
            Tuple _ st2 <- expect TokArrow st1
            Tuple body st3 <- pExpr (altCol + 1) st2
            let br = { span: mergeSpan tok.span (exprSpan body), binders, guards: [], body: Just body }
            pCaseBranches altCol st3 (Array.snoc acc br)

pBranchGuards :: Int -> ParseState -> Array (Tuple SurfaceExpr SurfaceExpr) -> Either String (Tuple (Array (Tuple SurfaceExpr SurfaceExpr)) ParseState)
pBranchGuards minCol st acc =
  if peekCol st >= minCol && peekKind st == TokPipe then do
    Tuple cond st1 <- pExpr minCol (advance st)
    Tuple _ st2 <- expect TokArrow st1
    Tuple body st3 <- pExpr minCol st2
    pBranchGuards minCol st3 (Array.snoc acc (Tuple cond body))
  else
    Right (Tuple acc st)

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
    if peekCol st >= minCol then
      if isExprAtomStart (peekKind st) then do
        Tuple arg st1 <- pAccess st
        loop (ExprApp (mergeSpan (exprSpan acc) (exprSpan arg)) acc arg) st1
      else if isBlockArgStart (peekKind st) then do
        Tuple arg st1 <- pExpr minCol st
        Right (Tuple (ExprApp (mergeSpan (exprSpan acc) (exprSpan arg)) acc arg) st1)
      else
        Right (Tuple acc st)
    else
      Right (Tuple acc st)

isBlockArgStart :: TokenKind -> Boolean
isBlockArgStart = case _ of
  TokBackslash -> true
  TokDo -> true
  TokCase -> true
  TokLet -> true
  TokIf -> true
  _ -> false

-- | Postfix field access `r.x.y` and record update `r { x = 1, y = 2 }`.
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
    TokLBrace | isRecordUpdateAhead st -> do
      Tuple upd st1 <- pRecordUpdate acc (advance st)
      loop upd st1
    _ -> Right (Tuple acc st)

isRecordUpdateAhead :: ParseState -> Boolean
isRecordUpdateAhead st =
  case peekTokenAt st 1 of
    Just t1 -> case t1.kind of
      TokLower _ -> case peekTokenAt st 2 of
        Just t2 -> t2.kind == TokEquals
        Nothing -> false
      _ -> false
    Nothing -> false

pRecordUpdate :: SurfaceExpr -> P SurfaceExpr
pRecordUpdate base st0 = loop [] st0
  where
  loop acc st = do
    Tuple labelTok st1 <- expectLower st
    Tuple _ st2 <- expect TokEquals st1
    Tuple val st3 <- pExpr 1 st2
    let acc' = Array.snoc acc (Tuple labelTok.name val)
    case peekKind st3 of
      TokComma -> loop acc' (advance st3)
      TokRBrace -> do
        Tuple endTok st4 <- expect TokRBrace st3
        Right (Tuple (ExprRecordUpdate (mergeSpan (exprSpan base) endTok.span) base acc') st4)
      _ -> Left (unexpectedErr st3 "`,` or `}` in record update")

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
    TokLParen ->
      -- Parenthesized operator `(+)` vs parenthesized expression `(e)`
      let st1 = advance st
      in case peekOpToken st1 of
        Just { op } ->
          case peekTokenAt st1 1 of
            Just closeTok | closeTok.kind == TokRParen ->
              Right (Tuple (ExprVar (mergeSpan tok.span closeTok.span) Nothing op) (advance (advance st1)))
            _ -> pParenExpr st1
        Nothing -> pParenExpr st1
    TokLBracket ->
      pArrayLiteral tok.span (advance st)
    TokLBrace ->
      pRecordLiteral tok.span (advance st)
    _ -> Left (spanErr tok.span "expected expression")

pParenExpr :: P SurfaceExpr
pParenExpr st = do
  Tuple inner st1 <- pExpr 1 st
  case peekKind st1 of
    TokDoubleColon -> do
      Tuple ty st2 <- pType 1 (advance st1)
      Tuple endTok st3 <- expect TokRParen st2
      Right (Tuple (ExprTyped (mergeSpan (exprSpan inner) endTok.span) inner ty) st3)
    _ -> do
      Tuple _ st2 <- expect TokRParen st1
      Right (Tuple inner st2)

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

peekOpToken :: ParseState -> Maybe { op :: String, span :: SourceSpan }
peekOpToken st = case peekToken st of
  Just tok -> case tok.kind of
    TokOp op -> Just { op, span: tok.span }
    TokLeftFatArrow -> Just { op: "<=", span: tok.span }
    _ -> Nothing
  Nothing -> Nothing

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

expectLowerExact :: String -> P Token
expectLowerExact expected st = case peekToken st of
  Just tok -> case tok.kind of
    TokLower n | n == expected -> Right (Tuple tok (advance st))
    _ -> Left (spanErr tok.span ("expected `" <> expected <> "`"))
  Nothing -> Left ("unexpected EOF, expected `" <> expected <> "`")

expectInt :: P { val :: Int, span :: SourceSpan }
expectInt st = case peekToken st of
  Just tok -> case tok.kind of
    TokInt n -> Right (Tuple { val: n, span: tok.span } (advance st))
    _ -> Left (spanErr tok.span "expected integer")
  Nothing -> Left "unexpected EOF, expected integer"

expectOpName :: P String
expectOpName st = case peekOpToken st of
  Just { op } -> Right (Tuple op (advance st))
  Nothing -> Left (unexpectedErr st "operator")

expectOpTok :: P { op :: String, span :: SourceSpan }
expectOpTok st = case peekOpToken st of
  Just info -> Right (Tuple info (advance st))
  Nothing -> Left (unexpectedErr st "operator")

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
  TyConstrained sp _ _ -> sp
  TyRecord sp _ _ -> sp

setTypeSpan :: SourceSpan -> TypeExpr -> TypeExpr
setTypeSpan sp = case _ of
  TyCon _ m n -> TyCon sp m n
  TyVar _ v -> TyVar sp v
  TyApp _ a b -> TyApp sp a b
  TyArrow _ a b -> TyArrow sp a b
  TyForall _ vs b -> TyForall sp vs b
  TyConstrained _ cs b -> TyConstrained sp cs b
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
  PatArray sp _ -> sp
  PatRecord sp _ -> sp

letBindingSpan :: LetBinding -> SourceSpan
letBindingSpan = case _ of
  LetVal b -> b.span
  LetPat sp _ _ -> sp

doStmtSpan :: DoStmt -> SourceSpan
doStmtSpan = case _ of
  DoBind sp _ _ -> sp
  DoLet sp _ -> sp
  DoExpr sp _ -> sp

exprSpan :: SurfaceExpr -> SourceSpan
exprSpan = case _ of
  ExprInt sp _ -> sp
  ExprString sp _ -> sp
  ExprChar sp _ -> sp
  ExprBool sp _ -> sp
  ExprArray sp _ -> sp
  ExprRecord sp _ -> sp
  ExprRecordUpdate sp _ _ -> sp
  ExprAccess sp _ _ -> sp
  ExprVar sp _ _ -> sp
  ExprCtor sp _ _ -> sp
  ExprApp sp _ _ -> sp
  ExprOpChain sp _ _ -> sp
  ExprLam sp _ _ -> sp
  ExprLet sp _ _ -> sp
  ExprDo sp _ -> sp
  ExprIf sp _ _ _ -> sp
  ExprCase sp _ _ -> sp
  ExprTyped sp _ _ -> sp
