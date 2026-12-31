module Mu.Syntax.Parser
  ( parseModule
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Mu.CoreFn.Types (ModuleName, SourceSpan)
import Mu.Pure (emptyBuf, finishBuf, pushBuf)
import Mu.Syntax.Ast (Associativity(..), ClassMemberDecl, ConstraintExpr, DataCtorDecl, Decl(..), DoStmt(..), ExportItem(..), FunDep, ImportDecl, ImportItem(..), InstanceMethodDecl, LetBinding(..), SurfaceBinder(..), SurfaceExpr(..), SurfaceModule, TypeExpr(..), TypeVarBinder)
import Mu.Syntax.Token (Token, TokenKind(..), tokenKind, tokenSpan)




data ParseState
  = TNil Int
  | TCons Token Int ParseState

type P a = ParseState -> Either String (Tuple a ParseState)

fromTokens :: Array Token -> ParseState
fromTokens tokens =
  Array.foldr step (TNil (Array.length tokens)) tokens
  where
  step tok acc = case acc of
    TNil n -> TCons tok (n - 1) acc
    TCons _ n _ -> TCons tok (n - 1) acc

parseModule :: Array Token -> Either String SurfaceModule
parseModule tokens =
  case pModule (fromTokens tokens) of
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
  Right (Tuple { span: mergeSpan (tokenSpan startTok) (tokenSpan endTok), name, exports, imports, decls, comments: [] } st6)

pModuleName :: P ModuleName
pModuleName st0 = do
  Tuple first st1 <- expectUpper st0
  loop [ first.name ] st1
  where
  loop acc st = case peekKind st of
    TokDot ->
      case peekTokenAt st 1 of
        Just nextTok -> case (tokenKind nextTok) of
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
  TokType -> do
    let st1 = advance st
    case peekKind st1 of
      TokLParen -> do
        Tuple op st2 <- expectOpName (advance st1)
        Tuple _ st3 <- expect TokRParen st2
        Right (Tuple (ExportTypeOp op) st3)
      _ -> do
        Tuple nameTok st2 <- expectUpper st1
        Tuple ctors st3 <- pOptionalCtorList st2
        Right (Tuple (ExportType nameTok.name ctors) st3)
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
        { span: (tokenSpan impTok)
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
  TokType -> do
    let st1 = advance st
    case peekKind st1 of
      TokLParen -> do
        Tuple op st2 <- expectOpName (advance st1)
        Tuple _ st3 <- expect TokRParen st2
        Right (Tuple (ImportTypeOp op) st3)
      _ -> do
        Tuple nameTok st2 <- expectUpper st1
        Tuple ctors st3 <- pOptionalCtorList st2
        Right (Tuple (ImportType nameTok.name ctors) st3)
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
pDecls :: ParseState -> Array RawDecl -> Either String (Tuple (Array Decl) ParseState)
pDecls st acc = case peekKind st of
  TokEOF -> Right (Tuple (mergeValueDecls acc) st)
  TokForeign -> do
    Tuple d st1 <- pForeignDecl st
    pDecls st1 (Array.snoc acc (RawDecl d))
  TokData -> do
    Tuple ds st1 <- pDataDecl st
    pDecls st1 (acc <> map RawDecl ds)
  TokNewtype -> do
    Tuple ds st1 <- pNewtypeDecl st
    pDecls st1 (acc <> map RawDecl ds)
  TokType -> do
    Tuple d st1 <- pTypeSynonym st
    pDecls st1 (Array.snoc acc (RawDecl d))
  TokClass -> do
    Tuple d st1 <- pClassDecl st
    pDecls st1 (Array.snoc acc (RawDecl d))
  TokInstance -> do
    Tuple d st1 <- pInstanceDecl false (peekCol st + 1) st
    pDecls st1 (Array.snoc acc (RawDecl d))
  TokElse -> do
    let contCol = peekCol st + 1
    let stAfterElse = advance st
    case peekKind stAfterElse of
      TokDerive -> do
        Tuple d st1 <- pDeriveDecl true contCol stAfterElse
        pDecls st1 (Array.snoc acc (RawDecl d))
      _ -> do
        Tuple d st1 <- pInstanceDecl true contCol stAfterElse
        pDecls st1 (Array.snoc acc (RawDecl d))
  TokDerive -> do
    Tuple d st1 <- pDeriveDecl false (peekCol st + 1) st
    pDecls st1 (Array.snoc acc (RawDecl d))
  TokInfix -> do
    Tuple d st1 <- pFixityDecl InfixNone st
    pDecls st1 (Array.snoc acc (RawDecl d))
  TokInfixl -> do
    Tuple d st1 <- pFixityDecl InfixLeft st
    pDecls st1 (Array.snoc acc (RawDecl d))
  TokInfixr -> do
    Tuple d st1 <- pFixityDecl InfixRight st
    pDecls st1 (Array.snoc acc (RawDecl d))
  TokLower _ -> do
    Tuple d st1 <- pValueOrSig st
    pDecls st1 (Array.snoc acc d)
  _ -> Left (unexpectedErr st "top-level declaration")

pForeignDecl :: P Decl
pForeignDecl st0 = do
  Tuple fTok st1 <- expect TokForeign st0
  let contCol = (tokenSpan fTok).start.column + 1
  Tuple _ st2 <- expect TokImport st1
  case peekKind st2 of
    TokData -> do
      Tuple nameTok st3 <- expectUpper (advance st2)
      Tuple _ st4 <- expect TokDoubleColon st3
      Tuple kindTy st5 <- pType contCol st4
      Right (Tuple (DeclForeignData (mergeSpan (tokenSpan fTok) (typeSpan kindTy)) nameTok.name kindTy) st5)
    _ -> do
      Tuple nameTok st3 <- expectLower st2
      Tuple _ st4 <- expect TokDoubleColon st3
      Tuple ty st5 <- pType contCol st4
      Right (Tuple (DeclForeignImport (mergeSpan (tokenSpan fTok) (typeSpan ty)) nameTok.name ty) st5)

pDataDecl :: P (Array Decl)
pDataDecl st0 = do
  Tuple dataTok st1 <- expect TokData st0
  let contCol = (tokenSpan dataTok).start.column + 1
  Tuple nameTok st2 <- expectUpper st1
  case peekKind st2 of
    TokDoubleColon -> do
      Tuple kindTy st3 <- pType contCol (advance st2)
      Right (Tuple [ DeclKindSig (mergeSpan (tokenSpan dataTok) (typeSpan kindTy)) nameTok.name kindTy ] st3)
    _ -> do
      Tuple vars st3 <- pTypeVarBinders contCol st2 []
      Tuple decl st5 <- case peekKind st3 of
        TokEquals -> do
          Tuple _ st4 <- expect TokEquals st3
          Tuple ctors st5 <- pDataCtors contCol st4 []
          let endSp = case Array.last ctors of
                Just lastCtor -> lastCtor.span
                Nothing -> nameTok.span
          Right (Tuple (DeclData (mergeSpan (tokenSpan dataTok) endSp) nameTok.name vars ctors) st5)
        _ ->
          Right (Tuple (DeclData (mergeSpan (tokenSpan dataTok) nameTok.span) nameTok.name vars []) st3)
      Tuple derived st6 <- pOptionalDerivingClause contCol false nameTok.name vars st5
      Right (Tuple (Array.cons decl derived) st6)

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

pNewtypeDecl :: P (Array Decl)
pNewtypeDecl st0 = do
  Tuple ntTok st1 <- expect TokNewtype st0
  let contCol = (tokenSpan ntTok).start.column + 1
  Tuple nameTok st2 <- expectUpper st1
  case peekKind st2 of
    TokDoubleColon -> do
      Tuple kindTy st3 <- pType contCol (advance st2)
      Right (Tuple [ DeclKindSig (mergeSpan (tokenSpan ntTok) (typeSpan kindTy)) nameTok.name kindTy ] st3)
    _ -> do
      Tuple vars st3 <- pTypeVarBinders contCol st2 []
      Tuple _ st4 <- expect TokEquals st3
      Tuple ctorTok st5 <- expectUpper st4
      Tuple fieldTy st6 <- pTypeAtom st5
      let decl = DeclNewtype (mergeSpan (tokenSpan ntTok) (typeSpan fieldTy)) nameTok.name vars ctorTok.name fieldTy
      Tuple derived st7 <- pOptionalDerivingClause contCol true nameTok.name vars st6
      Right (Tuple (Array.cons decl derived) st7)

pOptionalDerivingClause :: Int -> Boolean -> String -> Array String -> P (Array Decl)
pOptionalDerivingClause minCol isNewtypeData typeName vars st0 =
  if peekCol st0 >= minCol && peekKind st0 == TokDerive then do
    Tuple dTok st1 <- expect TokDerive st0
    let
      Tuple isExplicitNewtype st1b = case peekKind st1 of
        TokNewtype -> Tuple true (advance st1)
        _ -> Tuple false st1
    Tuple items st2 <- case peekKind st1b of
      TokLParen -> pParenCommaList pDeriveClauseItem (advance st1b)
      _ -> do
        Tuple one st2 <- pDeriveClauseItem st1b
        Right (Tuple [ one ] st2)
    let
      sp = tokenSpan dTok
      mkDecl item =
        let
          isNt = isExplicitNewtype || item.isNewtype
          cn = item.className
          dropCount =
            if cn == "Bifunctor" || cn == "Profunctor" || cn == "Bifoldable" || cn == "Bitraversable" then 2
            else if cn == "Functor" || cn == "Foldable" || cn == "Traversable" || cn == "Contravariant" then 1
            else 0
          keptVars =
            if dropCount > 0 && Array.length vars >= dropCount then
              Array.slice 0 (Array.length vars - dropCount) vars
            else
              vars
          headTy =
            Array.foldl (\acc v -> TyApp item.span acc (TyVar item.span v)) (TyCon item.span Nothing typeName) keptVars
          args =
            if cn == "Generic" || cn == "Newtype" then
              [ headTy, TyWildcard item.span ]
            else
              [ headTy ]
          constraints =
            if cn == "Eq" || cn == "Ord" then
              map (\v -> { span: item.span, classMod: item.classMod, className: cn, args: [ TyVar item.span v ] }) keptVars
            else
              []
          useNewtype = isNt || (isNewtypeData && cn /= "Generic" && cn /= "Newtype" && cn /= "Eq" && cn /= "Ord" && cn /= "Functor" && cn /= "Foldable" && cn /= "Traversable" && cn /= "Bifunctor" && cn /= "Contravariant" && cn /= "Profunctor")
          instName = "derived_" <> cn <> "_" <> typeName <> "_" <> show sp.start.line
        in
          DeclDerive (mergeSpan sp item.span) false useNewtype instName constraints item.classMod cn args
    Tuple more st3 <- pOptionalDerivingClause minCol isNewtypeData typeName vars st2
    Right (Tuple (map mkDecl items <> more) st3)
  else
    Right (Tuple [] st0)
  where
  pDeriveClauseItem st = do
    let
      Tuple isNt st1 = case peekKind st of
        TokNewtype -> Tuple true (advance st)
        _ -> Tuple false st
    Tuple q st2 <- pQualifiedUpper st1
    Right (Tuple { isNewtype: isNt, classMod: q.modName, className: q.name, span: q.span } st2)

pTypeSynonym :: P Decl
pTypeSynonym st0 = do
  Tuple typeTok st1 <- expect TokType st0
  let contCol = (tokenSpan typeTok).start.column + 1
  case peekKind st1 of
    TokLower "role" -> do
      Tuple nameTok st2 <- expectUpper (advance st1)
      Tuple _ st3 <- pLowerNames contCol st2 []
      Right (Tuple (DeclKindSig (mergeSpan (tokenSpan typeTok) nameTok.span) nameTok.name (TyCon nameTok.span Nothing "Type")) st3)
    _ -> do
      Tuple nameTok st2 <- expectUpper st1
      case peekKind st2 of
        TokDoubleColon -> do
          Tuple kindTy st3 <- pType contCol (advance st2)
          Right (Tuple (DeclKindSig (mergeSpan (tokenSpan typeTok) (typeSpan kindTy)) nameTok.name kindTy) st3)
        _ -> do
          Tuple vars st3 <- pTypeVarBinders contCol st2 []
          Tuple _ st4 <- expect TokEquals st3
          Tuple rhs st5 <- pType contCol st4
          Right (Tuple (DeclTypeSynonym (mergeSpan (tokenSpan typeTok) (typeSpan rhs)) nameTok.name vars rhs) st5)

-- | `class Name :: Kind` OR `class [Super <=] ClassName vars [| fundeps] [where members...]`
pClassDecl :: P Decl
pClassDecl st0 = do
  Tuple clsTok st1 <- expect TokClass st0
  let contCol = (tokenSpan clsTok).start.column + 1
  -- Check for standalone kind signature: `class Name :: Kind`
  let isKindSig = case peekKind st1 of
        TokUpper _ -> case peekTokenAt st1 1 of
          Just t -> (tokenKind t) == TokDoubleColon
          Nothing -> false
        _ -> false
  if isKindSig then do
    Tuple nameTok st2 <- expectUpper st1
    Tuple kindTy st3 <- pType contCol (advance st2)
    Right (Tuple (DeclKindSig (mergeSpan (tokenSpan clsTok) (typeSpan kindTy)) nameTok.name kindTy) st3)
  else do
    -- Speculatively check for superclass constraint(s) followed by `<=`
    Tuple supers st2 <-
      case pSuperConstraints contCol st1 of
        Right (Tuple cs stAfterArrow) -> Right (Tuple cs stAfterArrow)
        Left _ -> Right (Tuple [] st1)
    Tuple nameTok st3 <- expectUpper st2
    Tuple vars st4 <- pTypeVarBinders contCol st3 []
    Tuple fundeps st4b <-
      if peekCol st4 >= contCol && peekKind st4 == TokPipe then
        pFunDeps (advance st4) []
      else
        Right (Tuple [] st4)
    Tuple members st5 <-
      if peekCol st4b >= contCol && peekKind st4b == TokWhere then
        let stW = advance st4b
        in case peekToken stW of
          Just firstM | (tokenKind firstM) /= TokEOF && (tokenSpan firstM).start.column >= 2 ->
            pClassMembers (tokenSpan firstM).start.column stW []
          _ -> Right (Tuple [] stW)
      else
        Right (Tuple [] st4b)
    let
      endSp = case Array.last members of
        Just m -> m.span
        Nothing -> nameTok.span
    Right (Tuple (DeclClass (mergeSpan (tokenSpan clsTok) endSp) supers nameTok.name vars fundeps members) st5)

pFunDeps :: ParseState -> Array FunDep -> Either String (Tuple (Array FunDep) ParseState)
pFunDeps st0 acc = do
  Tuple lhs st1 <- pLowerNames 2 st0 []
  Tuple _ st2 <- expect TokArrow st1
  Tuple rhs st3 <- pLowerNames 2 st2 []
  let acc' = Array.snoc acc { lhs, rhs }
  case peekKind st3 of
    TokComma -> pFunDeps (advance st3) acc'
    _ -> Right (Tuple acc' st3)

pSuperConstraints :: Int -> P (Array ConstraintExpr)
pSuperConstraints minCol st0 = do
  Tuple cs st1 <- pConstraintGroup minCol st0
  Tuple _ st2 <- expect TokLeftFatArrow st1
  Right (Tuple cs st2)

pClassMembers :: Int -> ParseState -> Array ClassMemberDecl -> Either String (Tuple (Array ClassMemberDecl) ParseState)
pClassMembers memCol st acc = case peekToken st of
  Nothing -> Right (Tuple acc st)
  Just tok ->
    if (tokenKind tok) == TokEOF || (tokenSpan tok).start.column /= memCol then
      Right (Tuple acc st)
    else do
      Tuple nameTok st1 <- expectLower st
      Tuple _ st2 <- expect TokDoubleColon st1
      Tuple ty st3 <- pType (memCol + 1) st2
      let m = { span: mergeSpan nameTok.span (typeSpan ty), name: nameTok.name, ty }
      pClassMembers memCol st3 (Array.snoc acc m)

-- | `[else] instance [name ::] [Constraints =>] ClassName args... [where methods...]`
pInstanceDecl :: Boolean -> Int -> P Decl
pInstanceDecl isElse contCol st0 = do
  Tuple instTok st1 <- expect TokInstance st0
  -- Optional explicit name `foo ::`
  Tuple instName st2 <- case peekKind st1 of
    TokLower n ->
      case peekTokenAt st1 1 of
        Just nextTok | (tokenKind nextTok) == TokDoubleColon ->
          Right (Tuple n (advance (advance st1)))
        _ -> Right (Tuple "" st1)
    _ -> Right (Tuple "" st1)
  -- Optional chain of `Constraint =>` (supports both `(C1 a, C2 b) =>` and `C1 a => C2 b =>`)
  Tuple constraints st3 <- pInstanceConstraints contCol st2 []
  Tuple headC st4 <- pSingleConstraint contCol st3
  let
    finalName =
      if instName /= "" then instName
      else "inst_" <> headC.className <> "_" <> show (tokenSpan instTok).start.line
  Tuple methods st5 <-
    if peekCol st4 >= contCol && peekKind st4 == TokWhere then
      let stW = advance st4
      in case peekToken stW of
        Just firstM | (tokenKind firstM) /= TokEOF && (tokenSpan firstM).start.column >= contCol ->
          pInstanceMethods (tokenSpan firstM).start.column stW []
        _ -> Right (Tuple [] stW)
    else
      Right (Tuple [] st4)
  let
    endSp = case Array.last methods of
      Just m -> m.span
      Nothing -> headC.span
  Right (Tuple (DeclInstance (mergeSpan (tokenSpan instTok) endSp) isElse finalName constraints headC.classMod headC.className headC.args methods) st5)

pDeriveDecl :: Boolean -> Int -> P Decl
pDeriveDecl isElse contCol st0 = do
  Tuple dTok st1 <- expect TokDerive st0
  let
    Tuple isNewtype st1b = case peekKind st1 of
      TokNewtype -> Tuple true (advance st1)
      _ -> Tuple false st1
  Tuple _ st2 <- expect TokInstance st1b
  Tuple instName st3 <- case peekKind st2 of
    TokLower n ->
      case peekTokenAt st2 1 of
        Just nextTok | (tokenKind nextTok) == TokDoubleColon ->
          Right (Tuple n (advance (advance st2)))
        _ -> Right (Tuple "" st2)
    _ -> Right (Tuple "" st2)
  Tuple constraints st4 <- pInstanceConstraints contCol st3 []
  Tuple headC st5 <- pSingleConstraint contCol st4
  let
    finalName =
      if instName /= "" then instName
      else "derived_" <> headC.className <> "_" <> show (tokenSpan dTok).start.line
  Right (Tuple (DeclDerive (mergeSpan (tokenSpan dTok) headC.span) isElse isNewtype finalName constraints headC.classMod headC.className headC.args) st5)

pInstanceConstraints :: Int -> ParseState -> Array ConstraintExpr -> Either String (Tuple (Array ConstraintExpr) ParseState)
pInstanceConstraints minCol st acc =
  case pConstraintFatArrow minCol st of
    Right (Tuple cs st1) -> pInstanceConstraints minCol st1 (acc <> cs)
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

pInstanceMethods :: Int -> ParseState -> Array RawMethod -> Either String (Tuple (Array InstanceMethodDecl) ParseState)
pInstanceMethods memCol st acc = case peekToken st of
  Nothing -> Right (Tuple (mergeMethodClauses acc) st)
  Just tok ->
    if (tokenKind tok) == TokEOF || (tokenSpan tok).start.column /= memCol then
      Right (Tuple (mergeMethodClauses acc) st)
    else do
      Tuple nameTok st1 <- expectLower st
      case peekKind st1 of
        TokDoubleColon -> do
          Tuple _ st2 <- pType (memCol + 1) (advance st1)
          pInstanceMethods memCol st2 acc
        _ -> do
          Tuple params st2 <- pBinderAtoms (memCol + 1) st1 []
          Tuple rhs st4 <- pEqualsOrGuardedRhs (memCol + 1) st2
          Tuple whereBinds st5 <- pOptionalWhere (memCol + 1) st4
          let
            endSp = case Array.last whereBinds of
              Just b -> letBindingSpan b
              Nothing -> rhsSpan rhs
            m = { span: mergeSpan nameTok.span endSp, name: nameTok.name, params, rhs, whereBinds }
          pInstanceMethods memCol st5 (Array.snoc acc m)

-- | `infix[l|r] <prec> [type] [Mod.]target as <op>`
pFixityDecl :: Associativity -> P Decl
pFixityDecl assoc st0 = do
  let startSpan = case peekToken st0 of
        Just t -> (tokenSpan t)
        Nothing -> { name: "", start: { line: 0, column: 0 }, end: { line: 0, column: 0 } }
  let st1 = advance st0
  Tuple precTok st2 <- expectInt st1
  let
    Tuple isTypeOp st2b = case peekKind st2 of
      TokType -> Tuple true (advance st2)
      _ -> Tuple false st2
  Tuple target st3 <- pFixityTarget st2b
  Tuple _ st4 <- expectLowerExact "as" st3
  Tuple opTok st5 <- expectOpTok st4
  Right (Tuple (DeclFixity (mergeSpan startSpan opTok.span) isTypeOp assoc precTok.val target.modName target.name opTok.op) st5)

pFixityTarget :: P { modName :: Maybe ModuleName, name :: String }
pFixityTarget st = case peekKind st of
  TokLower n -> Right (Tuple { modName: Nothing, name: n } (advance st))
  TokUpper _ -> do
    Tuple expr st1 <- pQualifiedUpperOrLowerExpr 1 st
    case expr of
      ExprVar _ m n -> Right (Tuple { modName: m, name: n } st1)
      ExprCtor _ m n -> Right (Tuple { modName: m, name: n } st1)
      _ -> Left (unexpectedErr st "fixity target")
  _ -> Left (unexpectedErr st "fixity target")

-- | Parse `forall` type variable binders preserving `@` visibility:
-- | `a`, `(a :: Kind)`, `@a`, `(@a :: Kind)`.
pForallBinders :: Int -> ParseState -> Array TypeVarBinder -> Either String (Tuple (Array TypeVarBinder) ParseState)
pForallBinders minCol st acc =
  if peekCol st >= minCol then
    case peekKind st of
      TokLower name ->
        pForallBinders minCol (advance st) (Array.snoc acc { name, visible: false })
      TokAt -> case peekKind (advance st) of
        TokLower name ->
          pForallBinders minCol (advance (advance st)) (Array.snoc acc { name, visible: true })
        _ -> Right (Tuple acc st)
      TokLParen ->
        let
          st1 = advance st
          Tuple isVis st1b = case peekKind st1 of
            TokAt -> Tuple true (advance st1)
            _ -> Tuple false st1
        in
          case peekKind st1b of
            TokLower name ->
              case peekKind (advance st1b) of
                TokDoubleColon -> do
                  Tuple _ st2 <- pType 1 (advance (advance st1b))
                  Tuple _ st3 <- expect TokRParen st2
                  pForallBinders minCol st3 (Array.snoc acc { name, visible: isVis })
                _ -> Right (Tuple acc st)
            _ -> Right (Tuple acc st)
      _ -> Right (Tuple acc st)
  else
    Right (Tuple acc st)

-- | Parse declaration type variable binders (`data`, `newtype`, `type`, `class`).
pTypeVarBinders :: Int -> ParseState -> Array String -> Either String (Tuple (Array String) ParseState)
pTypeVarBinders minCol st acc = do
  Tuple binders st1 <- pForallBinders minCol st []
  Right (Tuple (acc <> map _.name binders) st1)

pLowerNames :: Int -> ParseState -> Array String -> Either String (Tuple (Array String) ParseState)
pLowerNames minCol st acc =
  if peekCol st >= minCol then
    case peekKind st of
      TokLower name -> pLowerNames minCol (advance st) (Array.snoc acc name)
      _ -> Right (Tuple acc st)
  else
    Right (Tuple acc st)

data ParsedRhs
  = RhsExpr SurfaceExpr
  | RhsGuards SourceSpan (Array ParsedGuard)

rhsSpan :: ParsedRhs -> SourceSpan
rhsSpan = case _ of
  RhsExpr e -> exprSpan e
  RhsGuards sp _ -> sp

lowerSingleRhs :: ParsedRhs -> SurfaceExpr
lowerSingleRhs = case _ of
  RhsExpr e -> e
  RhsGuards sp gs ->
    desugarParsedCase sp [ ExprBool sp true ] [ { span: sp, binders: [ PatWildcard sp ], guards: gs, body: Nothing } ]

data RawDecl
  = RawDecl Decl
  | RawValClause
      { span :: SourceSpan
      , name :: String
      , params :: Array SurfaceBinder
      , rhs :: ParsedRhs
      , whereBinds :: Array LetBinding
      }

type RawMethod =
  { span :: SourceSpan
  , name :: String
  , params :: Array SurfaceBinder
  , rhs :: ParsedRhs
  , whereBinds :: Array LetBinding
  }

data RawLocalBind
  = RawLetBind LetBinding
  | RawLetVal
      { span :: SourceSpan
      , name :: String
      , params :: Array SurfaceBinder
      , sig :: Maybe TypeExpr
      , rhs :: ParsedRhs
      , whereBinds :: Array LetBinding
      }

pValueOrSig :: P RawDecl
pValueOrSig st0 = do
  Tuple nameTok st1 <- expectLower st0
  let contCol = nameTok.span.start.column + 1
  case peekKind st1 of
    TokDoubleColon -> do
      Tuple _ st2 <- expect TokDoubleColon st1
      Tuple ty st3 <- pType contCol st2
      Right (Tuple (RawDecl (DeclTypeSig (mergeSpan nameTok.span (typeSpan ty)) nameTok.name ty)) st3)
    _ -> do
      Tuple params st2 <- pBinderAtoms contCol st1 []
      Tuple rhs st4 <- pEqualsOrGuardedRhs contCol st2
      Tuple whereBinds st5 <- pOptionalWhere contCol st4
      let
        endSp = case Array.last whereBinds of
          Just b -> letBindingSpan b
          Nothing -> rhsSpan rhs
      Right (Tuple (RawValClause { span: mergeSpan nameTok.span endSp, name: nameTok.name, params, rhs, whereBinds }) st5)

-- | Parse either `= expr` or `| guard1 = expr1 | guard2 = expr2 ...` (supporting pattern guards).
-- | Keeps guards intact as `ParsedRhs` so multi-clause definitions merge before lowering!
pEqualsOrGuardedRhs :: Int -> P ParsedRhs
pEqualsOrGuardedRhs minCol st0 = case peekKind st0 of
  TokPipe -> do
    Tuple gs st1 <- pEqGuards minCol st0 []
    let
      startSp = case Array.head gs of
        Just g -> exprSpan g.body
        Nothing -> case peekToken st0 of
          Just t -> tokenSpan t
          Nothing -> { name: "", start: { line: 0, column: 0 }, end: { line: 0, column: 0 } }
      endSp = case Array.last gs of
        Just g -> exprSpan g.body
        Nothing -> startSp
      sp = mergeSpan startSp endSp
    Right (Tuple (RhsGuards sp gs) st1)
  _ -> do
    Tuple _ st1 <- expect TokEquals st0
    Tuple e st2 <- pExpr minCol st1
    Right (Tuple (RhsExpr e) st2)

pEqGuards :: Int -> ParseState -> Array ParsedGuard -> Either String (Tuple (Array ParsedGuard) ParseState)
pEqGuards minCol st acc =
  if peekCol st >= minCol && peekKind st == TokPipe then do
    Tuple conds st1 <- pGuardConds minCol (advance st) []
    Tuple _ st2 <- expect TokEquals st1
    Tuple body st3 <- pExpr minCol st2
    pEqGuards minCol st3 (Array.snoc acc { conds, body })
  else
    Right (Tuple acc st)

pOptionalWhere :: Int -> ParseState -> Either String (Tuple (Array LetBinding) ParseState)
pOptionalWhere minCol st =
  if peekCol st >= minCol && peekKind st == TokWhere then
    let st1 = advance st
    in
      case peekToken st1 of
        Nothing -> Right (Tuple [] st1)
        Just tok ->
          if (tokenKind tok) == TokEOF || (tokenSpan tok).start.column < minCol then
            Right (Tuple [] st1)
          else
            pLayoutBindings (tokenSpan tok).start.column false st1 []
  else
    Right (Tuple [] st)

-- | Layout-aligned local bindings for `let ... in`, `do let`, and `where`.
pLayoutBindings
  :: Int
  -> Boolean
  -> ParseState
  -> Array RawLocalBind
  -> Either String (Tuple (Array LetBinding) ParseState)
pLayoutBindings bindCol stopAtIn st acc =
  case peekToken st of
    Nothing -> Right (Tuple (mergeLetBindings acc) st)
    Just tok ->
      if (tokenKind tok) == TokEOF
        || (stopAtIn && (tokenKind tok) == TokIn)
        || (tokenSpan tok).start.column /= bindCol then
        Right (Tuple (mergeLetBindings acc) st)
      else do
        Tuple maybeBinding st1 <- pSingleLocalBinding bindCol st Nothing
        case maybeBinding of
          Just b -> pLayoutBindings bindCol stopAtIn st1 (Array.snoc acc b)
          Nothing -> Right (Tuple (mergeLetBindings acc) st1)

pSingleLocalBinding
  :: Int
  -> ParseState
  -> Maybe { name :: String, sig :: TypeExpr }
  -> Either String (Tuple (Maybe RawLocalBind) ParseState)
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
          Tuple rhs st4 <- pEqualsOrGuardedRhs (bindCol + 1) st2
          Tuple whereBinds st5 <- pOptionalWhere (bindCol + 1) st4
          let
            endSp = case Array.last whereBinds of
              Just b -> letBindingSpan b
              Nothing -> rhsSpan rhs
            sig = case mPendingSig of
              Just ps | ps.name == nameTok.name -> Just ps.sig
              _ -> Nothing
            binding = RawLetVal
              { span: mergeSpan nameTok.span endSp
              , name: nameTok.name
              , params
              , sig
              , rhs
              , whereBinds
              }
          Right (Tuple (Just binding) st5)
    _ -> do
      Tuple pat st1 <- pBinder (bindCol + 1) st0
      Tuple _ st2 <- expect TokEquals st1
      Tuple rawVal st3 <- pExpr (bindCol + 1) st2
      Tuple whereBinds st4 <- pOptionalWhere (bindCol + 1) st3
      let
        val =
          if Array.null whereBinds then rawVal
          else ExprLet (mergeSpan (binderSpan pat) (exprSpan rawVal)) whereBinds rawVal
      Right (Tuple (Just (RawLetBind (LetPat (mergeSpan (binderSpan pat) (exprSpan val)) pat val))) st4)

type ClauseItem =
  { span :: SourceSpan
  , params :: Array SurfaceBinder
  , rhs :: ParsedRhs
  , whereBinds :: Array LetBinding
  }

clausesToMergedBody :: SourceSpan -> Array ClauseItem -> { params :: Array SurfaceBinder, body :: SurfaceExpr }
clausesToMergedBody sp clauses =
  let
    arity = case Array.head clauses of
      Just c -> Array.length c.params
      Nothing -> 0
    argNames = mkClauseArgNames arity
    scrutinees = map (ExprVar sp Nothing) argNames
    branches = map clauseToBranch clauses
  in
    { params: map (PatVar sp) argNames
    , body: desugarParsedCase sp scrutinees branches
    }
  where
  mkClauseArgNames n = go 0 []
    where
    go i acc = if i >= n then acc else go (i + 1) (Array.snoc acc ("$clause" <> show i))

  wrapWhere :: SourceSpan -> Array LetBinding -> SurfaceExpr -> SurfaceExpr
  wrapWhere csp ws e =
    if Array.null ws then e
    else ExprLet csp ws e

  wrapGuardCond :: SourceSpan -> Array LetBinding -> ParsedGuardCond -> ParsedGuardCond
  wrapGuardCond csp ws = case _ of
    PGuardExpr e -> PGuardExpr (wrapWhere csp ws e)
    PGuardPat p e -> PGuardPat p (wrapWhere csp ws e)

  wrapGuard :: SourceSpan -> Array LetBinding -> ParsedGuard -> ParsedGuard
  wrapGuard csp ws g =
    if Array.null ws then g
    else { conds: map (wrapGuardCond csp ws) g.conds, body: wrapWhere csp ws g.body }

  clauseToBranch :: ClauseItem -> ParsedCaseBranch
  clauseToBranch c = case c.rhs of
    RhsExpr e ->
      { span: c.span, binders: c.params, guards: [], body: Just (wrapWhere c.span c.whereBinds e) }
    RhsGuards _ gs ->
      { span: c.span, binders: c.params, guards: map (wrapGuard c.span c.whereBinds) gs, body: Nothing }

mergeValueDecls :: Array RawDecl -> Array Decl
mergeValueDecls decls = go 0 []
  where
  len = Array.length decls
  go i acc =
    if i >= len then acc
    else case Array.index decls i of
      Just (RawValClause c) ->
        let
          Tuple group nextI = collectSame c.name (i + 1) [ { span: c.span, params: c.params, rhs: c.rhs, whereBinds: c.whereBinds } ]
        in
          if Array.length group == 1 then
            go nextI (Array.snoc acc (DeclValue c.span c.name c.params (lowerSingleRhs c.rhs) c.whereBinds))
          else
            let
              endSp = case Array.last group of
                Just lastC -> lastC.span
                Nothing -> c.span
              mergedSp = mergeSpan c.span endSp
              merged = clausesToMergedBody mergedSp group
            in
              go nextI (Array.snoc acc (DeclValue mergedSp c.name merged.params merged.body []))
      Just (RawDecl other) -> go (i + 1) (Array.snoc acc other)
      Nothing -> acc

  collectSame name j acc =
    if j >= len then Tuple acc j
    else case Array.index decls j of
      Just (RawValClause c) | c.name == name ->
        collectSame name (j + 1) (Array.snoc acc { span: c.span, params: c.params, rhs: c.rhs, whereBinds: c.whereBinds })
      _ -> Tuple acc j

mergeMethodClauses :: Array RawMethod -> Array InstanceMethodDecl
mergeMethodClauses methods = go 0 []
  where
  len = Array.length methods
  go i acc =
    if i >= len then acc
    else case Array.index methods i of
      Just m ->
        let
          Tuple group nextI = collectSame m.name (i + 1) [ { span: m.span, params: m.params, rhs: m.rhs, whereBinds: m.whereBinds } ]
        in
          if Array.length group == 1 then
            go nextI (Array.snoc acc { span: m.span, name: m.name, params: m.params, body: lowerSingleRhs m.rhs, whereBinds: m.whereBinds })
          else
            let
              endSp = case Array.last group of
                Just lastC -> lastC.span
                Nothing -> m.span
              mergedSp = mergeSpan m.span endSp
              merged = clausesToMergedBody mergedSp group
            in
              go nextI (Array.snoc acc { span: mergedSp, name: m.name, params: merged.params, body: merged.body, whereBinds: [] })
      Nothing -> acc

  collectSame name j acc =
    if j >= len then Tuple acc j
    else case Array.index methods j of
      Just m | m.name == name ->
        collectSame name (j + 1) (Array.snoc acc { span: m.span, params: m.params, rhs: m.rhs, whereBinds: m.whereBinds })
      _ -> Tuple acc j

mergeLetBindings :: Array RawLocalBind -> Array LetBinding
mergeLetBindings binds = go 0 []
  where
  len = Array.length binds
  go i acc =
    if i >= len then acc
    else case Array.index binds i of
      Just (RawLetVal lv) ->
        let
          Tuple group nextI = collectSame lv.name (i + 1) [ { span: lv.span, params: lv.params, rhs: lv.rhs, whereBinds: lv.whereBinds } ]
        in
          if Array.length group == 1 then
            let
              rawBody = lowerSingleRhs lv.rhs
              val =
                if Array.null lv.whereBinds then rawBody
                else ExprLet lv.span lv.whereBinds rawBody
            in
              go nextI (Array.snoc acc (LetVal { span: lv.span, name: lv.name, params: lv.params, sig: lv.sig, value: val }))
          else
            let
              endSp = case Array.last group of
                Just lastC -> lastC.span
                Nothing -> lv.span
              mergedSp = mergeSpan lv.span endSp
              merged = clausesToMergedBody mergedSp group
            in
              go nextI (Array.snoc acc (LetVal { span: mergedSp, name: lv.name, params: merged.params, sig: lv.sig, value: merged.body }))
      Just (RawLetBind other) -> go (i + 1) (Array.snoc acc other)
      Nothing -> acc

  collectSame name j acc =
    if j >= len then Tuple acc j
    else case Array.index binds j of
      Just (RawLetVal lv) | lv.name == name ->
        collectSame name (j + 1) (Array.snoc acc { span: lv.span, params: lv.params, rhs: lv.rhs, whereBinds: lv.whereBinds })
      _ -> Tuple acc j

hasPendingSig :: forall a. Maybe a -> Boolean
hasPendingSig = case _ of
  Just _ -> true
  Nothing -> false

isSimpleValBindAhead :: ParseState -> Boolean
isSimpleValBindAhead st =
  let st1 = advance st
  in case peekToken st1 of
    Just t ->
      let
        isOp = case peekOpToken st1 of
          Just _ -> true
          Nothing -> case tryQualOp st1 of
            Just _ -> true
            Nothing -> false
      in
        (tokenKind t) /= TokAt && not isOp
    Nothing -> false

-- | Types: `forall a b. Type`, `C a => Type`, arrows, type ops, applications, records, atoms.
pType :: Int -> P TypeExpr
pType minCol st0 = case peekKind st0 of
  TokForall -> do
    Tuple fTok st1 <- expect TokForall st0
    Tuple vars st2 <- pForallBinders minCol st1 []
    if Array.null vars then
      Left (spanErr (tokenSpan fTok) "forall requires at least one type variable")
    else do
      Tuple _ st3 <- expect TokDot st2
      Tuple body st4 <- pType minCol st3
      Right (Tuple (TyForall (mergeSpan (tokenSpan fTok) (typeSpan body)) vars body) st4)
  _ ->
    if hasFatArrowAhead minCol st0 then do
      Tuple cs st1 <- pConstraintFatArrow minCol st0
      Tuple body st2 <- pType minCol st1
      let
        startSp = case Array.head cs of
          Just c -> c.span
          Nothing -> typeSpan body
      Right (Tuple (TyConstrained (mergeSpan startSp (typeSpan body)) cs body) st2)
    else do
      Tuple lhs st1 <- pTypeOp minCol st0
      Tuple ty1 st2 <-
        if peekCol st1 >= minCol && peekKind st1 == TokArrow then do
          Tuple _ stA <- expect TokArrow st1
          Tuple rhs stB <- pType minCol stA
          Right (Tuple (TyArrow (mergeSpan (typeSpan lhs) (typeSpan rhs)) lhs rhs) stB)
        else
          Right (Tuple lhs st1)
      if peekCol st2 >= minCol && peekKind st2 == TokDoubleColon then do
        Tuple kindTy st3 <- pType minCol (advance st2)
        Right (Tuple (TyKinded (mergeSpan (typeSpan ty1) (typeSpan kindTy)) ty1 kindTy) st3)
      else
        Right (Tuple ty1 st2)

-- | Chain of type operators (`f ~> g`, `a + b`, `M.(+)`), later re-associated by fixity in Check.
pTypeOp :: Int -> P TypeExpr
pTypeOp minCol st0 = do
  Tuple lhs st1 <- pTypeApp minCol st0
  if peekCol st1 >= minCol then
    case peekKind st1 of
      TokOp op -> do
        Tuple rhs st2 <- pTypeOp minCol (advance st1)
        Right (Tuple (TyOp (mergeSpan (typeSpan lhs) (typeSpan rhs)) lhs Nothing op rhs) st2)
      _ ->
        case tryQualOp st1 of
          Just (Tuple qop stQ) -> do
            Tuple rhs st2 <- pTypeOp minCol stQ
            Right (Tuple (TyOp (mergeSpan (typeSpan lhs) (typeSpan rhs)) lhs (Just qop.modName) qop.op rhs) st2)
          Nothing -> Right (Tuple lhs st1)
  else
    Right (Tuple lhs st1)

-- | O(k) lookahead: true iff a top-level `=>` appears before `->`, `=`, `)`, `}`, `]`, EOF, or col < minCol.
hasFatArrowAhead :: Int -> ParseState -> Boolean
hasFatArrowAhead minCol st0 = go st0 0
  where
  go st depth = case peekToken st of
    Nothing -> false
    Just tok ->
      if (tokenKind tok) == TokEOF then false
      else if depth == 0 && (tokenSpan tok).start.column < minCol && statePos st > statePos st0 then false
      else case (tokenKind tok) of
        TokFatArrow | depth == 0 -> true
        TokArrow | depth == 0 -> false
        TokEquals | depth == 0 -> false
        TokWhere | depth == 0 -> false
        TokPipe | depth == 0 -> false
        TokLParen -> go (advance st) (depth + 1)
        TokLBrace -> go (advance st) (depth + 1)
        TokLBracket -> go (advance st) (depth + 1)
        TokRParen -> if depth == 0 then false else go (advance st) (depth - 1)
        TokRBrace -> if depth == 0 then false else go (advance st) (depth - 1)
        TokRBracket -> if depth == 0 then false else go (advance st) (depth - 1)
        _ -> go (advance st) depth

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
  Just tok -> case (tokenKind tok) of
    TokUpper _ -> do
      Tuple q st1 <- pQualifiedUpper st
      Right (Tuple (TyCon q.span q.modName q.name) st1)
    TokLower name ->
      Right (Tuple (TyVar (tokenSpan tok) name) (advance st))
    TokString s ->
      Right (Tuple (TyString (tokenSpan tok) s) (advance st))
    TokInt n ->
      Right (Tuple (TyInt (tokenSpan tok) (show n)) (advance st))
    TokBigInt s ->
      Right (Tuple (TyInt (tokenSpan tok) s) (advance st))
    TokOp "-" ->
      let st1 = advance st
      in case peekToken st1 of
        Just nTok -> case tokenKind nTok of
          TokInt n -> Right (Tuple (TyInt (mergeSpan (tokenSpan tok) (tokenSpan nTok)) (if n == 0 then "0" else "-" <> show n)) (advance st1))
          TokBigInt s -> Right (Tuple (TyInt (mergeSpan (tokenSpan tok) (tokenSpan nTok)) ("-" <> s)) (advance st1))
          _ -> Left (spanErr (tokenSpan tok) "expected type")
        Nothing -> Left (spanErr (tokenSpan tok) "expected type")
    TokUnderscore ->
      Right (Tuple (TyWildcard (tokenSpan tok)) (advance st))
    TokLParen ->
      pParenType (tokenSpan tok) (advance st)
    TokLBrace ->
      pRecordType (tokenSpan tok) (advance st)
    _ -> Left (spanErr (tokenSpan tok) "expected type")

pParenType :: SourceSpan -> P TypeExpr
pParenType startSpan st0 = case peekKind st0 of
  TokRParen -> do
    Tuple endTok st1 <- expect TokRParen st0
    Right (Tuple (TyRow (mergeSpan startSpan (tokenSpan endTok)) [] Nothing) st1)
  TokArrow ->
    case peekTokenAt st0 1 of
      Just endTok | (tokenKind endTok) == TokRParen ->
        Right (Tuple (TyCon (mergeSpan startSpan (tokenSpan endTok)) (Just [ "Prim" ]) "Function") (advance (advance st0)))
      _ -> Left (unexpectedErr st0 "`)` after `->`")
  TokPipe -> do
    Tuple tailTy st1 <- pType 1 (advance st0)
    Tuple endTok st2 <- expect TokRParen st1
    Right (Tuple (TyRow (mergeSpan startSpan (tokenSpan endTok)) [] (Just tailTy)) st2)
  TokOp op ->
    case peekTokenAt st0 1 of
      Just endTok | (tokenKind endTok) == TokRParen ->
        Right (Tuple (TyCon (mergeSpan startSpan (tokenSpan endTok)) Nothing op) (advance (advance st0)))
      _ ->
        if op == "-" then do
          Tuple inner st1 <- pType 1 st0
          Tuple endTok st2 <- expect TokRParen st1
          Right (Tuple (setTypeSpan (mergeSpan startSpan (tokenSpan endTok)) inner) st2)
        else
          Left (unexpectedErr st0 "type")
  _ ->
    if isRowFieldAhead st0 then
      pParenRowOrKinded startSpan st0
    else do
      Tuple inner st1 <- pType 1 st0
      Tuple endTok st2 <- expect TokRParen st1
      Right (Tuple (setTypeSpan (mergeSpan startSpan (tokenSpan endTok)) inner) st2)

isRowFieldAhead :: ParseState -> Boolean
isRowFieldAhead st = case peekRecordLabel st of
  Just _ -> case peekTokenAt st 1 of
    Just t -> (tokenKind t) == TokDoubleColon
    Nothing -> false
  Nothing -> false

pParenRowOrKinded :: SourceSpan -> P TypeExpr
pParenRowOrKinded startSpan st0 = do
  Tuple lbl st1 <- expectRecordLabel st0
  Tuple _ st2 <- expect TokDoubleColon st1
  Tuple ty1 st3 <- pType 1 st2
  case peekKind st3 of
    TokComma -> pParenRowRest startSpan [ Tuple lbl.name ty1 ] (advance st3)
    TokPipe -> do
      Tuple tailTy st4 <- pType 1 (advance st3)
      Tuple endTok st5 <- expect TokRParen st4
      Right (Tuple (TyRow (mergeSpan startSpan (tokenSpan endTok)) [ Tuple lbl.name ty1 ] (Just tailTy)) st5)
    TokRParen -> do
      Tuple endTok st4 <- expect TokRParen st3
      let sp = mergeSpan startSpan (tokenSpan endTok)
      if not lbl.isString && looksLikeKind ty1 then
        Right (Tuple (TyKinded sp (TyVar lbl.span lbl.name) ty1) st4)
      else
        Right (Tuple (TyRow sp [ Tuple lbl.name ty1 ] Nothing) st4)
    _ -> Left (unexpectedErr st3 "`,`, `|`, or `)` in row or kind annotation")

pParenRowRest :: SourceSpan -> Array (Tuple String TypeExpr) -> P TypeExpr
pParenRowRest startSpan acc st = do
  Tuple lbl st1 <- expectRecordLabel st
  Tuple _ st2 <- expect TokDoubleColon st1
  Tuple fieldTy st3 <- pType 1 st2
  let acc' = Array.snoc acc (Tuple lbl.name fieldTy)
  case peekKind st3 of
    TokComma -> pParenRowRest startSpan acc' (advance st3)
    TokPipe -> do
      Tuple tailTy st4 <- pType 1 (advance st3)
      Tuple endTok st5 <- expect TokRParen st4
      Right (Tuple (TyRow (mergeSpan startSpan (tokenSpan endTok)) acc' (Just tailTy)) st5)
    TokRParen -> do
      Tuple endTok st4 <- expect TokRParen st3
      Right (Tuple (TyRow (mergeSpan startSpan (tokenSpan endTok)) acc' Nothing) st4)
    _ -> Left (unexpectedErr st3 "`,`, `|`, or `)` in row type")

looksLikeKind :: TypeExpr -> Boolean
looksLikeKind = case _ of
  TyCon _ _ "Type" -> true
  TyCon _ _ "Constraint" -> true
  TyCon _ _ "Symbol" -> true
  TyCon _ _ "Row" -> true
  TyCon _ _ "RowList" -> true
  TyApp _ fn _ -> looksLikeKind fn
  TyArrow _ _ rhs -> looksLikeKind rhs
  TyForall _ _ body -> looksLikeKind body
  _ -> false

pRecordType :: SourceSpan -> P TypeExpr
pRecordType startSpan st0 = case peekKind st0 of
  TokRBrace -> do
    Tuple endTok st1 <- expect TokRBrace st0
    Right (Tuple (TyRecord (mergeSpan startSpan (tokenSpan endTok)) [] Nothing) st1)
  TokPipe -> do
    Tuple tailTy st1 <- pType 1 (advance st0)
    Tuple endTok st2 <- expect TokRBrace st1
    Right (Tuple (TyRecord (mergeSpan startSpan (tokenSpan endTok)) [] (Just tailTy)) st2)
  _ -> loop [] st0
  where
  loop acc st = do
    Tuple labelTok st1 <- expectRecordLabel st
    Tuple _ st2 <- expect TokDoubleColon st1
    Tuple fieldTy st3 <- pType 1 st2
    let acc' = Array.snoc acc (Tuple labelTok.name fieldTy)
    case peekKind st3 of
      TokComma -> loop acc' (advance st3)
      TokPipe -> do
        Tuple tailTy st4 <- pType 1 (advance st3)
        Tuple endTok st5 <- expect TokRBrace st4
        Right (Tuple (TyRecord (mergeSpan startSpan (tokenSpan endTok)) acc' (Just tailTy)) st5)
      TokRBrace -> do
        Tuple endTok st4 <- expect TokRBrace st3
        Right (Tuple (TyRecord (mergeSpan startSpan (tokenSpan endTok)) acc' Nothing) st4)
      _ -> Left (unexpectedErr st3 "`,`, `|`, or `}` in record type")

isTypeAtomStart :: TokenKind -> Boolean
isTypeAtomStart = case _ of
  TokUpper _ -> true
  TokLower _ -> true
  TokString _ -> true
  TokInt _ -> true
  TokBigInt _ -> true
  TokUnderscore -> true
  TokLParen -> true
  TokLBrace -> true
  _ -> false

-- | Binders (patterns), including infix constructor operator chains like `a : xs` or `a /\ b`.
pBinder :: Int -> P SurfaceBinder
pBinder minCol st0 = do
  Tuple first st1 <- pBinderApp minCol st0
  Tuple segs st2 <- loop [] st1
  if Array.null segs then
    Right (Tuple first st2)
  else
    let
      endSp = case Array.last segs of
        Just lastS -> binderSpan lastS.rhs
        Nothing -> binderSpan first
    in
      Right (Tuple (PatOpChain (mergeSpan (binderSpan first) endSp) first segs) st2)
  where
  loop acc st =
    if peekCol st >= minCol then
      case peekOpToken st of
        Just { op, span } -> do
          Tuple rhs st1 <- pBinderApp minCol (advance st)
          loop (Array.snoc acc { span, modName: Nothing, op, rhs }) st1
        Nothing ->
          case tryQualOp st of
            Just (Tuple qop st1) -> do
              Tuple rhs st2 <- pBinderApp minCol st1
              loop (Array.snoc acc { span: qop.span, modName: Just qop.modName, op: qop.op, rhs }) st2
            Nothing -> Right (Tuple acc st)
    else
      Right (Tuple acc st)

pBinderApp :: Int -> P SurfaceBinder
pBinderApp minCol st0 = case peekToken st0 of
  Nothing -> Left "unexpected EOF in pattern"
  Just tok -> case (tokenKind tok) of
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
  if peekCol st >= minCol && isBinderAtomStart (peekKind st) && not (isQualOpAhead st) then do
    Tuple b st1 <- pBinderAtom st
    pBinderAtoms minCol st1 (Array.snoc acc b)
  else
    Right (Tuple acc st)

pBinderAtom :: P SurfaceBinder
pBinderAtom st = case peekToken st of
  Nothing -> Left "unexpected EOF in pattern"
  Just tok -> case (tokenKind tok) of
    TokUnderscore -> Right (Tuple (PatWildcard (tokenSpan tok)) (advance st))
    TokInt n -> Right (Tuple (PatInt (tokenSpan tok) n) (advance st))
    TokNumber n -> Right (Tuple (PatNumber (tokenSpan tok) n) (advance st))
    TokString s -> Right (Tuple (PatString (tokenSpan tok) s) (advance st))
    TokChar c -> Right (Tuple (PatChar (tokenSpan tok) c) (advance st))
    TokTrue -> Right (Tuple (PatBool (tokenSpan tok) true) (advance st))
    TokFalse -> Right (Tuple (PatBool (tokenSpan tok) false) (advance st))
    TokLower name ->
      let st1 = advance st
      in case peekKind st1 of
        TokAt -> do
          Tuple inner st2 <- pBinderAtom (advance st1)
          Right (Tuple (PatNamed (mergeSpan (tokenSpan tok) (binderSpan inner)) name inner) st2)
        _ -> Right (Tuple (PatVar (tokenSpan tok) name) st1)
    TokUpper _ -> do
      Tuple q st1 <- pQualifiedUpper st
      Right (Tuple (PatCtor q.span q.modName q.name []) st1)
    TokLParen -> do
      Tuple inner st1 <- pBinder 1 (advance st)
      case peekKind st1 of
        TokDoubleColon -> do
          Tuple ty st2 <- pType 1 (advance st1)
          Tuple endTok st3 <- expect TokRParen st2
          Right (Tuple (PatTyped (mergeSpan (tokenSpan tok) (tokenSpan endTok)) inner ty) st3)
        _ -> do
          Tuple _ st2 <- expect TokRParen st1
          Right (Tuple inner st2)
    TokLBracket ->
      pArrayBinder (tokenSpan tok) (advance st)
    TokLBrace ->
      pRecordBinder (tokenSpan tok) (advance st)
    _ -> Left (spanErr (tokenSpan tok) "expected pattern")

pArrayBinder :: SourceSpan -> P SurfaceBinder
pArrayBinder startSpan st0 = case peekKind st0 of
  TokRBracket -> do
    Tuple endTok st1 <- expect TokRBracket st0
    Right (Tuple (PatArray (mergeSpan startSpan (tokenSpan endTok)) []) st1)
  _ -> loop [] st0
  where
  loop acc st = do
    Tuple elem st1 <- pBinder 1 st
    let acc' = Array.snoc acc elem
    case peekKind st1 of
      TokComma -> loop acc' (advance st1)
      TokRBracket -> do
        Tuple endTok st2 <- expect TokRBracket st1
        Right (Tuple (PatArray (mergeSpan startSpan (tokenSpan endTok)) acc') st2)
      _ -> Left (unexpectedErr st1 "`,` or `]` in array pattern")

pRecordBinder :: SourceSpan -> P SurfaceBinder
pRecordBinder startSpan st0 = case peekKind st0 of
  TokRBrace -> do
    Tuple endTok st1 <- expect TokRBrace st0
    Right (Tuple (PatRecord (mergeSpan startSpan (tokenSpan endTok)) []) st1)
  _ -> loop [] st0
  where
  loop acc st = do
    Tuple labelTok st1 <- expectRecordLabel st
    Tuple pat st2 <- case peekKind st1 of
      TokColon -> pBinder 1 (advance st1)
      _ -> Right (Tuple (PatVar labelTok.span labelTok.name) st1)
    let acc' = Array.snoc acc (Tuple labelTok.name pat)
    case peekKind st2 of
      TokComma -> loop acc' (advance st2)
      TokRBrace -> do
        Tuple endTok st3 <- expect TokRBrace st2
        Right (Tuple (PatRecord (mergeSpan startSpan (tokenSpan endTok)) acc') st3)
      _ -> Left (unexpectedErr st2 "`,` or `}` in record pattern")

isBinderAtomStart :: TokenKind -> Boolean
isBinderAtomStart = case _ of
  TokUnderscore -> true
  TokInt _ -> true
  TokBigInt _ -> true
  TokNumber _ -> true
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

-- | Expressions: keywords, operator chains, application, access/record-update, atoms, optional `:: Type`.
pExpr :: Int -> P SurfaceExpr
pExpr minCol st = do
  Tuple e st1 <- case peekKind st of
    TokBackslash -> pLam minCol st
    TokLet -> pLet minCol st
    TokDo -> pDo minCol st
    TokAdo -> pAdo minCol st
    TokIf -> pIf minCol st
    TokCase -> pCase minCol st
    _ -> pOpChain minCol st
  if peekCol st1 >= minCol && peekKind st1 == TokDoubleColon then do
    Tuple ty st2 <- pType minCol (advance st1)
    Right (Tuple (ExprTyped (mergeSpan (exprSpan e) (typeSpan ty)) e ty) st2)
  else
    Right (Tuple e st1)

pOpChain :: Int -> P SurfaceExpr
pOpChain minCol st0 = pOpChainWith true minCol st0

pOpChainWith :: Boolean -> Int -> P SurfaceExpr
pOpChainWith allowBacktick minCol st0 = do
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
      case peekKind st of
        TokBacktick ->
          if not allowBacktick then
            Right (Tuple acc st)
          else do
            Tuple btTok st1 <- expect TokBacktick st
            Tuple fnExpr st2 <- pOpChainWith false 1 st1
            Tuple endBt st3 <- expect TokBacktick st2
            Tuple rhs st4 <- pOpRhs minCol st3
            let
              seg = case fnExpr of
                ExprVar _ m n ->
                  { span: mergeSpan (tokenSpan btTok) (tokenSpan endBt), modName: m, op: n, isBacktick: true, backtickExpr: Nothing, rhs }
                ExprCtor _ m n ->
                  { span: mergeSpan (tokenSpan btTok) (tokenSpan endBt), modName: m, op: n, isBacktick: true, backtickExpr: Nothing, rhs }
                _ ->
                  { span: mergeSpan (tokenSpan btTok) (tokenSpan endBt), modName: Nothing, op: "<backtick>", isBacktick: true, backtickExpr: Just fnExpr, rhs }
            loop (Array.snoc acc seg) st4
        _ ->
          case peekOpToken st of
            Just { op, span } -> do
              let st1 = advance st
              Tuple rhs st2 <- pOpRhs minCol st1
              loop (Array.snoc acc { span, modName: Nothing, op, isBacktick: false, backtickExpr: Nothing, rhs }) st2
            Nothing ->
              case tryQualOp st of
                Just (Tuple qop st1) -> do
                  Tuple rhs st2 <- pOpRhs minCol st1
                  loop (Array.snoc acc { span: qop.span, modName: Just qop.modName, op: qop.op, isBacktick: false, backtickExpr: Nothing, rhs }) st2
                Nothing -> Right (Tuple acc st)
    else
      Right (Tuple acc st)

isQualOpAhead :: ParseState -> Boolean
isQualOpAhead st = case tryQualOp st of
  Just _ -> true
  Nothing -> false

isDoTerminatorOp :: ParseState -> Boolean
isDoTerminatorOp st =
  case peekKind st of
    TokBacktick -> true
    _ -> case peekOpToken st of
      Just _ -> true
      Nothing -> isQualOpAhead st

tryQualOp :: ParseState -> Maybe (Tuple { span :: SourceSpan, modName :: ModuleName, op :: String } ParseState)
tryQualOp st0 = case peekKind st0 of
  TokUpper _ ->
    case pModuleName st0 of
      Right (Tuple mn st1) ->
        if peekKind st1 == TokDot then
          case peekOpToken (advance st1) of
            Just { op, span } -> Just (Tuple { span, modName: mn, op } (advance (advance st1)))
            Nothing -> Nothing
        else Nothing
      Left _ -> Nothing
  _ -> Nothing

pOpRhs :: Int -> P SurfaceExpr
pOpRhs minCol st = case peekKind st of
  TokBackslash -> pLam minCol st
  TokLet -> pLet minCol st
  TokDo -> pDo minCol st
  TokAdo -> pAdo minCol st
  TokIf -> pIf minCol st
  TokCase -> pCase minCol st
  _ -> pApp minCol st

pLam :: Int -> P SurfaceExpr
pLam minCol st0 = do
  Tuple bsTok st1 <- expect TokBackslash st0
  Tuple params st2 <- pBinderAtoms minCol st1 []
  if Array.null params then
    Left (spanErr (tokenSpan bsTok) "lambda requires at least one parameter")
  else do
    Tuple _ st3 <- expect TokArrow st2
    Tuple body st4 <- pExpr minCol st3
    Right (Tuple (ExprLam (mergeSpan (tokenSpan bsTok) (exprSpan body)) params body) st4)

pLet :: Int -> P SurfaceExpr
pLet minCol st0 = do
  Tuple letTok st1 <- expect TokLet st0
  case peekToken st1 of
    Nothing -> Left (spanErr (tokenSpan letTok) "unexpected EOF after `let`")
    Just firstTok -> do
      let bindCol = (tokenSpan firstTok).start.column
      Tuple bindings st2 <- pLayoutBindings bindCol true st1 []
      if Array.null bindings then
        Left (spanErr (tokenSpan letTok) "`let` block requires at least one binding")
      else do
        Tuple _ st3 <- expect TokIn st2
        Tuple body st4 <- pExpr minCol st3
        Right (Tuple (ExprLet (mergeSpan (tokenSpan letTok) (exprSpan body)) bindings body) st4)

pDo :: Int -> P SurfaceExpr
pDo minCol st0 = pDoQual Nothing minCol st0

pDoQual :: Maybe ModuleName -> Int -> P SurfaceExpr
pDoQual mQual _ st0 = do
  Tuple doTok st1 <- expect TokDo st0
  case peekToken st1 of
    Nothing -> Left (spanErr (tokenSpan doTok) "unexpected EOF after `do`")
    Just firstTok -> do
      let stmtCol = (tokenSpan firstTok).start.column
      Tuple stmts st2 <- pDoStmts stmtCol st1 []
      if Array.null stmts then
        Left (spanErr (tokenSpan doTok) "`do` block requires at least one statement")
      else
        let endSp = case Array.last stmts of
              Just s -> doStmtSpan s
              Nothing -> (tokenSpan doTok)
        in Right (Tuple (ExprDo (mergeSpan (tokenSpan doTok) endSp) mQual stmts) st2)

pAdo :: Int -> P SurfaceExpr
pAdo minCol st0 = pAdoQual Nothing minCol st0

pAdoQual :: Maybe ModuleName -> Int -> P SurfaceExpr
pAdoQual mQual minCol st0 = do
  Tuple adoTok st1 <- expect TokAdo st0
  case peekKind st1 of
    TokIn -> do
      Tuple body st2 <- pExpr minCol (advance st1)
      Right (Tuple (ExprAdo (mergeSpan (tokenSpan adoTok) (exprSpan body)) mQual [] body) st2)
    _ -> case peekToken st1 of
      Nothing -> Left (spanErr (tokenSpan adoTok) "unexpected EOF after `ado`")
      Just firstTok -> do
        let stmtCol = (tokenSpan firstTok).start.column
        Tuple stmts st2 <- pDoStmts stmtCol st1 []
        Tuple _ st3 <- expect TokIn st2
        Tuple body st4 <- pExpr minCol st3
        Right (Tuple (ExprAdo (mergeSpan (tokenSpan adoTok) (exprSpan body)) mQual stmts body) st4)

pDoStmts :: Int -> ParseState -> Array DoStmt -> Either String (Tuple (Array DoStmt) ParseState)
pDoStmts stmtCol st acc = case peekToken st of
  Nothing -> Right (Tuple acc st)
  Just tok ->
    if (tokenKind tok) == TokEOF
      || (tokenKind tok) == TokRParen
      || (tokenKind tok) == TokRBracket
      || (tokenKind tok) == TokRBrace
      || (tokenKind tok) == TokIn
      || (tokenKind tok) == TokThen
      || (tokenKind tok) == TokElse
      || (tokenKind tok) == TokWhere
      || isDoTerminatorOp st
      || (tokenSpan tok).start.column /= stmtCol then
      Right (Tuple acc st)
    else case (tokenKind tok) of
      TokLet -> do
        let st1 = advance st
        case peekToken st1 of
          Nothing -> Left (spanErr (tokenSpan tok) "unexpected EOF after `let` in `do`")
          Just firstB -> do
            Tuple binds st2 <- pLayoutBindings (tokenSpan firstB).start.column false st1 []
            let endSp = case Array.last binds of
                  Just b -> letBindingSpan b
                  Nothing -> (tokenSpan tok)
            pDoStmts stmtCol st2 (Array.snoc acc (DoLet (mergeSpan (tokenSpan tok) endSp) binds))
      _ ->
        -- Speculatively try `binder <- expr`; fallback to plain `expr`
        case tryDoBind stmtCol st of
          Right (Tuple stmt st1) -> pDoStmts stmtCol st1 (Array.snoc acc stmt)
          Left _ -> do
            Tuple expr st1 <- pExpr (stmtCol + 1) st
            pDoStmts stmtCol st1 (Array.snoc acc (DoExpr (exprSpan expr) expr))

tryDoBind :: Int -> P DoStmt
tryDoBind stmtCol st0 = do
  Tuple pat0 st1 <- pBinder (stmtCol + 1) st0
  Tuple pat st1b <- case peekKind st1 of
    TokDoubleColon -> do
      Tuple ty stT <- pType (stmtCol + 1) (advance st1)
      Right (Tuple (PatTyped (mergeSpan (binderSpan pat0) (typeSpan ty)) pat0 ty) stT)
    _ -> Right (Tuple pat0 st1)
  Tuple _ st2 <- expect TokLeftArrow st1b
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
  Right (Tuple (ExprIf (mergeSpan (tokenSpan ifTok) (exprSpan elseE)) cond thenE elseE) st6)

pCase :: Int -> P SurfaceExpr
pCase minCol st0 = do
  Tuple caseTok st1 <- expect TokCase st0
  Tuple scrutinees st2 <- pCaseScrutinees minCol st1 []
  Tuple ofTok st3 <- expect TokOf st2
  Tuple branches st4 <- pCaseBlock minCol (tokenSpan caseTok) (tokenSpan ofTok) st3
  let
    endSp = case Array.last branches of
      Just lastBr -> lastBr.span
      Nothing -> (tokenSpan caseTok)
    sp = mergeSpan (tokenSpan caseTok) endSp
    -- Desugar `case _ of ...` and `case _, _ of ...` into lambda-case
    desug =
      Array.foldl
        (\acc sc -> case sc of
          ExprWildcard wsp ->
            let nm = "$case_arg_" <> show acc.idx
            in { idx: acc.idx + 1, params: Array.snoc acc.params (PatVar wsp nm), scs: Array.snoc acc.scs (ExprVar wsp Nothing nm) }
          other ->
            acc { scs = Array.snoc acc.scs other }
        )
        { idx: 0, params: [], scs: [] }
        scrutinees
    caseExpr = desugarParsedCase sp desug.scs branches
  if Array.null desug.params then
    Right (Tuple caseExpr st4)
  else
    Right (Tuple (ExprLam sp desug.params caseExpr) st4)

data ParsedGuardCond
  = PGuardExpr SurfaceExpr
  | PGuardPat SurfaceBinder SurfaceExpr

type ParsedGuard =
  { conds :: Array ParsedGuardCond
  , body :: SurfaceExpr
  }

type ParsedCaseBranch =
  { span :: SourceSpan
  , binders :: Array SurfaceBinder
  , guards :: Array ParsedGuard
  , body :: Maybe SurfaceExpr
  }

pCaseBlock :: Int -> SourceSpan -> SourceSpan -> P (Array ParsedCaseBranch)
pCaseBlock minCol caseSpan ofSpan st = case peekToken st of
  Nothing -> Left (spanErr caseSpan "unexpected EOF after `of`")
  Just firstAltTok -> do
    let
      altCol = (tokenSpan firstAltTok).start.column
      inlineAlt = (tokenSpan firstAltTok).start.line == ofSpan.start.line
    Tuple branches st1 <- pCaseBranches minCol inlineAlt altCol st []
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

pCaseBranches :: Int -> Boolean -> Int -> ParseState -> Array ParsedCaseBranch -> Either String (Tuple (Array ParsedCaseBranch) ParseState)
pCaseBranches outerMinCol inlineAlt altCol st acc =
  case peekToken st of
    Nothing -> Right (Tuple acc st)
    Just tok ->
      if (tokenKind tok) == TokEOF
        || (tokenKind tok) == TokRParen
        || (tokenKind tok) == TokRBracket
        || (tokenKind tok) == TokRBrace
        || (tokenKind tok) == TokIn
        || (tokenKind tok) == TokThen
        || (tokenKind tok) == TokElse
        || (tokenKind tok) == TokWhere
        || (tokenSpan tok).start.column /= altCol then
        Right (Tuple acc st)
      else do
        Tuple binders st1 <- pBranchBinders (altCol + 1) st []
        case peekKind st1 of
          TokPipe -> do
            Tuple guards st2 <- pBranchGuards (altCol + 1) st1 []
            Tuple whereBinds st3 <- pOptionalWhere (altCol + 1) st2
            let
              wrapG g =
                if Array.null whereBinds then g
                else g { body = ExprLet (exprSpan g.body) whereBinds g.body }
              guards' = map wrapG guards
              endSp = case Array.last whereBinds of
                Just b -> letBindingSpan b
                Nothing -> case Array.last guards of
                  Just g -> exprSpan g.body
                  Nothing -> (tokenSpan tok)
            let br = { span: mergeSpan (tokenSpan tok) endSp, binders, guards: guards', body: Nothing }
            pCaseBranches outerMinCol false altCol st3 (Array.snoc acc br)
          _ -> do
            Tuple arrowTok st2 <- expect TokArrow st1
            let
              bodyCol =
                if inlineAlt then
                  case peekToken st2 of
                    Just nextTok | (tokenSpan nextTok).start.line > (tokenSpan arrowTok).start.line ->
                      min (altCol + 1) (max outerMinCol (tokenSpan nextTok).start.column)
                    _ -> altCol + 1
                else
                  altCol + 1
            Tuple rawBody st3 <- pExpr bodyCol st2
            Tuple whereBinds st4 <- pOptionalWhere bodyCol st3
            let
              body =
                if Array.null whereBinds then rawBody
                else ExprLet (exprSpan rawBody) whereBinds rawBody
              endSp = case Array.last whereBinds of
                Just b -> letBindingSpan b
                Nothing -> exprSpan rawBody
            let br = { span: mergeSpan (tokenSpan tok) endSp, binders, guards: [], body: Just body }
            pCaseBranches outerMinCol false altCol st4 (Array.snoc acc br)

pBranchGuards :: Int -> ParseState -> Array ParsedGuard -> Either String (Tuple (Array ParsedGuard) ParseState)
pBranchGuards minCol st acc =
  if peekCol st >= minCol && peekKind st == TokPipe then do
    Tuple conds st1 <- pGuardConds minCol (advance st) []
    Tuple _ st2 <- expect TokArrow st1
    Tuple body st3 <- pExpr minCol st2
    pBranchGuards minCol st3 (Array.snoc acc { conds, body })
  else
    Right (Tuple acc st)

pGuardConds :: Int -> ParseState -> Array ParsedGuardCond -> Either String (Tuple (Array ParsedGuardCond) ParseState)
pGuardConds minCol st0 acc = do
  Tuple cond st1 <-
    case tryGuardPat minCol st0 of
      Right res -> Right res
      Left _ -> do
        Tuple e stE <- pExpr minCol st0
        Right (Tuple (PGuardExpr e) stE)
  let acc' = Array.snoc acc cond
  if peekCol st1 >= minCol && peekKind st1 == TokComma then
    pGuardConds minCol (advance st1) acc'
  else
    Right (Tuple acc' st1)

tryGuardPat :: Int -> P ParsedGuardCond
tryGuardPat minCol st0 = do
  Tuple pat st1 <- pBinder minCol st0
  Tuple _ st2 <- expect TokLeftArrow st1
  Tuple rhs st3 <- pExpr minCol st2
  Right (Tuple (PGuardPat pat rhs) st3)

-- | Lower parsed case branches into `SurfaceExpr`:
-- | - Simple boolean guards stay as `CaseBranch` (fast path).
-- | - Pattern guards / comma-separated guards that end with an always-true guard (`otherwise`/`true`)
-- |   lower in place without introducing a fallback thunk.
-- | - Fallible pattern guards desugar into nested `case` with a shared fallback thunk into tail branches.
desugarParsedCase :: SourceSpan -> Array SurfaceExpr -> Array ParsedCaseBranch -> SurfaceExpr
desugarParsedCase sp scs branches =
  if not (Array.any branchNeedsSplit branches) then
    ExprCase sp scs (map toSimpleBranch branches)
  else
    let
      bindSc =
        Array.foldl
          (\acc sc -> case sc of
            ExprVar _ Nothing _ -> acc { vars = Array.snoc acc.vars sc }
            _ ->
              let
                nm = "$pgsc_" <> show acc.idx
                lb = LetVal { span: exprSpan sc, name: nm, params: [], sig: Nothing, value: sc }
              in
                { idx: acc.idx + 1, binds: Array.snoc acc.binds lb, vars: Array.snoc acc.vars (ExprVar (exprSpan sc) Nothing nm) }
          )
          { idx: 0, binds: [], vars: [] }
          scs
      lowered = lowerBranches 0 bindSc.vars branches
    in
      if Array.null bindSc.binds then lowered
      else ExprLet sp bindSc.binds lowered
  where
  isAlwaysTrueSurfaceExpr :: SurfaceExpr -> Boolean
  isAlwaysTrueSurfaceExpr = case _ of
    ExprBool _ true -> true
    ExprVar _ Nothing "otherwise" -> true
    ExprVar _ (Just [ "Data", "Boolean" ]) "otherwise" -> true
    ExprVar _ (Just [ "Prelude" ]) "otherwise" -> true
    _ -> false

  guardsAlwaysSucceed :: Array ParsedGuard -> Boolean
  guardsAlwaysSucceed = Array.any (\g -> case g.conds of
    [ PGuardExpr e ] -> isAlwaysTrueSurfaceExpr e
    _ -> false
  )

  branchHasPatternGuard :: ParsedCaseBranch -> Boolean
  branchHasPatternGuard br =
    Array.any (\g -> case g.conds of
      [ PGuardExpr _ ] -> false
      _ -> true
    ) br.guards

  branchNeedsSplit :: ParsedCaseBranch -> Boolean
  branchNeedsSplit br =
    branchHasPatternGuard br && not (guardsAlwaysSucceed br.guards)

  toSimpleBranch br =
    if branchHasPatternGuard br then
      { span: br.span
      , binders: br.binders
      , guards: []
      , body: Just (lowerGuards 0 br.span br.guards Nothing)
      }
    else
      { span: br.span
      , binders: br.binders
      , guards:
          map
            (\g -> case g.conds of
              [ PGuardExpr c ] -> Tuple c g.body
              _ -> Tuple (ExprBool br.span true) g.body
            )
            br.guards
      , body: br.body
      }

  lowerBranches :: Int -> Array SurfaceExpr -> Array ParsedCaseBranch -> SurfaceExpr
  lowerBranches failIdx scVars rem =
    case splitAtComplex rem [] of
      Tuple simpleOnly [] ->
        ExprCase sp scVars (map toSimpleBranch simpleOnly)
      Tuple prefix rest -> case Array.uncons rest of
        Nothing -> ExprCase sp scVars (map toSimpleBranch prefix)
        Just { head: complexBr, tail: tailBrs } ->
          let
            prefixSimple = map toSimpleBranch prefix
          in
            if Array.null tailBrs then
              let
                brBody = lowerGuards 0 complexBr.span complexBr.guards Nothing
                brSimple = { span: complexBr.span, binders: complexBr.binders, guards: [], body: Just brBody }
              in
                ExprCase sp scVars (Array.snoc prefixSimple brSimple)
            else
              let
                failName = "$pgfail_" <> show failIdx
                failBody = lowerBranches (failIdx + 1) scVars tailBrs
                failBind = LetVal { span: sp, name: failName, params: [ PatWildcard sp ], sig: Nothing, value: failBody }
                failCall = ExprApp sp (ExprVar sp Nothing failName) (ExprInt sp 0)
                brBody = lowerGuards 0 complexBr.span complexBr.guards (Just failCall)
                brSimple = { span: complexBr.span, binders: complexBr.binders, guards: [], body: Just brBody }
                fallthroughBr =
                  { span: sp
                  , binders: map (\_ -> PatWildcard sp) scVars
                  , guards: []
                  , body: Just failCall
                  }
              in
                ExprLet sp [ failBind ] (ExprCase sp scVars (Array.snoc (Array.snoc prefixSimple brSimple) fallthroughBr))

  splitAtComplex xs acc = case Array.uncons xs of
    Nothing -> Tuple acc []
    Just { head: b, tail } ->
      if branchNeedsSplit b then Tuple acc xs
      else splitAtComplex tail (Array.snoc acc b)

  lowerGuards :: Int -> SourceSpan -> Array ParsedGuard -> Maybe SurfaceExpr -> SurfaceExpr
  lowerGuards guardIdx brSp gs mFail = case Array.uncons gs of
    Nothing -> case mFail of
      Just f -> f
      Nothing -> ExprCase brSp [ ExprBool brSp true ] []
    Just { head: g, tail: restGs } ->
      if Array.null restGs then
        lowerConds brSp g.conds g.body mFail
      else
        let
          nextName = "$pgnext_" <> show guardIdx
          nextBody = lowerGuards (guardIdx + 1) brSp restGs mFail
          nextBind = LetVal { span: brSp, name: nextName, params: [ PatWildcard brSp ], sig: Nothing, value: nextBody }
          nextCall = ExprApp brSp (ExprVar brSp Nothing nextName) (ExprInt brSp 0)
        in
          ExprLet brSp [ nextBind ] (lowerConds brSp g.conds g.body (Just nextCall))

  lowerConds :: SourceSpan -> Array ParsedGuardCond -> SurfaceExpr -> Maybe SurfaceExpr -> SurfaceExpr
  lowerConds brSp conds body mFail = case Array.uncons conds of
    Nothing -> body
    Just { head: c, tail: restCs } ->
      let
        inner = lowerConds brSp restCs body mFail
        failBranches = case mFail of
          Nothing -> []
          Just f -> [ { span: brSp, binders: [ PatWildcard brSp ], guards: [], body: Just f } ]
      in
        case c of
          PGuardExpr condE ->
            case mFail of
              Nothing ->
                ExprCase brSp [ ExprBool brSp true ]
                  [ { span: brSp, binders: [ PatWildcard brSp ], guards: [ Tuple condE inner ], body: Nothing } ]
              Just _ ->
                ExprCase brSp [ condE ]
                  (Array.cons { span: brSp, binders: [ PatBool brSp true ], guards: [], body: Just inner } failBranches)
          PGuardPat pat rhs ->
            ExprCase brSp [ rhs ]
              (Array.cons { span: brSp, binders: [ pat ], guards: [], body: Just inner } failBranches)

pBranchBinders :: Int -> ParseState -> Array SurfaceBinder -> Either String (Tuple (Array SurfaceBinder) ParseState)
pBranchBinders minCol st0 acc = do
  Tuple b st1 <- pBinder minCol st0
  let acc' = Array.snoc acc b
  case peekKind st1 of
    TokComma -> pBranchBinders minCol (advance st1) acc'
    _ -> Right (Tuple acc' st1)

pApp :: Int -> P SurfaceExpr
pApp minCol st0 = do
  Tuple fn st1 <- pAccess minCol st0
  loop fn st1
  where
  loop acc st =
    if peekCol st >= minCol then
      if peekKind st == TokAt then do
        Tuple tyArg st1 <- pTypeAtom (advance st)
        loop (ExprTypeApp (mergeSpan (exprSpan acc) (typeSpan tyArg)) acc tyArg) st1
      else if isExprAtomStart (peekKind st) && not (isQualOpAhead st) then do
        Tuple arg st1 <- pAccess minCol st
        loop (ExprApp (mergeSpan (exprSpan acc) (exprSpan arg)) acc arg) st1
      else if isBlockArgStart (peekKind st) then do
        Tuple arg st1 <- pExpr minCol st
        loop (ExprApp (mergeSpan (exprSpan acc) (exprSpan arg)) acc arg) st1
      else
        Right (Tuple acc st)
    else
      Right (Tuple acc st)

isBlockArgStart :: TokenKind -> Boolean
isBlockArgStart = case _ of
  TokBackslash -> true
  TokDo -> true
  TokAdo -> true
  TokCase -> true
  TokLet -> true
  TokIf -> true
  _ -> false

-- | Postfix field access `r.x.y` and record update `r { x = 1, y = 2 }`.
pAccess :: Int -> P SurfaceExpr
pAccess minCol st0 = do
  Tuple base st1 <- pAtom minCol st0
  loop base st1
  where
  loop acc st = case peekKind st of
    TokDot ->
      case peekRecordLabel (advance st) of
        Just lbl ->
          loop (ExprAccess (mergeSpan (exprSpan acc) lbl.span) acc lbl.name) (advance (advance st))
        Nothing -> Right (Tuple acc st)
    TokLBrace | isRecordUpdateAhead st -> do
      Tuple upd st1 <- pRecordUpdate acc (advance st)
      loop upd st1
    _ -> Right (Tuple acc st)

isRecordUpdateAhead :: ParseState -> Boolean
isRecordUpdateAhead st =
  case peekRecordLabel (advance st) of
    Just _ -> case peekTokenAt st 2 of
      Just t2 -> (tokenKind t2) == TokEquals || (tokenKind t2) == TokLBrace
      Nothing -> false
    Nothing -> false

pRecordUpdate :: SurfaceExpr -> P SurfaceExpr
pRecordUpdate base0 st0 = case base0 of
  ExprWildcard wsp ->
    pRecordUpdateInner (ExprWildcard wsp) (ExprVar wsp Nothing "$w0") st0
  _ -> pRecordUpdateInner base0 base0 st0

pRecordUpdateInner :: SurfaceExpr -> SurfaceExpr -> P SurfaceExpr
pRecordUpdateInner outerBase accessBase st0 = loop [] st0
  where
  loop acc st = do
    Tuple labelTok st1 <- expectRecordLabel st
    Tuple val st3 <- case peekKind st1 of
      TokEquals -> pExpr 1 (advance st1)
      TokLBrace ->
        let nestedBase = ExprAccess labelTok.span accessBase labelTok.name
        in pRecordUpdateInner nestedBase nestedBase (advance st1)
      _ -> Left (unexpectedErr st1 "`=` or `{` in record update")
    let acc' = Array.snoc acc (Tuple labelTok.name val)
    case peekKind st3 of
      TokComma -> loop acc' (advance st3)
      TokRBrace -> do
        Tuple endTok st4 <- expect TokRBrace st3
        Right (Tuple (ExprRecordUpdate (mergeSpan (exprSpan outerBase) (tokenSpan endTok)) outerBase acc') st4)
      _ -> Left (unexpectedErr st3 "`,` or `}` in record update")

pAtom :: Int -> P SurfaceExpr
pAtom minCol st = case peekToken st of
  Nothing -> Left "unexpected EOF in expression"
  Just tok -> case (tokenKind tok) of
    TokInt n -> Right (Tuple (ExprInt (tokenSpan tok) n) (advance st))
    TokBigInt s -> Left (spanErr (tokenSpan tok) ("integer literal out of 32-bit Int range: " <> s))
    TokNumber n -> Right (Tuple (ExprNumber (tokenSpan tok) n) (advance st))
    TokString s -> Right (Tuple (ExprString (tokenSpan tok) s) (advance st))
    TokChar c -> Right (Tuple (ExprChar (tokenSpan tok) c) (advance st))
    TokTrue -> Right (Tuple (ExprBool (tokenSpan tok) true) (advance st))
    TokFalse -> Right (Tuple (ExprBool (tokenSpan tok) false) (advance st))
    TokUnderscore -> Right (Tuple (ExprWildcard (tokenSpan tok)) (advance st))
    TokOp "-" -> do
      Tuple inner st1 <- pAccess minCol (advance st)
      Right (Tuple (ExprNegate (mergeSpan (tokenSpan tok) (exprSpan inner)) inner) st1)
    TokLower name -> Right (Tuple (ExprVar (tokenSpan tok) Nothing name) (advance st))
    TokUpper _ -> pQualifiedUpperOrLowerExpr minCol st
    TokLParen ->
      -- Parenthesized operator `(+)`, `(M.+)`, vs parenthesized expression `(e)`
      let st1 = advance st
      in case peekOpToken st1 of
        Just { op } ->
          case peekTokenAt st1 1 of
            Just closeTok | (tokenKind closeTok) == TokRParen ->
              Right (Tuple (ExprVar (mergeSpan (tokenSpan tok) (tokenSpan closeTok)) Nothing op) (advance (advance st1)))
            _ -> pParenExpr st1
        Nothing ->
          case tryQualOp st1 of
            Just (Tuple qop st2) | peekKind st2 == TokRParen ->
              Right (Tuple (ExprVar (mergeSpan (tokenSpan tok) qop.span) (Just qop.modName) qop.op) (advance st2))
            _ -> pParenExpr st1
    TokLBracket ->
      pArrayLiteral (tokenSpan tok) (advance st)
    TokLBrace ->
      pRecordLiteral (tokenSpan tok) (advance st)
    _ -> Left (spanErr (tokenSpan tok) "expected expression")

pParenExpr :: P SurfaceExpr
pParenExpr st = do
  Tuple inner st1 <- pExpr 1 st
  case peekKind st1 of
    TokDoubleColon -> do
      Tuple ty st2 <- pType 1 (advance st1)
      Tuple endTok st3 <- expect TokRParen st2
      Right (Tuple (ExprTyped (mergeSpan (exprSpan inner) (tokenSpan endTok)) inner ty) st3)
    _ -> do
      Tuple _ st2 <- expect TokRParen st1
      Right (Tuple inner st2)

pArrayLiteral :: SourceSpan -> P SurfaceExpr
pArrayLiteral startSpan st0 = case peekKind st0 of
  TokRBracket -> do
    Tuple endTok st1 <- expect TokRBracket st0
    Right (Tuple (ExprArray (mergeSpan startSpan (tokenSpan endTok)) []) st1)
  _ -> loop emptyBuf st0
  where
  loop acc st = do
    Tuple elem st1 <- pExpr 1 st
    let acc' = pushBuf acc elem
    case peekKind st1 of
      TokComma -> loop acc' (advance st1)
      TokRBracket -> do
        Tuple endTok st2 <- expect TokRBracket st1
        Right (Tuple (ExprArray (mergeSpan startSpan (tokenSpan endTok)) (finishBuf acc')) st2)
      _ -> Left (unexpectedErr st1 "`,` or `]` in array literal")

pRecordLiteral :: SourceSpan -> P SurfaceExpr
pRecordLiteral startSpan st0 = case peekKind st0 of
  TokRBrace -> do
    Tuple endTok st1 <- expect TokRBrace st0
    Right (Tuple (ExprRecord (mergeSpan startSpan (tokenSpan endTok)) []) st1)
  _ -> loop emptyBuf st0
  where
  loop acc st = do
    Tuple labelTok st1 <- expectRecordLabel st
    Tuple val st2 <- case peekKind st1 of
      TokColon -> pExpr 1 (advance st1)
      _ -> Right (Tuple (ExprVar labelTok.span Nothing labelTok.name) st1)
    let acc' = pushBuf acc (Tuple labelTok.name val)
    case peekKind st2 of
      TokComma -> loop acc' (advance st2)
      TokRBrace -> do
        Tuple endTok st3 <- expect TokRBrace st2
        Right (Tuple (ExprRecord (mergeSpan startSpan (tokenSpan endTok)) (finishBuf acc')) st3)
      _ -> Left (unexpectedErr st2 "`,` or `}` in record literal")

pQualifiedUpper :: P { span :: SourceSpan, modName :: Maybe ModuleName, name :: String }
pQualifiedUpper st0 = do
  Tuple first st1 <- expectUpper st0
  loop first.span [] first.name st1
  where
  loop startSp mods cur st = case peekKind st of
    TokDot ->
      case peekTokenAt st 1 of
        Just nextTok -> case (tokenKind nextTok) of
          TokUpper seg ->
            loop (mergeSpan startSp (tokenSpan nextTok)) (Array.snoc mods cur) seg (advance (advance st))
          _ -> done startSp mods cur st
        Nothing -> done startSp mods cur st
    _ -> done startSp mods cur st
  done sp mods name st =
    let mMod = if Array.null mods then Nothing else Just mods
    in Right (Tuple { span: sp, modName: mMod, name } st)

pQualifiedUpperOrLowerExpr :: Int -> P SurfaceExpr
pQualifiedUpperOrLowerExpr minCol st0 = do
  Tuple first st1 <- expectUpper st0
  loop first.span [] first.name st1
  where
  loop sp mods cur st = case peekKind st of
    TokDot ->
      case peekTokenAt st 1 of
        Just nextTok -> case (tokenKind nextTok) of
          TokUpper seg ->
            loop (mergeSpan sp (tokenSpan nextTok)) (Array.snoc mods cur) seg (advance (advance st))
          TokLower ident ->
            let
              fullMod = Array.snoc mods cur
              fullSp = mergeSpan sp (tokenSpan nextTok)
            in
              Right (Tuple (ExprVar fullSp (Just fullMod) ident) (advance (advance st)))
          TokDo ->
            pDoQual (Just (Array.snoc mods cur)) minCol (advance st)
          TokAdo ->
            pAdoQual (Just (Array.snoc mods cur)) minCol (advance st)
          TokLParen ->
            let stOp = advance (advance st)
            in case peekOpToken stOp of
              Just { op } ->
                case peekTokenAt stOp 1 of
                  Just closeTok | (tokenKind closeTok) == TokRParen ->
                    let
                      fullMod = Array.snoc mods cur
                      fullSp = mergeSpan sp (tokenSpan closeTok)
                    in
                      Right (Tuple (ExprVar fullSp (Just fullMod) op) (advance (advance stOp)))
                  _ -> done sp mods cur st
              Nothing -> done sp mods cur st
          _ -> done sp mods cur st
        Nothing -> done sp mods cur st
    _ -> done sp mods cur st
  done sp mods ctor st =
    let mMod = if Array.null mods then Nothing else Just mods
    in Right (Tuple (ExprCtor sp mMod ctor) st)

isExprAtomStart :: TokenKind -> Boolean
isExprAtomStart = case _ of
  TokInt _ -> true
  TokBigInt _ -> true
  TokNumber _ -> true
  TokString _ -> true
  TokChar _ -> true
  TokTrue -> true
  TokFalse -> true
  TokUnderscore -> true
  TokLower _ -> true
  TokUpper _ -> true
  TokLParen -> true
  TokLBracket -> true
  TokLBrace -> true
  _ -> false

peekRecordLabel :: ParseState -> Maybe { name :: String, span :: SourceSpan, isString :: Boolean }
peekRecordLabel st = case peekToken st of
  Nothing -> Nothing
  Just tok ->
    let sp = tokenSpan tok
    in case tokenKind tok of
      TokLower s -> Just { name: s, span: sp, isString: false }
      TokString s -> Just { name: s, span: sp, isString: true }
      TokType -> Just { name: "type", span: sp, isString: false }
      TokData -> Just { name: "data", span: sp, isString: false }
      TokNewtype -> Just { name: "newtype", span: sp, isString: false }
      TokClass -> Just { name: "class", span: sp, isString: false }
      TokInstance -> Just { name: "instance", span: sp, isString: false }
      TokDerive -> Just { name: "derive", span: sp, isString: false }
      TokForeign -> Just { name: "foreign", span: sp, isString: false }
      TokModule -> Just { name: "module", span: sp, isString: false }
      TokImport -> Just { name: "import", span: sp, isString: false }
      TokWhere -> Just { name: "where", span: sp, isString: false }
      TokLet -> Just { name: "let", span: sp, isString: false }
      TokIn -> Just { name: "in", span: sp, isString: false }
      TokDo -> Just { name: "do", span: sp, isString: false }
      TokAdo -> Just { name: "ado", span: sp, isString: false }
      TokCase -> Just { name: "case", span: sp, isString: false }
      TokOf -> Just { name: "of", span: sp, isString: false }
      TokIf -> Just { name: "if", span: sp, isString: false }
      TokThen -> Just { name: "then", span: sp, isString: false }
      TokElse -> Just { name: "else", span: sp, isString: false }
      TokForall -> Just { name: "forall", span: sp, isString: false }
      TokTrue -> Just { name: "true", span: sp, isString: false }
      TokFalse -> Just { name: "false", span: sp, isString: false }
      TokInfix -> Just { name: "infix", span: sp, isString: false }
      TokInfixl -> Just { name: "infixl", span: sp, isString: false }
      TokInfixr -> Just { name: "infixr", span: sp, isString: false }
      _ -> Nothing

expectRecordLabel :: P { name :: String, span :: SourceSpan, isString :: Boolean }
expectRecordLabel st = case peekRecordLabel st of
  Just lbl -> Right (Tuple lbl (advance st))
  Nothing -> Left (unexpectedErr st "record label")

-- | Token stream utilities.

statePos :: ParseState -> Int
statePos = case _ of
  TNil pos -> pos
  TCons _ pos _ -> pos

peekToken :: ParseState -> Maybe Token
peekToken = case _ of
  TNil _ -> Nothing
  TCons tok _ _ -> Just tok

peekTokenAt :: ParseState -> Int -> Maybe Token
peekTokenAt st offset =
  if offset <= 0 then peekToken st
  else case st of
    TNil _ -> Nothing
    TCons _ _ rest -> peekTokenAt rest (offset - 1)

peekKind :: ParseState -> TokenKind
peekKind st = case peekToken st of
  Nothing -> TokEOF
  Just t -> (tokenKind t)

peekCol :: ParseState -> Int
peekCol st = case peekToken st of
  Nothing -> 0
  Just t ->
    if (tokenKind t) == TokEOF then 0 else (tokenSpan t).start.column

peekOpToken :: ParseState -> Maybe { op :: String, span :: SourceSpan }
peekOpToken st = case peekToken st of
  Just tok -> case (tokenKind tok) of
    TokOp op -> Just { op, span: (tokenSpan tok) }
    TokLeftFatArrow -> Just { op: "<=", span: (tokenSpan tok) }
    TokColon -> Just { op: ":", span: (tokenSpan tok) }
    TokDotDot -> Just { op: "..", span: (tokenSpan tok) }
    _ -> Nothing
  Nothing -> Nothing

advance :: ParseState -> ParseState
advance = case _ of
  TNil pos -> TNil pos
  TCons _ _ rest -> rest

expect :: TokenKind -> P Token
expect wanted st = case peekToken st of
  Nothing -> Left "unexpected EOF"
  Just tok ->
    if (tokenKind tok) == wanted then Right (Tuple tok (advance st))
    else Left (spanErr (tokenSpan tok) "unexpected token")

expectUpper :: P { name :: String, span :: SourceSpan }
expectUpper st = case peekToken st of
  Just tok -> case (tokenKind tok) of
    TokUpper name -> Right (Tuple { name, span: (tokenSpan tok) } (advance st))
    _ -> Left (spanErr (tokenSpan tok) "expected uppercase identifier")
  Nothing -> Left "unexpected EOF, expected uppercase identifier"

expectLower :: P { name :: String, span :: SourceSpan }
expectLower st = case peekToken st of
  Just tok -> case (tokenKind tok) of
    TokLower name -> Right (Tuple { name, span: (tokenSpan tok) } (advance st))
    _ -> Left (spanErr (tokenSpan tok) "expected lowercase identifier")
  Nothing -> Left "unexpected EOF, expected lowercase identifier"

expectLowerExact :: String -> P Token
expectLowerExact expected st = case peekToken st of
  Just tok -> case (tokenKind tok) of
    TokLower n | n == expected -> Right (Tuple tok (advance st))
    _ -> Left (spanErr (tokenSpan tok) ("expected `" <> expected <> "`"))
  Nothing -> Left ("unexpected EOF, expected `" <> expected <> "`")

expectInt :: P { val :: Int, span :: SourceSpan }
expectInt st = case peekToken st of
  Just tok -> case (tokenKind tok) of
    TokInt n -> Right (Tuple { val: n, span: (tokenSpan tok) } (advance st))
    _ -> Left (spanErr (tokenSpan tok) "expected integer")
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
  Just tok -> spanErr (tokenSpan tok) ("unexpected token, expected " <> expected)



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
  TyString sp _ -> sp
  TyInt sp _ -> sp
  TyWildcard sp -> sp
  TyApp sp _ _ -> sp
  TyOp sp _ _ _ _ -> sp
  TyKinded sp _ _ -> sp
  TyArrow sp _ _ -> sp
  TyForall sp _ _ -> sp
  TyConstrained sp _ _ -> sp
  TyRecord sp _ _ -> sp
  TyRow sp _ _ -> sp

setTypeSpan :: SourceSpan -> TypeExpr -> TypeExpr
setTypeSpan sp = case _ of
  TyCon _ m n -> TyCon sp m n
  TyVar _ v -> TyVar sp v
  TyString _ s -> TyString sp s
  TyInt _ n -> TyInt sp n
  TyWildcard _ -> TyWildcard sp
  TyApp _ a b -> TyApp sp a b
  TyOp _ l m o r -> TyOp sp l m o r
  TyKinded _ t k -> TyKinded sp t k
  TyArrow _ a b -> TyArrow sp a b
  TyForall _ vs b -> TyForall sp vs b
  TyConstrained _ cs b -> TyConstrained sp cs b
  TyRecord _ fs t -> TyRecord sp fs t
  TyRow _ fs t -> TyRow sp fs t

binderSpan :: SurfaceBinder -> SourceSpan
binderSpan = case _ of
  PatWildcard sp -> sp
  PatVar sp _ -> sp
  PatInt sp _ -> sp
  PatNumber sp _ -> sp
  PatString sp _ -> sp
  PatChar sp _ -> sp
  PatBool sp _ -> sp
  PatCtor sp _ _ _ -> sp
  PatNamed sp _ _ -> sp
  PatArray sp _ -> sp
  PatRecord sp _ -> sp
  PatOpChain sp _ _ -> sp
  PatTyped sp _ _ -> sp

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
  ExprNumber sp _ -> sp
  ExprString sp _ -> sp
  ExprChar sp _ -> sp
  ExprBool sp _ -> sp
  ExprWildcard sp -> sp
  ExprNegate sp _ -> sp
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
  ExprDo sp _ _ -> sp
  ExprAdo sp _ _ _ -> sp
  ExprIf sp _ _ _ -> sp
  ExprCase sp _ _ -> sp
  ExprTyped sp _ _ -> sp
  ExprTypeApp sp _ _ -> sp


