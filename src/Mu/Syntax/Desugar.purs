module Mu.Syntax.Desugar
  ( desugarExpr
  , desugarLetBinding
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Mu.CoreFn.Types (SourceSpan)
import Mu.Module.Interface (OpInfo)
import Mu.Syntax.Ast (Associativity(..), CaseBranch, DoStmt(..), LetBinding(..), OpSegment, SurfaceBinder(..), SurfaceExpr(..))

-- | Desugar operator chains (shunting-yard precedence/associativity), parenthesized
-- | operator variables `(+)`, and `do` notation into plain function application / lambdas.
desugarExpr :: Map String OpInfo -> Boolean -> SurfaceExpr -> Either String SurfaceExpr
desugarExpr ops hasDiscard = go
  where
  go = case _ of
    ExprInt sp n -> Right (ExprInt sp n)
    ExprString sp s -> Right (ExprString sp s)
    ExprChar sp c -> Right (ExprChar sp c)
    ExprBool sp b -> Right (ExprBool sp b)
    ExprCtor sp m n -> Right (ExprCtor sp m n)
    ExprVar sp m n ->
      case m of
        Nothing ->
          case Map.lookup n ops of
            Just info -> Right (ExprVar sp (Just info.targetMod) info.targetName)
            Nothing -> Right (ExprVar sp Nothing n)
        Just _ -> Right (ExprVar sp m n)
    ExprArray sp xs -> do
      xs' <- traverseEither go xs
      Right (ExprArray sp xs')
    ExprRecord sp fs -> do
      fs' <- traverseEither (\(Tuple k v) -> map (Tuple k) (go v)) fs
      Right (ExprRecord sp fs')
    ExprRecordUpdate sp base fs -> do
      base' <- go base
      fs' <- traverseEither (\(Tuple k v) -> map (Tuple k) (go v)) fs
      Right (ExprRecordUpdate sp base' fs')
    ExprAccess sp e f -> do
      e' <- go e
      Right (ExprAccess sp e' f)
    ExprApp sp f x -> do
      f' <- go f
      x' <- go x
      Right (ExprApp sp f' x')
    ExprLam sp ps body -> do
      body' <- go body
      Right (ExprLam sp ps body')
    ExprLet sp binds body -> do
      binds' <- traverseEither (desugarLetBinding ops hasDiscard) binds
      body' <- go body
      Right (ExprLet sp binds' body')
    ExprIf sp c t f -> do
      c' <- go c
      t' <- go t
      f' <- go f
      Right (ExprIf sp c' t' f')
    ExprCase sp scs branches -> do
      scs' <- traverseEither go scs
      branches' <- traverseEither desugarBranch branches
      Right (ExprCase sp scs' branches')
    ExprOpChain _ first segs -> do
      first' <- go first
      segs' <- traverseEither (\s -> map (\r -> s { rhs = r }) (go s.rhs)) segs
      resolveOpChain ops first' segs'
    ExprDo sp stmts -> do
      stmts' <- traverseEither desugarDoStmt stmts
      desugarDoBlock sp hasDiscard stmts'
    ExprTyped sp inner ty -> do
      inner' <- go inner
      Right (ExprTyped sp inner' ty)

  desugarBranch :: CaseBranch -> Either String CaseBranch
  desugarBranch br = do
    guards' <- traverseEither (\(Tuple g e) -> do
      g' <- go g
      e' <- go e
      Right (Tuple g' e')) br.guards
    body' <- case br.body of
      Nothing -> Right Nothing
      Just b -> map Just (go b)
    Right (br { guards = guards', body = body' })

  desugarDoStmt :: DoStmt -> Either String DoStmt
  desugarDoStmt = case _ of
    DoBind sp pat e -> map (DoBind sp pat) (go e)
    DoLet sp binds -> map (DoLet sp) (traverseEither (desugarLetBinding ops hasDiscard) binds)
    DoExpr sp e -> map (DoExpr sp) (go e)

desugarLetBinding :: Map String OpInfo -> Boolean -> LetBinding -> Either String LetBinding
desugarLetBinding ops hasDiscard = case _ of
  LetVal lb -> do
    val' <- desugarExpr ops hasDiscard lb.value
    Right (LetVal (lb { value = val' }))
  LetPat sp pat val -> do
    val' <- desugarExpr ops hasDiscard val
    Right (LetPat sp pat val')

-- | Desugar `do` statements from right to left into `bind` / `discard` calls.
desugarDoBlock :: SourceSpan -> Boolean -> Array DoStmt -> Either String SurfaceExpr
desugarDoBlock sp hasDiscard stmts =
  case Array.unsnoc stmts of
    Nothing -> Left (spanErr sp "empty `do` block")
    Just { init, last } -> do
      lastExpr <- case last of
        DoExpr _ e -> Right e
        DoBind s _ _ -> Left (spanErr s "last statement in a `do` block cannot be a bind (`<-`)")
        DoLet s _ -> Left (spanErr s "last statement in a `do` block cannot be a `let`")
      foldrEither (wrapDoStmt hasDiscard) lastExpr init

wrapDoStmt :: Boolean -> DoStmt -> SurfaceExpr -> Either String SurfaceExpr
wrapDoStmt hasDiscard stmt rest = case stmt of
  DoLet sp binds ->
    Right (ExprLet sp binds rest)
  DoBind sp pat rhs ->
    let
      bindFn = ExprVar sp Nothing "bind"
      lam = ExprLam sp [ pat ] rest
    in
      Right (ExprApp sp (ExprApp sp bindFn rhs) lam)
  DoExpr sp rhs ->
    let
      fnName = if hasDiscard then "discard" else "bind"
      fnVar = ExprVar sp Nothing fnName
      lam = ExprLam sp [ PatWildcard sp ] rest
    in
      Right (ExprApp sp (ExprApp sp fnVar rhs) lam)

-- | Shunting-yard operator precedence & associativity resolver.
type PendingOp =
  { span :: SourceSpan
  , op :: String
  , info :: OpInfo
  }

resolveOpChain :: Map String OpInfo -> SurfaceExpr -> Array OpSegment -> Either String SurfaceExpr
resolveOpChain ops first segs = do
  res <- foldl step (Right { vals: [ first ], opStack: [] }) segs
  drainAll res.vals res.opStack
  where
  step acc seg = case acc of
    Left err -> Left err
    Right st ->
      case Map.lookup seg.op ops of
        Nothing ->
          Left (spanErr seg.span ("unknown operator `" <> seg.op <> "` (missing infix declaration or import)"))
        Just info -> do
          let incoming = { span: seg.span, op: seg.op, info }
          popped <- popHigher incoming st.vals st.opStack
          Right
            { vals: Array.snoc popped.vals seg.rhs
            , opStack: Array.snoc popped.opStack incoming
            }

  popHigher :: PendingOp -> Array SurfaceExpr -> Array PendingOp -> Either String { vals :: Array SurfaceExpr, opStack :: Array PendingOp }
  popHigher inc vals stack = case Array.unsnoc stack of
    Nothing -> Right { vals, opStack: stack }
    Just { init, last: top } ->
      if top.info.prec > inc.info.prec then do
        vals' <- applyTopOp top vals
        popHigher inc vals' init
      else if top.info.prec == inc.info.prec then
        case Tuple top.info.assoc inc.info.assoc of
          Tuple InfixLeft InfixLeft -> do
            vals' <- applyTopOp top vals
            popHigher inc vals' init
          Tuple InfixRight InfixRight ->
            Right { vals, opStack: stack }
          _ ->
            Left (spanErr inc.span ("ambiguous/non-associative operator precedence between `" <> top.op <> "` and `" <> inc.op <> "`"))
      else
        Right { vals, opStack: stack }

  drainAll :: Array SurfaceExpr -> Array PendingOp -> Either String SurfaceExpr
  drainAll vals stack = case Array.unsnoc stack of
    Nothing -> case vals of
      [ single ] -> Right single
      _ -> Left "internal operator resolution error"
    Just { init, last: top } -> do
      vals' <- applyTopOp top vals
      drainAll vals' init

  applyTopOp :: PendingOp -> Array SurfaceExpr -> Either String (Array SurfaceExpr)
  applyTopOp top vals = case Array.unsnoc vals of
    Nothing -> Left (spanErr top.span "missing right operand")
    Just { init: rest1, last: rhs } -> case Array.unsnoc rest1 of
      Nothing -> Left (spanErr top.span "missing left operand")
      Just { init: rest2, last: lhs } ->
        let
          opVar = ExprVar top.span (Just top.info.targetMod) top.info.targetName
          applied = ExprApp top.span (ExprApp top.span opVar lhs) rhs
        in
          Right (Array.snoc rest2 applied)

spanErr :: SourceSpan -> String -> String
spanErr sp msg =
  sp.name <> ":" <> show sp.start.line <> ":" <> show sp.start.column <> ": error: " <> msg

traverseEither :: forall e a b. (a -> Either e b) -> Array a -> Either e (Array b)
traverseEither f xs =
  foldl
    (\acc x -> case acc of
      Left err -> Left err
      Right ys -> case f x of
        Left err -> Left err
        Right y -> Right (Array.snoc ys y)
    )
    (Right [])
    xs

foldrEither :: forall e a b. (a -> b -> Either e b) -> b -> Array a -> Either e b
foldrEither f init xs = go (Array.length xs - 1) init
  where
  go i acc =
    if i < 0 then Right acc
    else case Array.index xs i of
      Nothing -> Right acc
      Just x -> case f x acc of
        Left err -> Left err
        Right acc' -> go (i - 1) acc'
