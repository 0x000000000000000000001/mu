module Mu.Syntax.Desugar
  ( desugarExpr
  , desugarLetBinding
  , desugarBinder
  ) where

import Prelude

import Data.Array as Array
import Data.Char (toCharCode)
import Data.Either (Either(..))
import Data.Foldable (foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.String.CodeUnits as SCU
import Data.Tuple (Tuple(..))
import Mu.CoreFn.Types (SourceSpan)
import Mu.Module.Interface (OpInfo)
import Mu.Pure as Pure
import Mu.Syntax.Ast (Associativity(..), BinderOpSegment, CaseBranch, DoStmt(..), LetBinding(..), OpSegment, SurfaceBinder(..), SurfaceExpr(..))

type QOpMap = Map String (Map String OpInfo)

data SList a
  = SNil
  | SCons a (SList a)

slistToArray :: forall a. SList a -> Array a
slistToArray xs = Pure.finishBuf (go xs Pure.emptyBuf)
  where
  go l buf = case l of
    SNil -> buf
    SCons h t -> go t (Pure.pushBuf buf h)

modKeyFast :: Array String -> String
modKeyFast = case _ of
  [ a ] -> a
  [ a, b ] -> a <> "." <> b
  [ a, b, c ] -> a <> "." <> b <> "." <> c
  xs -> Pure.joinStrings "." xs

-- | Desugar operator chains (shunting-yard precedence/associativity), parenthesized
-- | operator variables `(+)`, and `do` notation into plain function application / lambdas.
desugarExpr :: Map String OpInfo -> QOpMap -> Boolean -> SurfaceExpr -> Either String SurfaceExpr
desugarExpr ops qOps hasDiscard = go
  where
  go = case _ of
    ExprInt sp n -> Right (ExprInt sp n)
    ExprNumber sp n -> Right (ExprNumber sp n)
    ExprString sp s -> Right (ExprString sp s)
    ExprChar sp c -> Right (ExprChar sp c)
    ExprBool sp b -> Right (ExprBool sp b)
    ExprWildcard sp -> Right (ExprWildcard sp)
    ExprNegate sp inner ->
      case inner of
        ExprWildcard wsp ->
          Right (ExprLam sp [ PatVar wsp "$w0" ] (ExprApp sp (ExprVar sp Nothing "negate") (ExprVar wsp Nothing "$w0")))
        _ -> do
          inner' <- go inner
          Right (ExprApp sp (ExprVar sp Nothing "negate") inner')
    ExprCtor sp m n -> Right (ExprCtor sp m n)
    ExprVar sp m n ->
      if isNonOpStart n then Right (ExprVar sp m n)
      else case lookupOp ops qOps m n of
        Just info ->
          if isUpperStart info.targetName then
            Right (ExprCtor sp (Just info.targetMod) info.targetName)
          else
            Right (ExprVar sp (Just info.targetMod) info.targetName)
        Nothing -> Right (ExprVar sp m n)
    ExprArray sp xs -> do
      let
        hasWildcard = Array.any (\x -> case x of
          ExprWildcard _ -> true
          _ -> false) xs
      if not hasWildcard then do
        xs' <- traverseEither go xs
        Right (ExprArray sp xs')
      else do
        let
          Tuple { params, exprs } _ =
            foldl
              (\(Tuple acc idx) x -> case x of
                ExprWildcard wsp ->
                  let w = "$w" <> show idx
                  in Tuple { params: Pure.pushBuf acc.params (PatVar wsp w), exprs: Pure.pushBuf acc.exprs (ExprVar wsp Nothing w) } (idx + 1)
                _ -> Tuple { params: acc.params, exprs: Pure.pushBuf acc.exprs x } idx
              )
              (Tuple { params: Pure.emptyBuf, exprs: Pure.emptyBuf } 0)
              xs
        xs' <- traverseEither go (Pure.finishBuf exprs)
        let arrE = ExprArray sp xs'
        Right (ExprLam sp (Pure.finishBuf params) arrE)
    ExprRecord sp fs -> do
      let
        hasWildcard = Array.any (\(Tuple _ v) -> case v of
          ExprWildcard _ -> true
          _ -> false) fs
      if not hasWildcard then do
        fs' <- traverseEither (\(Tuple k v) -> map (Tuple k) (go v)) fs
        Right (ExprRecord sp fs')
      else do
        let
          Tuple { params, fields } _ =
            foldl
              (\(Tuple acc idx) (Tuple k v) -> case v of
                ExprWildcard wsp ->
                  let w = "$w" <> show idx
                  in Tuple { params: Pure.pushBuf acc.params (PatVar wsp w), fields: Pure.pushBuf acc.fields (Tuple k (ExprVar wsp Nothing w)) } (idx + 1)
                _ -> Tuple { params: acc.params, fields: Pure.pushBuf acc.fields (Tuple k v) } idx
              )
              (Tuple { params: Pure.emptyBuf, fields: Pure.emptyBuf } 0)
              fs
        fs' <- traverseEither (\(Tuple k v) -> map (Tuple k) (go v)) (Pure.finishBuf fields)
        let recE = ExprRecord sp fs'
        Right (ExprLam sp (Pure.finishBuf params) recE)
    ExprRecordUpdate sp base fs -> do
      let
        hasNestedWildcard = case _ of
          ExprWildcard _ -> true
          ExprRecordUpdate _ innerBase innerFs ->
            hasNestedWildcard innerBase || Array.any (\(Tuple _ v) -> hasNestedWildcard v) innerFs
          _ -> false
        baseIsWildcard = case base of
          ExprWildcard _ -> true
          _ -> false
        fieldsHaveWildcard = Array.any (\(Tuple _ v) -> hasNestedWildcard v) fs
      if not baseIsWildcard && not fieldsHaveWildcard then do
        base' <- go base
        fs' <- traverseEither (\(Tuple k v) -> map (Tuple k) (go v)) fs
        Right (ExprRecordUpdate sp base' fs')
      else do
        let
          collectField acc0 (Tuple k v) = case v of
            ExprWildcard wsp ->
              let w = "$w" <> show acc0.idx
              in
                { params: Pure.pushBuf acc0.params (PatVar wsp w)
                , fields: Pure.pushBuf acc0.fields (Tuple k (ExprVar wsp Nothing w))
                , idx: acc0.idx + 1
                }
            ExprRecordUpdate innerSp innerBase innerFs | Array.any (\(Tuple _ iv) -> hasNestedWildcard iv) innerFs ->
              let
                sub = foldl collectField { params: acc0.params, fields: Pure.emptyBuf, idx: acc0.idx } innerFs
                subUpd = ExprRecordUpdate innerSp innerBase (Pure.finishBuf sub.fields)
              in
                { params: sub.params, fields: Pure.pushBuf acc0.fields (Tuple k subUpd), idx: sub.idx }
            _ ->
              { params: acc0.params, fields: Pure.pushBuf acc0.fields (Tuple k v), idx: acc0.idx }

          initAcc = case base of
            ExprWildcard wsp ->
              { params: Pure.pushBuf Pure.emptyBuf (PatVar wsp "$w0")
              , baseE: ExprVar wsp Nothing "$w0"
              , idx: 1
              }
            _ ->
              { params: Pure.emptyBuf, baseE: base, idx: 0 }
          collected = foldl collectField { params: initAcc.params, fields: Pure.emptyBuf, idx: initAcc.idx } fs
          desugarNestedUpd = case _ of
            ExprRecordUpdate innerSp innerBase innerFs -> do
              ib' <- go innerBase
              ifs' <- traverseEither (\(Tuple ik iv) -> map (Tuple ik) (desugarNestedUpd iv)) innerFs
              Right (ExprRecordUpdate innerSp ib' ifs')
            other -> go other
        base' <- go initAcc.baseE
        fs' <- traverseEither (\(Tuple k v) -> map (Tuple k) (desugarNestedUpd v)) (Pure.finishBuf collected.fields)
        let updE = ExprRecordUpdate sp base' fs'
        Right (ExprLam sp (Pure.finishBuf collected.params) updE)
    ExprAccess sp e f ->
      case unwindWildcardAccess (ExprAccess sp e f) [] of
        Just { wsp, fields } ->
          let
            body = foldl (\acc fld -> ExprAccess sp acc fld) (ExprVar wsp Nothing "$w0") fields
          in
            Right (ExprLam sp [ PatVar wsp "$w0" ] body)
        Nothing -> do
          e' <- go e
          Right (ExprAccess sp e' f)
    ExprApp sp f x ->
      if not (hasDirectAppWildcard f) && not (isWildcardExpr x) then do
        f' <- go f
        x' <- go x
        Right (ExprApp sp f' x')
      else do
        let
          Tuple headE args = unwindAppExpr (ExprApp sp f x) SNil
          Tuple { params: p0, headE': hE } idx0 = case headE of
            ExprWildcard wsp -> Tuple { params: [ PatVar wsp "$w0" ], headE': ExprVar wsp Nothing "$w0" } 1
            _ -> Tuple { params: [], headE': headE } 0
          Tuple { params, args': aEs } _ =
            foldl
              (\(Tuple acc idx) a -> case a of
                ExprWildcard wsp ->
                  let w = "$w" <> show idx
                  in Tuple { params: Array.snoc acc.params (PatVar wsp w), args': Pure.pushBuf acc.args' (ExprVar wsp Nothing w) } (idx + 1)
                _ -> Tuple { params: acc.params, args': Pure.pushBuf acc.args' a } idx
              )
              (Tuple { params: p0, args': Pure.emptyBuf } idx0)
              args
        h' <- go hE
        as' <- traverseEither go (Pure.finishBuf aEs)
        let appE = foldl (\acc a -> ExprApp sp acc a) h' as'
        Right (if Array.null params then appE else ExprLam sp params appE)
    ExprLam sp ps body -> do
      ps' <- traverseEither (desugarBinder ops qOps) ps
      body' <- go body
      Right (ExprLam sp ps' body')
    ExprLet sp binds body -> do
      binds' <- traverseEither (desugarLetBinding ops qOps hasDiscard) binds
      body' <- go body
      Right (ExprLet sp binds' body')
    ExprIf sp c t f ->
      if not (isWildcardExpr c) && not (isWildcardExpr t) && not (isWildcardExpr f) then do
        c' <- go c
        t' <- go t
        f' <- go f
        Right (ExprIf sp c' t' f')
      else do
        let
          stepW (Tuple { params, out } idx) e = case e of
            ExprWildcard wsp ->
              let w = "$w" <> show idx
              in Tuple { params: Array.snoc params (PatVar wsp w), out: Array.snoc out (ExprVar wsp Nothing w) } (idx + 1)
            _ -> Tuple { params, out: Array.snoc out e } idx
          Tuple r _ = foldl stepW (Tuple { params: [], out: [] } 0) [ c, t, f ]
        case r.out of
          [ c0, t0, f0 ] -> do
            c' <- go c0
            t' <- go t0
            f' <- go f0
            let ifE = ExprIf sp c' t' f'
            Right (if Array.null r.params then ifE else ExprLam sp r.params ifE)
          _ -> do
            c' <- go c
            t' <- go t
            f' <- go f
            Right (ExprIf sp c' t' f')
    ExprCase sp scs branches -> do
      scs' <- traverseEither go scs
      branches' <- traverseEither desugarBranch branches
      Right (ExprCase sp scs' branches')
    ExprOpChain sp first segs ->
      if not (isWildcardExpr first) && not (Array.any (\s -> isWildcardExpr s.rhs) segs) then do
        first' <- go first
        segs' <- traverseEither
          (\s -> do
            r <- go s.rhs
            bt' <- case s.backtickExpr of
              Nothing -> Right Nothing
              Just be -> map Just (go be)
            Right (s { rhs = r, backtickExpr = bt' })
          )
          segs
        resolveOpChain ops qOps first' segs'
      else do
        let
          Tuple { params: p0, firstE } idx0 = case first of
            ExprWildcard wsp -> Tuple { params: [ PatVar wsp "$w0" ], firstE: ExprVar wsp Nothing "$w0" } 1
            _ -> Tuple { params: [], firstE: first } 0
          Tuple { params, segsOut } _ =
            foldl
              (\(Tuple acc idx) s -> case s.rhs of
                ExprWildcard wsp ->
                  let w = "$w" <> show idx
                  in Tuple { params: Array.snoc acc.params (PatVar wsp w), segsOut: Pure.pushBuf acc.segsOut (s { rhs = ExprVar wsp Nothing w }) } (idx + 1)
                _ -> Tuple { params: acc.params, segsOut: Pure.pushBuf acc.segsOut s } idx
              )
              (Tuple { params: p0, segsOut: Pure.emptyBuf } idx0)
              segs
        first' <- go firstE
        segs' <- traverseEither
          (\s -> do
            r <- go s.rhs
            bt' <- case s.backtickExpr of
              Nothing -> Right Nothing
              Just be -> map Just (go be)
            Right (s { rhs = r, backtickExpr = bt' })
          )
          (Pure.finishBuf segsOut)
        resolved <- resolveOpChain ops qOps first' segs'
        Right (if Array.null params then resolved else ExprLam sp params resolved)
    ExprDo sp mQual stmts -> do
      stmts' <- traverseEither desugarDoStmt stmts
      desugarDoBlock sp mQual hasDiscard stmts'
    ExprAdo sp mQual stmts body -> do
      stmts' <- traverseEither desugarDoStmt stmts
      body' <- go body
      desugarAdoBlock sp mQual stmts' body'
    ExprTyped sp inner ty ->
      case inner of
        ExprWildcard wsp ->
          Right (ExprLam sp [ PatVar wsp "$w0" ] (ExprTyped sp (ExprVar wsp Nothing "$w0") ty))
        _ -> do
          inner' <- go inner
          Right (ExprTyped sp inner' ty)
    ExprTypeApp sp fn ty -> do
      fn' <- go fn
      Right (ExprTypeApp sp fn' ty)

  desugarBranch :: CaseBranch -> Either String CaseBranch
  desugarBranch br = do
    binders' <- traverseEither (desugarBinder ops qOps) br.binders
    guards' <- traverseEither (\(Tuple g e) -> do
      g' <- go g
      e' <- go e
      Right (Tuple g' e')) br.guards
    body' <- case br.body of
      Nothing -> Right Nothing
      Just b -> map Just (go b)
    Right (br { binders = binders', guards = guards', body = body' })

  desugarDoStmt :: DoStmt -> Either String DoStmt
  desugarDoStmt = case _ of
    DoBind sp pat e -> do
      pat' <- desugarBinder ops qOps pat
      e' <- go e
      Right (DoBind sp pat' e')
    DoLet sp binds -> map (DoLet sp) (traverseEither (desugarLetBinding ops qOps hasDiscard) binds)
    DoExpr sp e -> map (DoExpr sp) (go e)

desugarLetBinding :: Map String OpInfo -> QOpMap -> Boolean -> LetBinding -> Either String LetBinding
desugarLetBinding ops qOps hasDiscard = case _ of
  LetVal lb -> do
    ps' <- traverseEither (desugarBinder ops qOps) lb.params
    val' <- desugarExpr ops qOps hasDiscard lb.value
    Right (LetVal (lb { params = ps', value = val' }))
  LetPat sp pat val -> do
    pat' <- desugarBinder ops qOps pat
    val' <- desugarExpr ops qOps hasDiscard val
    Right (LetPat sp pat' val')

desugarBinder :: Map String OpInfo -> QOpMap -> SurfaceBinder -> Either String SurfaceBinder
desugarBinder ops qOps = go
  where
  go = case _ of
    PatWildcard sp -> Right (PatWildcard sp)
    PatVar sp n -> Right (PatVar sp n)
    PatInt sp n -> Right (PatInt sp n)
    PatNumber sp n -> Right (PatNumber sp n)
    PatString sp s -> Right (PatString sp s)
    PatChar sp c -> Right (PatChar sp c)
    PatBool sp b -> Right (PatBool sp b)
    PatCtor sp m n args -> do
      args' <- traverseEither go args
      Right (PatCtor sp m n args')
    PatNamed sp n inner -> do
      inner' <- go inner
      Right (PatNamed sp n inner')
    PatArray sp xs -> do
      xs' <- traverseEither go xs
      Right (PatArray sp xs')
    PatRecord sp fs -> do
      fs' <- traverseEither (\(Tuple k p) -> map (Tuple k) (go p)) fs
      Right (PatRecord sp fs')
    PatTyped sp inner ty -> do
      inner' <- go inner
      Right (PatTyped sp inner' ty)
    PatOpChain _ first segs -> do
      first' <- go first
      segs' <- traverseEither (\s -> map (\r -> s { rhs = r }) (go s.rhs)) segs
      resolveBinderOpChain ops qOps first' segs'

lookupOp :: Map String OpInfo -> QOpMap -> Maybe (Array String) -> String -> Maybe OpInfo
lookupOp ops qOps mMod op = case mMod of
  Nothing -> Map.lookup op ops
  Just mn -> case Map.lookup (modKeyFast mn) qOps of
    Nothing -> Nothing
    Just m -> Map.lookup op m

resolveBinderOpChain :: Map String OpInfo -> QOpMap -> SurfaceBinder -> Array BinderOpSegment -> Either String SurfaceBinder
resolveBinderOpChain ops qOps first segs = do
  res <- foldl step (Right { vals: [ first ], opStack: [] }) segs
  drainAll res.vals res.opStack
  where
  step acc seg = case acc of
    Left err -> Left err
    Right st ->
      case lookupOp ops qOps seg.modName seg.op of
        Nothing ->
          Left (spanErr seg.span ("unknown pattern operator `" <> seg.op <> "`"))
        Just info -> do
          let
            incoming =
              { span: seg.span
              , op: seg.op
              , isBacktick: false
              , backtickMod: Nothing
              , prec: info.prec
              , assoc: info.assoc
              , targetMod: Just info.targetMod
              , targetName: info.targetName
              }
          popped <- popHigher incoming st.vals st.opStack
          Right
            { vals: Array.snoc popped.vals seg.rhs
            , opStack: Array.snoc popped.opStack incoming
            }

  popHigher inc vals stack = case Array.unsnoc stack of
    Nothing -> Right { vals, opStack: stack }
    Just { init, last: top } ->
      if top.prec > inc.prec then do
        vals' <- applyTopOp top vals
        popHigher inc vals' init
      else if top.prec == inc.prec then
        case Tuple top.assoc inc.assoc of
          Tuple InfixLeft InfixLeft -> do
            vals' <- applyTopOp top vals
            popHigher inc vals' init
          Tuple InfixRight InfixRight ->
            Right { vals, opStack: stack }
          _ ->
            Left (spanErr inc.span ("ambiguous/non-associative pattern operator precedence between `" <> top.op <> "` and `" <> inc.op <> "`"))
      else
        Right { vals, opStack: stack }

  drainAll vals stack = case Array.unsnoc stack of
    Nothing -> case vals of
      [ single ] -> Right single
      _ -> Left "internal pattern operator resolution error"
    Just { init, last: top } -> do
      vals' <- applyTopOp top vals
      drainAll vals' init

  applyTopOp top vals = case Array.unsnoc vals of
    Nothing -> Left (spanErr top.span "missing right pattern operand")
    Just { init: rest1, last: rhs } -> case Array.unsnoc rest1 of
      Nothing -> Left (spanErr top.span "missing left pattern operand")
      Just { init: rest2, last: lhs } ->
        Right (Array.snoc rest2 (PatCtor top.span top.targetMod top.targetName [ lhs, rhs ]))

-- | Desugar `do` statements from right to left into `bind` / `discard` calls.
desugarDoBlock :: SourceSpan -> Maybe (Array String) -> Boolean -> Array DoStmt -> Either String SurfaceExpr
desugarDoBlock sp mQual hasDiscard stmts =
  case Array.unsnoc stmts of
    Nothing -> Left (spanErr sp "empty `do` block")
    Just { init, last } -> do
      lastExpr <- case last of
        DoExpr _ e -> Right e
        DoBind s _ _ -> Left (spanErr s "last statement in a `do` block cannot be a bind (`<-`)")
        DoLet s _ -> Left (spanErr s "last statement in a `do` block cannot be a `let`")
      foldrEither (wrapDoStmt mQual hasDiscard) lastExpr init

wrapDoStmt :: Maybe (Array String) -> Boolean -> DoStmt -> SurfaceExpr -> Either String SurfaceExpr
wrapDoStmt mQual hasDiscard stmt rest = case stmt of
  DoLet sp binds ->
    Right (ExprLet sp binds rest)
  DoBind sp pat rhs ->
    let
      bindFn = ExprVar sp mQual "bind"
      lam = ExprLam sp [ pat ] rest
    in
      Right (ExprApp sp (ExprApp sp bindFn rhs) lam)
  DoExpr sp rhs ->
    let
      isQual = case mQual of
        Just _ -> true
        Nothing -> false
      fnName = if hasDiscard || isQual then "discard" else "bind"
      fnVar = ExprVar sp mQual fnName
      lam = ExprLam sp [ PatWildcard sp ] rest
    in
      Right (ExprApp sp (ExprApp sp fnVar rhs) lam)

-- | Desugar `ado` blocks into `pure` / `map` / `apply`.
desugarAdoBlock :: SourceSpan -> Maybe (Array String) -> Array DoStmt -> SurfaceExpr -> Either String SurfaceExpr
desugarAdoBlock sp mQual stmts body =
  let
    -- Collect bind statements and fold into `apply (... (map (\p1 p2 ... -> body) e1) ...) ek`
    binds =
      Array.mapMaybe
        (\s -> case s of
          DoBind sSp pat e -> Just { sp: sSp, pat, expr: e }
          DoExpr sSp e -> Just { sp: sSp, pat: PatWildcard sSp, expr: e }
          DoLet _ _ -> Nothing
        )
        stmts
    lets =
      Array.mapMaybe
        (\s -> case s of
          DoLet _ bs -> Just bs
          _ -> Nothing
        )
        stmts
    bodyWithLets = foldl (\e bs -> ExprLet sp bs e) body lets
  in
    case Array.uncons binds of
      Nothing ->
        Right (ExprApp sp (ExprVar sp mQual "pure") bodyWithLets)
      Just { head: first, tail: rest } ->
        let
          allPats = Array.cons first.pat (map (\b -> b.pat) rest)
          lam = ExprLam sp allPats bodyWithLets
          initExpr = ExprApp sp (ExprApp sp (ExprVar sp mQual "map") lam) first.expr
        in
          Right (foldl (\acc b -> ExprApp b.sp (ExprApp b.sp (ExprVar b.sp mQual "apply") acc) b.expr) initExpr rest)

-- | Shunting-yard operator precedence & associativity resolver.
type PendingOp =
  { span :: SourceSpan
  , op :: String
  , isBacktick :: Boolean
  , backtickMod :: Maybe (Array String)
  , backtickExpr :: Maybe SurfaceExpr
  , prec :: Int
  , assoc :: Associativity
  , targetMod :: Maybe (Array String)
  , targetName :: String
  }

resolveOpChain :: Map String OpInfo -> QOpMap -> SurfaceExpr -> Array OpSegment -> Either String SurfaceExpr
resolveOpChain ops qOps first segs = do
  res <- foldl step (Right { vals: SCons first SNil, opStack: SNil }) segs
  drainAll res.vals res.opStack
  where
  step acc seg = case acc of
    Left err -> Left err
    Right st ->
      if seg.isBacktick then do
        let
          Tuple resolvedMod resolvedName =
            case seg.backtickExpr of
              Nothing | not (isNonOpStart seg.op) ->
                case lookupOp ops qOps seg.modName seg.op of
                  Just info -> Tuple (Just info.targetMod) info.targetName
                  Nothing -> Tuple seg.modName seg.op
              _ -> Tuple seg.modName seg.op
          incoming =
            { span: seg.span
            , op: seg.op
            , isBacktick: true
            , backtickMod: seg.modName
            , backtickExpr: seg.backtickExpr
            , prec: 0
            , assoc: InfixLeft
            , targetMod: resolvedMod
            , targetName: resolvedName
            }
        popped <- popHigher incoming st.vals st.opStack
        Right
          { vals: SCons seg.rhs popped.vals
          , opStack: SCons incoming popped.opStack
          }
      else
        case lookupOp ops qOps seg.modName seg.op of
          Nothing ->
            Left (spanErr seg.span ("unknown operator `" <> seg.op <> "` (missing infix declaration or import)"))
          Just info -> do
            let
              incoming =
                { span: seg.span
                , op: seg.op
                , isBacktick: false
                , backtickMod: Nothing
                , backtickExpr: Nothing
                , prec: info.prec
                , assoc: info.assoc
                , targetMod: Just info.targetMod
                , targetName: info.targetName
                }
            popped <- popHigher incoming st.vals st.opStack
            Right
              { vals: SCons seg.rhs popped.vals
              , opStack: SCons incoming popped.opStack
              }

  popHigher :: PendingOp -> SList SurfaceExpr -> SList PendingOp -> Either String { vals :: SList SurfaceExpr, opStack :: SList PendingOp }
  popHigher inc vals stack = case stack of
    SNil -> Right { vals, opStack: stack }
    SCons top init ->
      if top.isBacktick && not inc.isBacktick then do
        -- PureScript 0.15 CST parses backtick infix tighter than every symbolic operator.
        vals' <- applyTopOp top vals
        popHigher inc vals' init
      else if not top.isBacktick && inc.isBacktick then
        Right { vals, opStack: stack }
      else if top.isBacktick && inc.isBacktick then do
        -- Chained backtick expressions are strictly left-associative.
        vals' <- applyTopOp top vals
        popHigher inc vals' init
      else if top.prec > inc.prec then do
        vals' <- applyTopOp top vals
        popHigher inc vals' init
      else if top.prec == inc.prec then
        case Tuple top.assoc inc.assoc of
          Tuple InfixLeft InfixLeft -> do
            vals' <- applyTopOp top vals
            popHigher inc vals' init
          Tuple InfixRight InfixRight ->
            Right { vals, opStack: stack }
          _ ->
            Left (spanErr inc.span ("ambiguous/non-associative operator precedence between `" <> top.op <> "` and `" <> inc.op <> "`"))
      else
        Right { vals, opStack: stack }

  drainAll :: SList SurfaceExpr -> SList PendingOp -> Either String SurfaceExpr
  drainAll vals stack = case stack of
    SNil -> case vals of
      SCons single SNil -> Right single
      _ -> Left "internal operator resolution error"
    SCons top init -> do
      vals' <- applyTopOp top vals
      drainAll vals' init

  applyTopOp :: PendingOp -> SList SurfaceExpr -> Either String (SList SurfaceExpr)
  applyTopOp top = case _ of
    SCons rhs (SCons lhs rest2) ->
      let
        opVar = case top.backtickExpr of
          Just be -> be
          Nothing ->
            if isUpperStart top.targetName then
              ExprCtor top.span top.targetMod top.targetName
            else
              ExprVar top.span top.targetMod top.targetName
        applied = ExprApp top.span (ExprApp top.span opVar lhs) rhs
      in
        Right (SCons applied rest2)
    SCons _ SNil -> Left (spanErr top.span "missing left operand")
    SNil -> Left (spanErr top.span "missing right operand")

isNonOpStart :: String -> Boolean
isNonOpStart s = case SCU.charAt 0 s of
  Just c ->
    let code = toCharCode c
    in (code >= 97 && code <= 122) || (code >= 65 && code <= 90) || code == 95
  Nothing -> true

isWildcardExpr :: SurfaceExpr -> Boolean
isWildcardExpr = case _ of
  ExprWildcard _ -> true
  _ -> false

hasDirectAppWildcard :: SurfaceExpr -> Boolean
hasDirectAppWildcard = case _ of
  ExprWildcard _ -> true
  ExprApp _ f x -> isWildcardExpr x || hasDirectAppWildcard f
  _ -> false

isUpperStart :: String -> Boolean
isUpperStart s = case SCU.charAt 0 s of
  Just c ->
    let code = toCharCode c
    in code >= 65 && code <= 90
  Nothing -> false

spanErr :: SourceSpan -> String -> String
spanErr sp msg =
  sp.name <> ":" <> show sp.start.line <> ":" <> show sp.start.column <> ": error: " <> msg

unwindWildcardAccess :: SurfaceExpr -> Array String -> Maybe { wsp :: SourceSpan, fields :: Array String }
unwindWildcardAccess expr acc = case expr of
  ExprAccess _ inner field -> unwindWildcardAccess inner (Array.cons field acc)
  ExprWildcard wsp -> Just { wsp, fields: acc }
  _ -> Nothing

unwindAppExpr :: SurfaceExpr -> SList SurfaceExpr -> Tuple SurfaceExpr (Array SurfaceExpr)
unwindAppExpr expr acc = case expr of
  ExprApp _ f x -> unwindAppExpr f (SCons x acc)
  _ -> Tuple expr (slistToArray acc)

traverseEither :: forall e a b. (a -> Either e b) -> Array a -> Either e (Array b)
traverseEither f xs =
  case
    foldl
      (\acc x -> case acc of
        Left err -> Left err
        Right buf -> case f x of
          Left err -> Left err
          Right y -> Right (Pure.pushBuf buf y)
      )
      (Right Pure.emptyBuf)
      xs
  of
    Left err -> Left err
    Right buf -> Right (Pure.finishBuf buf)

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
