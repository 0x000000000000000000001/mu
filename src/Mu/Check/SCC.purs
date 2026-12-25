module Mu.Check.SCC
  ( DepNode
  , SCC(..)
  , computeSCCs
  , freeVarsExpr
  , freeVarsExprIn
  ) where

import Prelude

import Data.Array as Array
import Data.Foldable (foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Mu.CoreFn.Types (ModuleName)
import Mu.Syntax.Ast (DoStmt(..), LetBinding(..), SurfaceBinder(..), SurfaceExpr(..))

type DepNode =
  { name :: String
  , deps :: Set String
  }

data SCC
  = Acyclic String
  | Cyclic (Array String)

data StrStack
  = SSNil
  | SSCons String StrStack

type TarjanState =
  { index :: Int
  , stack :: StrStack
  , onStack :: Set String
  , indices :: Map String Int
  , lowlinks :: Map String Int
  , components :: Array SCC
  }

-- | Tarjan's Strongly Connected Components in topological dependency order
-- | (dependencies appear BEFORE their dependents).
computeSCCs :: Array DepNode -> Array SCC
computeSCCs nodes =
  let
    depMap :: Map String (Array String)
    depMap =
      foldl
        (\m n -> Map.insert n.name (Array.fromFoldable n.deps) m)
        Map.empty
        nodes
    nodeSet :: Set String
    nodeSet = foldl (\s n -> Set.insert n.name s) Set.empty nodes
    initState :: TarjanState
    initState =
      { index: 0
      , stack: SSNil
      , onStack: Set.empty
      , indices: Map.empty
      , lowlinks: Map.empty
      , components: []
      }
    finalState =
      foldl
        (\st n ->
          if Map.member n.name st.indices then st
          else strongConnect depMap nodeSet n.name st
        )
        initState
        nodes
  in
    finalState.components

strongConnect :: Map String (Array String) -> Set String -> String -> TarjanState -> TarjanState
strongConnect depMap nodeSet v st0 =
  let
    idx = st0.index
    st1 = st0
      { index = idx + 1
      , stack = SSCons v st0.stack
      , onStack = Set.insert v st0.onStack
      , indices = Map.insert v idx st0.indices
      , lowlinks = Map.insert v idx st0.lowlinks
      }
    neighbors = case Map.lookup v depMap of
      Nothing -> []
      Just ds -> Array.filter (\w -> Set.member w nodeSet) ds
    st2 =
      foldl
        (\st w ->
          case Map.lookup w st.indices of
            Nothing ->
              let
                st' = strongConnect depMap nodeSet w st
                curLowV = lookupOr idx v st'.lowlinks
                lowW = lookupOr idx w st'.lowlinks
              in
                st' { lowlinks = Map.insert v (min curLowV lowW) st'.lowlinks }
            Just idxW ->
              if Set.member w st.onStack then
                let curLowV = lookupOr idx v st.lowlinks
                in st { lowlinks = Map.insert v (min curLowV idxW) st.lowlinks }
              else
                st
        )
        st1
        neighbors
    lowV = lookupOr idx v st2.lowlinks
  in
    if lowV == idx then
      let
        Tuple comp restStack = popUntil v st2.stack []
        onStack' = foldl (\s x -> Set.delete x s) st2.onStack comp
        scc = case comp of
          [ single ] ->
            let
              selfDeps = case Map.lookup single depMap of
                Nothing -> []
                Just ds -> ds
            in
              if Array.elem single selfDeps then Cyclic [ single ]
              else Acyclic single
          many -> Cyclic many
      in
        st2
          { stack = restStack
          , onStack = onStack'
          , components = Array.snoc st2.components scc
          }
    else
      st2

popUntil :: String -> StrStack -> Array String -> Tuple (Array String) StrStack
popUntil target stack acc = case stack of
  SSNil -> Tuple acc SSNil
  SSCons w rest ->
    let acc' = Array.snoc acc w
    in if w == target then Tuple acc' rest else popUntil target rest acc'

lookupOr :: Int -> String -> Map String Int -> Int
lookupOr fallback k m = case Map.lookup k m of
  Nothing -> fallback
  Just v -> v

-- | Collect free unqualified value variable references in an expression (for local `let`/`where` SCCs).
freeVarsExpr :: Set String -> SurfaceExpr -> Set String
freeVarsExpr = freeVarsExprIn Nothing

-- | Collect free value variable references in an expression belonging to `mSelfMod` (or unqualified).
-- | Threads `acc` directly to avoid bottom-up `Set.union` allocations at every AST node.
freeVarsExprIn :: Maybe ModuleName -> Set String -> SurfaceExpr -> Set String
freeVarsExprIn mSelfMod bound = go bound Set.empty
  where
  addFree name acc = if Set.member name acc then acc else Set.insert name acc

  go b acc = case _ of
    ExprInt _ _ -> acc
    ExprNumber _ _ -> acc
    ExprString _ _ -> acc
    ExprChar _ _ -> acc
    ExprBool _ _ -> acc
    ExprWildcard _ -> acc
    ExprNegate _ e -> go b (addFree "negate" acc) e
    ExprCtor _ _ _ -> acc
    ExprVar _ mMod name ->
      case mMod of
        Nothing ->
          if Set.member name b then acc else addFree name acc
        Just mn ->
          if mSelfMod == Just mn && not (Set.member name b) then addFree name acc
          else acc
    ExprArray _ xs ->
      foldl (\a x -> go b a x) acc xs
    ExprRecord _ fs ->
      foldl (\a (Tuple _ e) -> go b a e) acc fs
    ExprRecordUpdate _ base fs ->
      foldl (\a (Tuple _ e) -> go b a e) (go b acc base) fs
    ExprAccess _ e _ -> go b acc e
    ExprApp _ f x -> go b (go b acc f) x
    ExprOpChain _ first segs ->
      foldl
        (\a s ->
          let a1 = go b a s.rhs
          in case s.backtickExpr of
            Just be -> go b a1 be
            Nothing -> a1
        )
        (go b acc first)
        segs
    ExprLam _ params body ->
      let b' = foldl (\s p -> addBinderVars p s) b params
      in go b' acc body
    ExprLet _ binds body ->
      let
        b' = foldl (\s lb -> addLetBindingBoundVars lb s) b binds
        acc1 = foldl (\a lb -> goLetBinding b' a lb) acc binds
      in
        go b' acc1 body
    ExprDo _ _ stmts ->
      (foldl
        (\st s -> case s of
          DoExpr _ e -> st { free = go st.b st.free e }
          DoBind _ pat e ->
            { free: go st.b st.free e
            , b: addBinderVars pat st.b
            }
          DoLet _ bs ->
            let
              b' = foldl (\a lb -> addLetBindingBoundVars lb a) st.b bs
              f' = foldl (\a lb -> goLetBinding b' a lb) st.free bs
            in
              { free: f', b: b' }
        )
        { free: acc, b }
        stmts
      ).free
    ExprAdo _ _ stmts body ->
      let
        st =
          foldl
            (\a s -> case s of
              DoExpr _ e -> a { free = go a.b a.free e }
              DoBind _ pat e ->
                { free: go a.b a.free e
                , b: addBinderVars pat a.b
                }
              DoLet _ bs ->
                let
                  b' = foldl (\bsAcc lb -> addLetBindingBoundVars lb bsAcc) a.b bs
                  f' = foldl (\fAcc lb -> goLetBinding b' fAcc lb) a.free bs
                in
                  { free: f', b: b' }
            )
            { free: acc, b }
            stmts
      in
        go st.b st.free body
    ExprIf _ c t f ->
      go b (go b (go b acc c) t) f
    ExprTyped _ e _ -> go b acc e
    ExprTypeApp _ e _ -> go b acc e
    ExprCase _ scs branches ->
      let
        acc1 = foldl (\a s -> go b a s) acc scs
      in
        foldl
          (\a br ->
            let
              b' = foldl (\s p -> addBinderVars p s) b br.binders
              a1 = foldl (\ga (Tuple g e) -> go b' (go b' ga g) e) a br.guards
            in
              case br.body of
                Nothing -> a1
                Just e -> go b' a1 e
          )
          acc1
          branches

  goLetBinding b acc = case _ of
    LetVal lb ->
      let b' = foldl (\s p -> addBinderVars p s) b lb.params
      in go b' acc lb.value
    LetPat _ _ val ->
      go b acc val

addLetBindingBoundVars :: LetBinding -> Set String -> Set String
addLetBindingBoundVars lb acc = case lb of
  LetVal v -> if Set.member v.name acc then acc else Set.insert v.name acc
  LetPat _ pat _ -> addBinderVars pat acc

addBinderVars :: SurfaceBinder -> Set String -> Set String
addBinderVars pat acc = case pat of
  PatWildcard _ -> acc
  PatVar _ name -> if Set.member name acc then acc else Set.insert name acc
  PatInt _ _ -> acc
  PatNumber _ _ -> acc
  PatString _ _ -> acc
  PatChar _ _ -> acc
  PatBool _ _ -> acc
  PatCtor _ _ _ args -> foldl (\a p -> addBinderVars p a) acc args
  PatNamed _ name inner ->
    let a1 = if Set.member name acc then acc else Set.insert name acc
    in addBinderVars inner a1
  PatArray _ elems -> foldl (\a p -> addBinderVars p a) acc elems
  PatRecord _ fields -> foldl (\a (Tuple _ p) -> addBinderVars p a) acc fields
  PatOpChain _ first segs ->
    foldl (\a s -> addBinderVars s.rhs a) (addBinderVars first acc) segs
  PatTyped _ inner _ -> addBinderVars inner acc
