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

type TarjanState =
  { index :: Int
  , stack :: Array String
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
      , stack: []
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
      , stack = Array.cons v st0.stack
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

popUntil :: String -> Array String -> Array String -> Tuple (Array String) (Array String)
popUntil target stack acc = case Array.uncons stack of
  Nothing -> Tuple acc []
  Just { head: w, tail: rest } ->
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
freeVarsExprIn :: Maybe ModuleName -> Set String -> SurfaceExpr -> Set String
freeVarsExprIn mSelfMod bound = go bound
  where
  go b = case _ of
    ExprInt _ _ -> Set.empty
    ExprNumber _ _ -> Set.empty
    ExprString _ _ -> Set.empty
    ExprChar _ _ -> Set.empty
    ExprBool _ _ -> Set.empty
    ExprWildcard _ -> Set.empty
    ExprNegate _ e -> Set.insert "negate" (go b e)
    ExprCtor _ _ _ -> Set.empty
    ExprVar _ mMod name ->
      case mMod of
        Nothing ->
          if Set.member name b then Set.empty else Set.singleton name
        Just mn ->
          if mSelfMod == Just mn && not (Set.member name b) then Set.singleton name
          else Set.empty
    ExprArray _ xs ->
      foldl (\acc x -> Set.union acc (go b x)) Set.empty xs
    ExprRecord _ fs ->
      foldl (\acc (Tuple _ e) -> Set.union acc (go b e)) Set.empty fs
    ExprRecordUpdate _ base fs ->
      foldl (\acc (Tuple _ e) -> Set.union acc (go b e)) (go b base) fs
    ExprAccess _ e _ -> go b e
    ExprApp _ f x -> Set.union (go b f) (go b x)
    ExprOpChain _ first segs ->
      foldl
        (\acc s ->
          let
            acc1 = Set.union acc (go b s.rhs)
          in
            case s.backtickExpr of
              Just be -> Set.union acc1 (go b be)
              Nothing -> acc1
        )
        (go b first)
        segs
    ExprLam _ params body ->
      let b' = foldl (\acc p -> Set.union acc (binderVars p)) b params
      in go b' body
    ExprLet _ binds body ->
      let
        b' = foldl (\acc lb -> Set.union acc (letBindingBoundVars lb)) b binds
        fromBinds = foldl (\acc lb -> Set.union acc (freeVarsLetBinding mSelfMod b' lb)) Set.empty binds
      in
        Set.union fromBinds (go b' body)
    ExprDo _ _ stmts ->
      (foldl
        (\st s -> case s of
          DoExpr _ e -> st { free = Set.union st.free (go st.b e) }
          DoBind _ pat e ->
            { free: Set.union st.free (go st.b e)
            , b: Set.union st.b (binderVars pat)
            }
          DoLet _ bs ->
            let
              b' = foldl (\acc lb -> Set.union acc (letBindingBoundVars lb)) st.b bs
              f' = foldl (\acc lb -> Set.union acc (freeVarsLetBinding mSelfMod b' lb)) st.free bs
            in
              { free: f', b: b' }
        )
        { free: Set.empty, b }
        stmts
      ).free
    ExprAdo _ _ stmts body ->
      let
        st =
          foldl
            (\acc s -> case s of
              DoExpr _ e -> acc { free = Set.union acc.free (go acc.b e) }
              DoBind _ pat e ->
                { free: Set.union acc.free (go acc.b e)
                , b: Set.union acc.b (binderVars pat)
                }
              DoLet _ bs ->
                let
                  b' = foldl (\a lb -> Set.union a (letBindingBoundVars lb)) acc.b bs
                  f' = foldl (\a lb -> Set.union a (freeVarsLetBinding mSelfMod b' lb)) acc.free bs
                in
                  { free: f', b: b' }
            )
            { free: Set.empty, b }
            stmts
      in
        Set.union st.free (go st.b body)
    ExprIf _ c t f ->
      Set.union (go b c) (Set.union (go b t) (go b f))
    ExprTyped _ e _ -> go b e
    ExprTypeApp _ e _ -> go b e
    ExprCase _ scs branches ->
      let
        fromScs = foldl (\acc s -> Set.union acc (go b s)) Set.empty scs
        fromBranches =
          foldl
            (\acc br ->
              let
                b' = foldl (\s p -> Set.union s (binderVars p)) b br.binders
                fromGuards = foldl (\s (Tuple g e) -> Set.union s (Set.union (go b' g) (go b' e))) Set.empty br.guards
                fromBody = case br.body of
                  Nothing -> Set.empty
                  Just e -> go b' e
              in
                Set.union acc (Set.union fromGuards fromBody)
            )
            Set.empty
            branches
      in
        Set.union fromScs fromBranches

letBindingBoundVars :: LetBinding -> Set String
letBindingBoundVars = case _ of
  LetVal lb -> Set.singleton lb.name
  LetPat _ pat _ -> binderVars pat

freeVarsLetBinding :: Maybe ModuleName -> Set String -> LetBinding -> Set String
freeVarsLetBinding mSelfMod bound = case _ of
  LetVal lb ->
    let b' = foldl (\acc p -> Set.union acc (binderVars p)) bound lb.params
    in freeVarsExprIn mSelfMod b' lb.value
  LetPat _ _ val ->
    freeVarsExprIn mSelfMod bound val

binderVars :: SurfaceBinder -> Set String
binderVars = case _ of
  PatWildcard _ -> Set.empty
  PatVar _ name -> Set.singleton name
  PatInt _ _ -> Set.empty
  PatNumber _ _ -> Set.empty
  PatString _ _ -> Set.empty
  PatChar _ _ -> Set.empty
  PatBool _ _ -> Set.empty
  PatCtor _ _ _ args -> foldl (\acc a -> Set.union acc (binderVars a)) Set.empty args
  PatNamed _ name inner -> Set.insert name (binderVars inner)
  PatArray _ elems -> foldl (\acc a -> Set.union acc (binderVars a)) Set.empty elems
  PatRecord _ fields -> foldl (\acc (Tuple _ a) -> Set.union acc (binderVars a)) Set.empty fields
  PatOpChain _ first segs -> foldl (\acc s -> Set.union acc (binderVars s.rhs)) (binderVars first) segs
  PatTyped _ inner _ -> binderVars inner
