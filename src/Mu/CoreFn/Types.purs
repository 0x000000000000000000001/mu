module Mu.CoreFn.Types
  ( SourcePos
  , SourceSpan
  , ModuleName
  , Qualified(..)
  , CoreFnType(..)
  , ConstructorType(..)
  , Meta(..)
  , BindingUsage
  , VariableUse
  , UsageInfo
  , Ann
  , Literal(..)
  , Expr(..)
  , Bind(..)
  , Binder(..)
  , CaseAlternative(..)
  , DataConstructor
  , DataDecl
  , ClassDecl
  , Comment(..)
  , Module
  , emptySpan
  , emptyAnn
  , typedAnn
  , NewtypeCFInfo
  , cfAvoidCapture
  , cfAnyFreeIn
  , unwrapCoreFnType
  , unwrapNewtypesInModule
  , unwrapNewtypesInModuleWith
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Mu.Pure (PtrMemo, ptrMemoApply, purePtrMemo)

type SourcePos =
  { line :: Int
  , column :: Int
  }

type SourceSpan =
  { name :: String
  , start :: SourcePos
  , end :: SourcePos
  }

type ModuleName = Array String

data Qualified a = Qualified (Maybe ModuleName) a

derive instance Eq a => Eq (Qualified a)
derive instance Ord a => Ord (Qualified a)

-- | Exact mirror of `Language.PureScript.CoreFn.Ann.CoreFnType` (TAST v1/v2/v3).
data CoreFnType
  = CFInt
  | CFNumber
  | CFString
  | CFBoolean
  | CFChar
  | CFUnit
  | CFAny
  | CFTypeLevelString String
  | CFArray CoreFnType
  | CFTypeVar String
  | CFAdt (Array String) (Array CoreFnType)
  | CFTypeApp CoreFnType (Array CoreFnType)
  | CFFunc (Array CoreFnType) CoreFnType
  | CFRow (Array (Tuple String CoreFnType)) (Maybe CoreFnType)
  | CFRecord CoreFnType
  | CFForAll (Array String) CoreFnType
  | CFTypeLam (Array String) CoreFnType
  | CFConstrainedType (Array (Tuple (Array String) (Array CoreFnType))) CoreFnType

derive instance Eq CoreFnType
derive instance Ord CoreFnType

data ConstructorType
  = ProductType
  | SumType

derive instance Eq ConstructorType
derive instance Ord ConstructorType

data Meta
  = IsConstructor ConstructorType (Array String)
  | IsNewtype
  | IsTypeClassConstructor
  | IsForeign
  | IsWhere
  | IsSyntheticApp

derive instance Eq Meta
derive instance Ord Meta

type BindingUsage =
  { bindingId :: Int
  , maxUses :: Maybe Int
  , hasEscapingUseContext :: Maybe Boolean
  }

type VariableUse =
  { bindingId :: Int
  , lastLocalUse :: Boolean
  }

type UsageInfo =
  { bindingUsage :: Maybe BindingUsage
  , variableUse :: Maybe VariableUse
  }

type Ann =
  { sourceSpan :: SourceSpan
  , typ :: Maybe CoreFnType
  , meta :: Maybe Meta
  , usage :: Maybe UsageInfo
  }

data Literal a
  = IntLiteral Int
  | NumberLiteral Number
  | StringLiteral String
  | CharLiteral Char
  | BooleanLiteral Boolean
  | ArrayLiteral (Array a)
  | ObjectLiteral (Array (Tuple String a))

data Expr
  = Var Ann (Qualified String)
  | Literal Ann (Literal Expr)
  | Constructor Ann String String (Array String)
  | Accessor Ann String Expr
  | ObjectUpdate Ann Expr (Maybe (Array String)) (Array (Tuple String Expr))
  | Abs Ann String Expr
  | App Ann Expr Expr
  | TypeApp Ann Expr CoreFnType
  | Case Ann (Array Expr) (Array CaseAlternative)
  | Let Ann (Array Bind) Expr

data Bind
  = NonRec Ann String Expr
  | Rec (Array { ann :: Ann, ident :: String, expr :: Expr })

data Binder
  = NullBinder Ann
  | LiteralBinder Ann (Literal Binder)
  | VarBinder Ann String
  | ConstructorBinder Ann (Qualified String) (Qualified String) (Array Binder)
  | NamedBinder Ann String Binder

data CaseAlternative = CaseAlternative
  (Array Binder)
  (Either (Array (Tuple Expr Expr)) Expr)

type DataConstructor =
  { name :: String
  , fields :: Array CoreFnType
  }

type DataDecl =
  { name :: String
  , typeVars :: Array String
  , constructors :: Array DataConstructor
  }

type ClassDecl =
  { name :: String
  , typeVars :: Array String
  , superclasses :: Array (Tuple (Array String) (Array CoreFnType))
  , methods :: Array (Tuple String CoreFnType)
  }

data Comment
  = LineComment String
  | BlockComment String

derive instance eqComment :: Eq Comment

type Module =
  { sourceSpan :: SourceSpan
  , moduleName :: ModuleName
  , modulePath :: String
  , imports :: Array (Tuple Ann ModuleName)
  , exports :: Array String
  , reExports :: Array (Tuple ModuleName (Array String))
  , foreigns :: Array (Tuple Ann String)
  , decls :: Array Bind
  , dataDecls :: Array DataDecl
  , classDecls :: Array ClassDecl
  , comments :: Array Comment
  , builtWith :: String
  }

emptySpan :: SourceSpan
emptySpan =
  { name: ""
  , start: { line: 0, column: 0 }
  , end: { line: 0, column: 0 }
  }

emptyAnn :: SourceSpan -> Ann
emptyAnn sourceSpan =
  { sourceSpan
  , typ: Nothing
  , meta: Nothing
  , usage: Nothing
  }

typedAnn :: SourceSpan -> CoreFnType -> Maybe Meta -> Ann
typedAnn sourceSpan ty meta =
  { sourceSpan
  , typ: Just ty
  , meta
  , usage: Nothing
  }

type NewtypeCFInfo =
  { fqn :: Array String
  , typeVars :: Array String
  , body :: CoreFnType
  }

cfAnyFreeIn :: Array String -> CoreFnType -> Boolean
cfAnyFreeIn targets
  | Array.null targets = \_ -> false
  | otherwise = go
  where
  go = case _ of
    CFTypeVar v -> Array.elem v targets
    CFArray t -> go t
    CFAdt _ args -> Array.any go args
    CFTypeApp c args -> go c || Array.any go args
    CFFunc args ret -> Array.any go args || go ret
    CFRecord r -> go r
    CFRow fs mTail ->
      Array.any (\(Tuple _ v) -> go v) fs || case mTail of
        Nothing -> false
        Just t -> go t
    CFForAll vs b ->
      let rem = Array.filter (\v -> not (Array.elem v vs)) targets
      in not (Array.null rem) && cfAnyFreeIn rem b
    CFTypeLam vs b ->
      let rem = Array.filter (\v -> not (Array.elem v vs)) targets
      in not (Array.null rem) && cfAnyFreeIn rem b
    CFConstrainedType cs b ->
      Array.any (\(Tuple _ as) -> Array.any go as) cs || go b
    _ -> false

cfAllVars :: CoreFnType -> Set String
cfAllVars = go Set.empty
  where
  go acc = case _ of
    CFTypeVar v -> Set.insert v acc
    CFArray t -> go acc t
    CFAdt _ args -> foldl go acc args
    CFTypeApp c args -> foldl go (go acc c) args
    CFFunc args ret -> go (foldl go acc args) ret
    CFRecord r -> go acc r
    CFRow fs mTail ->
      let acc1 = foldl (\s (Tuple _ v) -> go s v) acc fs
      in case mTail of
        Nothing -> acc1
        Just t -> go acc1 t
    CFForAll vs b -> go (foldl (\s v -> Set.insert v s) acc vs) b
    CFTypeLam vs b -> go (foldl (\s v -> Set.insert v s) acc vs) b
    CFConstrainedType cs b ->
      go (foldl (\s (Tuple _ as) -> foldl go s as) acc cs) b
    _ -> acc

-- | Alpha-rename any binder in `vars` that appears free in `argVals` so
-- | substituting `sub` into `body` under `vars` never captures free variables.
cfAvoidCapture
  :: Array String
  -> Array CoreFnType
  -> CoreFnType
  -> Map String CoreFnType
  -> { vars :: Array String, sub :: Map String CoreFnType }
cfAvoidCapture vars argVals body sub
  | Array.null vars || Array.null argVals = { vars, sub }
  | not (Array.any (cfAnyFreeIn vars) argVals) = { vars, sub }
  | otherwise =
      let
        used0 = foldl (\s t -> Set.union s (cfAllVars t)) (Set.union (Set.fromFoldable vars) (cfAllVars body)) argVals
        step st v =
          if Array.any (cfAnyFreeIn [ v ]) argVals then
            let fresh = freshVar st.used v 0
            in
              { vars: Array.snoc st.vars fresh
              , sub: Map.insert v (CFTypeVar fresh) st.sub
              , used: Set.insert fresh st.used
              }
          else
            st { vars = Array.snoc st.vars v }
        res = foldl step { vars: [], sub, used: used0 } vars
      in
        { vars: res.vars, sub: res.sub }
  where
  freshVar used base idx =
    let cand = base <> "$lam" <> show idx
    in if Set.member cand used then freshVar used base (idx + 1) else cand

-- | Unwrap newtypes inside a single `CoreFnType` using a pre-indexed `ntByLast` map.
-- | Used to pre-expand newtype bodies once when registering them in `GlobalEnv`.
unwrapCoreFnType :: Map String (Array NewtypeCFInfo) -> Array (Array String) -> CoreFnType -> CoreFnType
unwrapCoreFnType ntByLast initVisited ty =
  if Map.size ntByLast == 0 then ty
  else go (map (\fqn -> { fqn, argSize: 0 }) initVisited) ty
  where
  lookupNt :: Array String -> Maybe NewtypeCFInfo
  lookupNt fqn = case Array.last fqn of
    Nothing -> Nothing
    Just lastName ->
      if lastName == "EffectFnAff" && fqn == [ "Effect", "Aff", "Compat", "EffectFnAff" ] then
        Nothing
      else case Map.lookup lastName ntByLast of
        Nothing -> Nothing
        Just arr ->
          case arr of
            [ single ] -> if single.fqn == fqn then Just single else Nothing
            _ -> Array.find (\nt -> nt.fqn == fqn) arr

  mkCFFunc' :: Array CoreFnType -> CoreFnType -> CoreFnType
  mkCFFunc' args ret = case ret of
    CFFunc more ret2 -> CFFunc (args <> more) ret2
    _ -> CFFunc args ret

  typeSize' :: CoreFnType -> Int
  typeSize' = case _ of
    CFAdt _ args -> 1 + foldl (\acc a -> acc + typeSize' a) 0 args
    CFArray t -> 1 + typeSize' t
    CFTypeApp c args -> 1 + typeSize' c + foldl (\acc a -> acc + typeSize' a) 0 args
    CFFunc args ret -> 1 + foldl (\acc a -> acc + typeSize' a) 0 args + typeSize' ret
    CFRecord r -> 1 + typeSize' r
    CFRow fs mTail ->
      1 + foldl (\acc (Tuple _ v) -> acc + typeSize' v) 0 fs
        + case mTail of
            Just t -> typeSize' t
            Nothing -> 0
    CFForAll _ b -> 1 + typeSize' b
    CFTypeLam _ b -> 1 + typeSize' b
    CFConstrainedType cs b ->
      1 + foldl (\acc (Tuple _ as) -> acc + foldl (\s a -> s + typeSize' a) 0 as) 0 cs + typeSize' b
    _ -> 1

  argsSize' :: Array CoreFnType -> Int
  argsSize' = foldl (\acc a -> acc + typeSize' a) 0

  isRecExp' :: Array { fqn :: Array String, argSize :: Int } -> Array String -> Int -> Boolean
  isRecExp' visited fqn sz =
    Array.any (\v -> v.fqn == fqn && sz >= v.argSize) visited

  substRaw' :: Map String CoreFnType -> CoreFnType -> CoreFnType
  substRaw' sub = goSub
    where
    goSub = case _ of
      CFTypeVar v -> case Map.lookup v sub of
        Just t -> t
        Nothing -> CFTypeVar v
      CFAdt fqn args -> CFAdt fqn (map goSub args)
      CFArray t -> CFArray (goSub t)
      CFTypeApp c args -> CFTypeApp (goSub c) (map goSub args)
      CFFunc args ret -> mkCFFunc' (map goSub args) (goSub ret)
      CFRecord r -> CFRecord (goSub r)
      CFRow fs mTail ->
        let fs' = map (\(Tuple k v) -> Tuple k (goSub v)) fs
        in case map goSub mTail of
          Just (CFRow more deep) -> CFRow (fs' <> more) deep
          other -> CFRow fs' other
      CFForAll vs b ->
        let sub' = foldl (\acc v -> Map.delete v acc) sub vs
        in
          if Map.size sub' == 0 then CFForAll vs b
          else
            let avoided = cfAvoidCapture vs (Array.fromFoldable (Map.values sub')) b sub'
            in CFForAll avoided.vars (substRaw' avoided.sub b)
      CFTypeLam vs b ->
        let sub' = foldl (\acc v -> Map.delete v acc) sub vs
        in
          if Map.size sub' == 0 then CFTypeLam vs b
          else
            let avoided = cfAvoidCapture vs (Array.fromFoldable (Map.values sub')) b sub'
            in CFTypeLam avoided.vars (substRaw' avoided.sub b)
      CFConstrainedType cs b ->
        CFConstrainedType (map (\(Tuple q as) -> Tuple q (map goSub as)) cs) (goSub b)
      other -> other

  expand :: Array { fqn :: Array String, argSize :: Int } -> Array String -> Array CoreFnType -> CoreFnType
  expand visited fqn rawArgs =
    let sz = argsSize' rawArgs
    in
      if not (Array.null visited) && isRecExp' visited fqn sz then
        CFAdt fqn (map (go visited) rawArgs)
      else case lookupNt fqn of
        Just nt ->
          let
            visited' = Array.cons { fqn, argSize: sz } visited
            nVars = Array.length nt.typeVars
            nArgs = Array.length rawArgs
          in
            if nArgs == 0 then
              if nVars == 0 then go visited' nt.body
              else CFTypeLam nt.typeVars (go visited' nt.body)
            else if nVars == 0 then
              go visited' (CFTypeApp nt.body rawArgs)
            else if nArgs < nVars then
              let
                boundVars = Array.take nArgs nt.typeVars
                remVars = Array.drop nArgs nt.typeVars
                sub0 = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip boundVars rawArgs)
                avoided = cfAvoidCapture remVars rawArgs nt.body sub0
                substituted = substRaw' avoided.sub nt.body
              in
                CFTypeLam avoided.vars (go visited' substituted)
            else
              let
                sub = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip nt.typeVars (Array.take nVars rawArgs))
                remArgs = Array.drop nVars rawArgs
                substituted = substRaw' sub nt.body
                combined = if Array.null remArgs then substituted else CFTypeApp substituted remArgs
              in
                go visited' combined
        Nothing ->
          CFAdt fqn (map (go visited) rawArgs)

  applyLam' :: Array { fqn :: Array String, argSize :: Int } -> Array String -> CoreFnType -> Array CoreFnType -> CoreFnType
  applyLam' visited vars body extra =
    let
      nVars = Array.length vars
      nArgs = Array.length extra
    in
      if nArgs == 0 then CFTypeLam vars body
      else if nArgs < nVars then
        let
          boundVars = Array.take nArgs vars
          remVars = Array.drop nArgs vars
          sub0 = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip boundVars extra)
          avoided = cfAvoidCapture remVars extra body sub0
        in
          CFTypeLam avoided.vars (go visited (substRaw' avoided.sub body))
      else
        let
          sub = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip vars (Array.take nVars extra))
          remArgs = Array.drop nVars extra
          substituted = substRaw' sub body
          combined = if Array.null remArgs then substituted else CFTypeApp substituted remArgs
        in
          go visited combined

  flattenCFApp' :: CoreFnType -> Array CoreFnType -> Tuple CoreFnType (Array CoreFnType)
  flattenCFApp' c extra = case c of
    CFTypeApp inner more -> flattenCFApp' inner (more <> extra)
    CFAdt fqn prev -> Tuple (CFAdt fqn (prev <> extra)) []
    _ -> Tuple c extra

  go :: Array { fqn :: Array String, argSize :: Int } -> CoreFnType -> CoreFnType
  go visited = case _ of
    CFAdt fqn args -> expand visited fqn args
    CFArray t -> CFArray (go visited t)
    CFTypeApp c args ->
      case flattenCFApp' c args of
        Tuple (CFAdt [ "Prim", "Array" ] [ e ]) [] -> CFArray (go visited e)
        Tuple (CFAdt [ "Prim", "Function" ] [ a, b ]) [] -> mkCFFunc' [ go visited a ] (go visited b)
        Tuple (CFAdt [ "Prim", "Record" ] [ r ]) [] -> CFRecord (go visited r)
        Tuple (CFAdt fqn allArgs) [] -> expand visited fqn allArgs
        Tuple h allArgs ->
          let h' = go visited h
          in case h' of
            CFAdt [ "Prim", "Array" ] prev ->
              case prev <> allArgs of
                [ e ] -> CFArray (go visited e)
                xs -> CFAdt [ "Prim", "Array" ] (map (go visited) xs)
            CFAdt [ "Prim", "Function" ] prev ->
              case prev <> allArgs of
                [ a, b ] -> mkCFFunc' [ go visited a ] (go visited b)
                xs -> CFAdt [ "Prim", "Function" ] (map (go visited) xs)
            CFAdt [ "Prim", "Record" ] prev ->
              case prev <> allArgs of
                [ r ] -> CFRecord (go visited r)
                xs -> CFAdt [ "Prim", "Record" ] (map (go visited) xs)
            CFAdt fqn' prev -> expand visited fqn' (prev <> allArgs)
            CFTypeLam vars body -> applyLam' visited vars body (map (go visited) allArgs)
            CFTypeApp h2 prev -> CFTypeApp h2 (prev <> map (go visited) allArgs)
            _ -> CFTypeApp h' (map (go visited) allArgs)
    CFFunc args ret -> mkCFFunc' (map (go visited) args) (go visited ret)
    CFRecord r -> CFRecord (go visited r)
    CFRow fs mTail ->
      let fs' = map (\(Tuple k v) -> Tuple k (go visited v)) fs
      in case map (go visited) mTail of
        Just (CFRow more deep) -> CFRow (fs' <> more) deep
        other -> CFRow fs' other
    CFForAll vs b -> CFForAll vs (go visited b)
    CFTypeLam vs b -> CFTypeLam vs (go visited b)
    CFConstrainedType cs b ->
      CFConstrainedType (map (\(Tuple q as) -> Tuple q (map (go visited) as)) cs) (go visited b)
    other -> other

-- | Unwrap newtypes inside all emitted `CoreFnType` annotations (`decls`, `dataDecls`,
-- | `classDecls`, `foreigns`), matching Haskell `purs`'s `simplifyType` TAST contract
-- | (preserving `Effect.Aff.Compat.EffectFnAff` and terminating on recursive newtypes).
-- | Expects `ntByLast` entries whose `body` is already pre-unwrapped in topological order.
unwrapNewtypesInModule :: Map String (Array NewtypeCFInfo) -> Module -> Module
unwrapNewtypesInModule = unwrapNewtypesInModuleWith (\_ -> purePtrMemo)

unwrapNewtypesInModuleWith :: (Int -> PtrMemo) -> Map String (Array NewtypeCFInfo) -> Module -> Module
unwrapNewtypesInModuleWith mkMemo ntByLast mod =
  if Map.size ntByLast == 0 then mod
  else
    mod
      { foreigns = map (\(Tuple a n) -> Tuple (uAnn a) n) mod.foreigns
      , decls = map uBind mod.decls
      , dataDecls = map uDataDecl mod.dataDecls
      , classDecls = map uClassDecl mod.classDecls
      }
  where
  lookupNt :: Array String -> Maybe NewtypeCFInfo
  lookupNt fqn = case Array.last fqn of
    Nothing -> Nothing
    Just lastName ->
      if lastName == "EffectFnAff" && fqn == [ "Effect", "Aff", "Compat", "EffectFnAff" ] then
        Nothing
      else case Map.lookup lastName ntByLast of
        Nothing -> Nothing
        Just arr ->
          case arr of
            [ single ] -> if single.fqn == fqn then Just single else Nothing
            _ -> Array.find (\nt -> nt.fqn == fqn) arr

  memo :: PtrMemo
  memo = mkMemo 512

  uTy :: CoreFnType -> CoreFnType
  uTy t = case t of
    CFInt -> t
    CFNumber -> t
    CFString -> t
    CFBoolean -> t
    CFChar -> t
    CFUnit -> t
    CFAny -> t
    CFTypeVar _ -> t
    CFTypeLevelString _ -> t
    _ -> ptrMemoApply memo goTop t

  flattenCFApp :: CoreFnType -> Array CoreFnType -> Tuple CoreFnType (Array CoreFnType)
  flattenCFApp c extra = case c of
    CFTypeApp inner more -> flattenCFApp inner (more <> extra)
    CFAdt fqn prev -> Tuple (CFAdt fqn (prev <> extra)) []
    _ -> Tuple c extra

  goTop :: CoreFnType -> CoreFnType
  goTop = case _ of
    CFAdt fqn args ->
      case lookupNt fqn of
        Nothing -> CFAdt fqn (map uTy args)
        Just _ -> expandAdt [] fqn (map uNtArg args)
    CFArray t -> CFArray (uTy t)
    CFTypeApp c args ->
      case flattenCFApp c args of
        Tuple (CFAdt [ "Prim", "Array" ] [ e ]) [] -> CFArray (uTy e)
        Tuple (CFAdt [ "Prim", "Function" ] [ a, b ]) [] -> mkCFFunc [ uTy a ] (uTy b)
        Tuple (CFAdt [ "Prim", "Record" ] [ r ]) [] -> CFRecord (uTy r)
        Tuple (CFAdt fqn allArgs) [] ->
          case lookupNt fqn of
            Nothing -> CFAdt fqn (map uTy allArgs)
            Just _ -> expandAdt [] fqn (map uNtArg allArgs)
        Tuple h allArgs -> applyExtraCF [] (uNtArg h) (map uNtArg allArgs)
    CFFunc args ret -> mkCFFunc (map uTy args) (uTy ret)
    CFRecord r -> CFRecord (uTy r)
    CFRow fs mTail ->
      let fs' = map (\(Tuple k v) -> Tuple k (uTy v)) fs
      in case map uTy mTail of
        Just (CFRow more deep) -> CFRow (fs' <> more) deep
        other -> CFRow fs' other
    CFForAll vs b -> CFForAll vs (uTy b)
    CFTypeLam vs b -> CFTypeLam vs (uTy b)
    CFConstrainedType cs b ->
      CFConstrainedType (map (\(Tuple q as) -> Tuple q (map uTy as)) cs) (uTy b)
    other -> other

  uAnn :: Ann -> Ann
  uAnn a = case a.typ of
    Nothing -> a
    Just t -> a { typ = Just (uTy t) }

  uDataDecl :: DataDecl -> DataDecl
  uDataDecl d =
    d { constructors = map (\c -> c { fields = map uTy c.fields }) d.constructors }

  uClassDecl :: ClassDecl -> ClassDecl
  uClassDecl c =
    c
      { superclasses = map (\(Tuple fqn args) -> Tuple fqn (map uTy args)) c.superclasses
      , methods = map (\(Tuple n t) -> Tuple n (uTy t)) c.methods
      }

  uBind :: Bind -> Bind
  uBind = case _ of
    NonRec a id e -> NonRec (uAnn a) id (uExpr e)
    Rec bs -> Rec (map (\b -> b { ann = uAnn b.ann, expr = uExpr b.expr }) bs)

  uExpr :: Expr -> Expr
  uExpr = case _ of
    Literal a lit -> Literal (uAnn a) (uLit uExpr lit)
    Constructor a tn cn fs -> Constructor (uAnn a) tn cn fs
    Accessor a f e -> Accessor (uAnn a) f (uExpr e)
    ObjectUpdate a e cp upds -> ObjectUpdate (uAnn a) (uExpr e) cp (map (\(Tuple k v) -> Tuple k (uExpr v)) upds)
    Abs a p b -> Abs (uAnn a) p (uExpr b)
    App a f x -> App (uAnn a) (uExpr f) (uExpr x)
    TypeApp a e t -> TypeApp (uAnn a) (uExpr e) (uTy t)
    Var a q -> Var (uAnn a) q
    Case a scs alts -> Case (uAnn a) (map uExpr scs) (map uAlt alts)
    Let a bs b -> Let (uAnn a) (map uBind bs) (uExpr b)

  uAlt :: CaseAlternative -> CaseAlternative
  uAlt (CaseAlternative bs res) =
    CaseAlternative (map uBinder bs)
      (case res of
        Right e -> Right (uExpr e)
        Left gs -> Left (map (\(Tuple g e) -> Tuple (uExpr g) (uExpr e)) gs)
      )

  uBinder :: Binder -> Binder
  uBinder = case _ of
    NullBinder a -> NullBinder (uAnn a)
    VarBinder a id -> VarBinder (uAnn a) id
    LiteralBinder a lit -> LiteralBinder (uAnn a) (uLit uBinder lit)
    ConstructorBinder a tn cn bs -> ConstructorBinder (uAnn a) tn cn (map uBinder bs)
    NamedBinder a id b -> NamedBinder (uAnn a) id (uBinder b)

  uLit :: forall a. (a -> a) -> Literal a -> Literal a
  uLit f = case _ of
    ArrayLiteral xs -> ArrayLiteral (map f xs)
    ObjectLiteral kvs -> ObjectLiteral (map (\(Tuple k v) -> Tuple k (f v)) kvs)
    other -> other

  mkCFFunc :: Array CoreFnType -> CoreFnType -> CoreFnType
  mkCFFunc args ret = case ret of
    CFFunc more ret2 -> CFFunc (args <> more) ret2
    _ -> CFFunc args ret

  typeSize :: CoreFnType -> Int
  typeSize = case _ of
    CFAdt _ args -> 1 + foldl (\acc a -> acc + typeSize a) 0 args
    CFArray t -> 1 + typeSize t
    CFTypeApp c args -> 1 + typeSize c + foldl (\acc a -> acc + typeSize a) 0 args
    CFFunc args ret -> 1 + foldl (\acc a -> acc + typeSize a) 0 args + typeSize ret
    CFRecord r -> 1 + typeSize r
    CFRow fs mTail ->
      1 + foldl (\acc (Tuple _ v) -> acc + typeSize v) 0 fs
        + case mTail of
            Just t -> typeSize t
            Nothing -> 0
    CFForAll _ b -> 1 + typeSize b
    CFTypeLam _ b -> 1 + typeSize b
    CFConstrainedType cs b ->
      1 + foldl (\acc (Tuple _ as) -> acc + foldl (\s a -> s + typeSize a) 0 as) 0 cs + typeSize b
    _ -> 1

  argsSize :: Array CoreFnType -> Int
  argsSize = foldl (\acc a -> acc + typeSize a) 0

  isRecExp :: Array { fqn :: Array String, args :: Array CoreFnType } -> Array String -> Array CoreFnType -> Boolean
  isRecExp visited fqn rawArgs =
    Array.any (\v -> v.fqn == fqn && argsSize rawArgs >= argsSize v.args) visited

  isPartialNtCF :: CoreFnType -> Boolean
  isPartialNtCF = case _ of
    CFAdt fqn args -> case lookupNt fqn of
      Just nt -> Array.length args < Array.length nt.typeVars
      Nothing -> false
    _ -> false

  uNtArg :: CoreFnType -> CoreFnType
  uNtArg t = case t of
    CFAdt fqn args ->
      case lookupNt fqn of
        Just nt | Array.length args < Array.length nt.typeVars ->
          CFAdt fqn (map uNtArg args)
        _ -> uTy t
    CFTypeApp c args ->
      case flattenCFApp c args of
        Tuple (CFAdt fqn allArgs) [] ->
          case lookupNt fqn of
            Just nt | Array.length allArgs < Array.length nt.typeVars ->
              CFAdt fqn (map uNtArg allArgs)
            _ -> uTy t
        _ -> uTy t
    _ -> uTy t

  finalizeNtArg :: Array { fqn :: Array String, args :: Array CoreFnType } -> CoreFnType -> CoreFnType
  finalizeNtArg visited t = case t of
    CFAdt fqn args | isPartialNtCF t -> expandAdt visited fqn args
    _ -> t

  applyExtraCF :: Array { fqn :: Array String, args :: Array CoreFnType } -> CoreFnType -> Array CoreFnType -> CoreFnType
  applyExtraCF visited base extra =
    if Array.null extra then base
    else case base of
      CFAdt fqn args ->
        let allArgs = args <> extra
        in
          if fqn == [ "Prim", "Array" ] then
            case allArgs of
              [ e ] -> CFArray (finalizeNtArg visited e)
              _ -> CFAdt fqn (map (finalizeNtArg visited) allArgs)
          else if fqn == [ "Prim", "Function" ] then
            case allArgs of
              [ a, b ] -> mkCFFunc [ finalizeNtArg visited a ] (finalizeNtArg visited b)
              _ -> CFAdt fqn (map (finalizeNtArg visited) allArgs)
          else if fqn == [ "Prim", "Record" ] then
            case allArgs of
              [ r ] -> CFRecord (finalizeNtArg visited r)
              _ -> CFAdt fqn (map (finalizeNtArg visited) allArgs)
          else
            expandAdt visited fqn allArgs
      CFTypeLam vars body ->
        let
          nVars = Array.length vars
          nExtra = Array.length extra
        in
          if nExtra < nVars then
            let
              boundVars = Array.take nExtra vars
              remVars = Array.drop nExtra vars
              sub0 = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip boundVars extra)
              avoided = cfAvoidCapture remVars extra body sub0
            in
              CFTypeLam avoided.vars (substBody visited avoided.sub body)
          else
            let
              sub = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip vars (Array.take nVars extra))
              remExtra = Array.drop nVars extra
              unwrapped = substBody visited sub body
            in
              applyExtraCF visited unwrapped remExtra
      CFTypeApp h args -> CFTypeApp h (args <> map (finalizeNtArg visited) extra)
      other -> CFTypeApp other (map (finalizeNtArg visited) extra)

  expandAdt :: Array { fqn :: Array String, args :: Array CoreFnType } -> Array String -> Array CoreFnType -> CoreFnType
  expandAdt visited fqn args' =
    if not (Array.null visited) && isRecExp visited fqn args' then
      CFAdt fqn (map (finalizeNtArg visited) args')
    else case lookupNt fqn of
      Just nt ->
        let
          visited' = Array.cons { fqn, args: args' } visited
          nVars = Array.length nt.typeVars
          nArgs = Array.length args'
        in
          if nArgs == 0 then
            if nVars == 0 then nt.body
            else CFTypeLam nt.typeVars nt.body
          else if nVars == 0 then
            applyExtraCF visited' nt.body args'
          else if nArgs < nVars then
            let
              boundVars = Array.take nArgs nt.typeVars
              remVars = Array.drop nArgs nt.typeVars
              sub0 = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip boundVars args')
              avoided = cfAvoidCapture remVars args' nt.body sub0
            in
              CFTypeLam avoided.vars (substBody visited' avoided.sub nt.body)
          else
            let
              sub = foldl (\m (Tuple v t) -> Map.insert v t m) Map.empty (Array.zip nt.typeVars (Array.take nVars args'))
              remArgs = Array.drop nVars args'
              unwrapped = substBody visited' sub nt.body
            in
              applyExtraCF visited' unwrapped remArgs
      Nothing ->
        CFAdt fqn (map (finalizeNtArg visited) args')

  substBodyHead :: Array { fqn :: Array String, args :: Array CoreFnType } -> Map String CoreFnType -> CoreFnType -> CoreFnType
  substBodyHead visited sub = case _ of
    CFTypeVar v -> case Map.lookup v sub of
      Just t -> t
      Nothing -> CFTypeVar v
    other -> substBody visited sub other

  substBody :: Array { fqn :: Array String, args :: Array CoreFnType } -> Map String CoreFnType -> CoreFnType -> CoreFnType
  substBody visited sub = goSub
    where
    goSub = case _ of
      CFTypeVar v -> case Map.lookup v sub of
        Just t -> finalizeNtArg visited t
        Nothing -> CFTypeVar v
      CFAdt fqn args -> expandAdt visited fqn (map (substBodyHead visited sub) args)
      CFArray t -> CFArray (goSub t)
      CFTypeApp c args ->
        case flattenCFApp c args of
          Tuple (CFAdt fqn allArgs) [] -> expandAdt visited fqn (map (substBodyHead visited sub) allArgs)
          Tuple h allArgs -> applyExtraCF visited (substBodyHead visited sub h) (map (substBodyHead visited sub) allArgs)
      CFFunc args ret -> mkCFFunc (map goSub args) (goSub ret)
      CFRecord r -> CFRecord (goSub r)
      CFRow fs mTail ->
        let fs' = map (\(Tuple k v) -> Tuple k (goSub v)) fs
        in case map goSub mTail of
          Just (CFRow more deep) -> CFRow (fs' <> more) deep
          other -> CFRow fs' other
      CFForAll vs b ->
        let sub' = foldl (\acc v -> Map.delete v acc) sub vs
        in
          if Map.size sub' == 0 then CFForAll vs b
          else
            let avoided = cfAvoidCapture vs (Array.fromFoldable (Map.values sub')) b sub'
            in CFForAll avoided.vars (substBody visited avoided.sub b)
      CFTypeLam vs b ->
        let sub' = foldl (\acc v -> Map.delete v acc) sub vs
        in
          if Map.size sub' == 0 then CFTypeLam vs b
          else
            let avoided = cfAvoidCapture vs (Array.fromFoldable (Map.values sub')) b sub'
            in CFTypeLam avoided.vars (substBody visited avoided.sub b)
      CFConstrainedType cs b ->
        CFConstrainedType (map (\(Tuple q as) -> Tuple q (map goSub as)) cs) (goSub b)
      other -> other
