module Mu.Module.Externs
  ( CachedInsts
  , ManifestEntry
  , encodeInterface
  , encodeInterfaceWith
  , decodeInterface
  , decodeInterfaceWith
  , encodeLocalInsts
  , encodeLocalInstsWith
  , decodeLocalInsts
  , decodeLocalInstsWith
  , encodeManifest
  , encodeManifestWith
  , encodeManifestEntry
  , encodeManifestEntryWith
  , decodeManifest
  , decodeManifestWith
  , formatVersion
  , manifestFormatVersion
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Int as Int
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Mu.CoreFn.Types (ConstructorType(..), Meta(..), ModuleName, Qualified(..))
import Mu.Pure (MuPerfOps, purePerfOps)
import Mu.Module.Interface (ClassFunDep, ClassInfo, CtorInfo, InstanceInfo, ModuleInterface, NewtypeInfo, OpInfo, TypeSynInfo, VarBinding)
import Mu.Syntax.Ast (Associativity(..))
import Mu.Type.Types (Scheme, Ty(..), TyConstraint)

formatVersion :: String
formatVersion = "mu-externs-v4"

-- | Manifest header version written by host `packCommit` implementations across backends.
-- | Kept at `mu-externs-v3` since `ManifestEntry` is unchanged; `Driver` probes the pack
-- | payload's `formatVersion` header to cleanly cold-rebuild stale `mu-externs-v3` packs.
manifestFormatVersion :: String
manifestFormatVersion = "mu-externs-v3"

type CachedInsts =
  { localClasses :: Array ClassInfo
  , localInstances :: Array InstanceInfo
  , localNewtypes :: Array NewtypeInfo
  }

type ManifestEntry =
  { modKey :: String
  , sourcePath :: String
  , mtimeNs :: String
  , size :: Int
  , sourceHash :: String
  , ifaceHash :: String
  , transInstHash :: String
  , hasInsts :: Boolean
  , deps :: Array String
  , depHashes :: Array (Tuple String String)
  }

-- | Monomorphic reverse linked list of lines: single pointer, zero `BoxRec`, zero `Array.snoc`.
data StrList
  = SLNil
  | SLCons String StrList

data ArrList
  = ALNil
  | ALCons (Array String) ArrList

type Enc = StrList

revStrList :: StrList -> StrList -> StrList
revStrList xs acc = case xs of
  SLNil -> acc
  SLCons x rest -> revStrList rest (SLCons x acc)

revArrList :: ArrList -> ArrList -> ArrList
revArrList xs acc = case xs of
  ALNil -> acc
  ALCons x rest -> revArrList rest (ALCons x acc)

pack8 :: StrList -> ArrList -> ArrList
pack8 xs acc = case xs of
  SLCons a (SLCons b (SLCons c (SLCons d (SLCons e (SLCons f (SLCons g (SLCons h rest))))))) ->
    pack8 rest (ALCons [ a, b, c, d, e, f, g, h ] acc)
  SLCons a (SLCons b (SLCons c (SLCons d (SLCons e (SLCons f (SLCons g SLNil)))))) ->
    ALCons [ a, b, c, d, e, f, g ] acc
  SLCons a (SLCons b (SLCons c (SLCons d (SLCons e (SLCons f SLNil))))) ->
    ALCons [ a, b, c, d, e, f ] acc
  SLCons a (SLCons b (SLCons c (SLCons d (SLCons e SLNil)))) ->
    ALCons [ a, b, c, d, e ] acc
  SLCons a (SLCons b (SLCons c (SLCons d SLNil))) ->
    ALCons [ a, b, c, d ] acc
  SLCons a (SLCons b (SLCons c SLNil)) ->
    ALCons [ a, b, c ] acc
  SLCons a (SLCons b SLNil) ->
    ALCons [ a, b ] acc
  SLCons a SLNil ->
    ALCons [ a ] acc
  SLNil -> acc

packArr8 :: ArrList -> ArrList -> ArrList
packArr8 xs acc = case xs of
  ALCons a (ALCons b (ALCons c (ALCons d (ALCons e (ALCons f (ALCons g (ALCons h rest))))))) ->
    packArr8 rest (ALCons (Array.concat [ a, b, c, d, e, f, g, h ]) acc)
  ALCons a (ALCons b (ALCons c (ALCons d (ALCons e (ALCons f (ALCons g ALNil)))))) ->
    ALCons (Array.concat [ a, b, c, d, e, f, g ]) acc
  ALCons a (ALCons b (ALCons c (ALCons d (ALCons e (ALCons f ALNil))))) ->
    ALCons (Array.concat [ a, b, c, d, e, f ]) acc
  ALCons a (ALCons b (ALCons c (ALCons d (ALCons e ALNil)))) ->
    ALCons (Array.concat [ a, b, c, d, e ]) acc
  ALCons a (ALCons b (ALCons c (ALCons d ALNil))) ->
    ALCons (Array.concat [ a, b, c, d ]) acc
  ALCons a (ALCons b (ALCons c ALNil)) ->
    ALCons (Array.concat [ a, b, c ]) acc
  ALCons a (ALCons b ALNil) ->
    ALCons (Array.concat [ a, b ]) acc
  ALCons a ALNil ->
    ALCons a acc
  ALNil -> acc

arrListToArray :: ArrList -> Array (Array String)
arrListToArray xs = go xs []
  where
  go c acc = case c of
    ALNil -> acc
    ALCons x rest -> go rest (Array.snoc acc x)

strListToArray :: StrList -> Array String
strListToArray revSl =
  let
    fwd = revStrList revSl SLNil
    chunks8Rev = pack8 fwd ALNil
    chunks8Fwd = revArrList chunks8Rev ALNil
    chunks64Rev = packArr8 chunks8Fwd ALNil
    chunks64Fwd = revArrList chunks64Rev ALNil
  in
    Array.concat (arrListToArray chunks64Fwd)

emit :: String -> Enc -> Enc
emit = SLCons

emitStr :: (String -> String) -> String -> Enc -> Enc
emitStr esc s e = SLCons (esc s) e

emitInt :: Int -> Enc -> Enc
emitInt n e = SLCons (show n) e

emitBool :: Boolean -> Enc -> Enc
emitBool b e = SLCons (if b then "1" else "0") e

emitArray :: forall a. (a -> Enc -> Enc) -> Array a -> Enc -> Enc
emitArray f xs e0 =
  let
    n = Array.length xs
    go i e =
      if i >= n then e
      else case Array.index xs i of
        Just x -> go (i + 1) (f x e)
        Nothing -> e
  in
    go 0 (emitInt n e0)

emitStrArray :: (String -> String) -> Array String -> Enc -> Enc
emitStrArray esc xs e0 =
  let
    n = Array.length xs
    go i e =
      if i >= n then e
      else case Array.index xs i of
        Just s -> go (i + 1) (SLCons (esc s) e)
        Nothing -> e
  in
    go 0 (emitInt n e0)

emitIntArray :: Array Int -> Enc -> Enc
emitIntArray xs e0 =
  let
    n = Array.length xs
    go i e =
      if i >= n then e
      else case Array.index xs i of
        Just k -> go (i + 1) (SLCons (show k) e)
        Nothing -> e
  in
    go 0 (emitInt n e0)

emitMaybe :: forall a. (a -> Enc -> Enc) -> Maybe a -> Enc -> Enc
emitMaybe f m e = case m of
  Nothing -> SLCons "0" e
  Just x -> f x (SLCons "1" e)

emitStrMap :: forall a. (String -> String) -> (a -> Enc -> Enc) -> Map String a -> Enc -> Enc
emitStrMap esc f m e0 =
  let pairs = Map.toUnfoldable m :: Array (Tuple String a)
  in emitArray (\(Tuple k v) e -> f v (SLCons (esc k) e)) pairs e0

finishEnc :: MuPerfOps -> Enc -> String
finishEnc perf e = perf.joinStrings "\n" (strListToArray e)

-- | Immutable monomorphic decoder environment (single pointer in AOT backends; never copied or reboxed).
data DecEnv = DecEnv (String -> String) (Array String) Int

type DecRes a = Either String (Tuple a Int)

mkDecEnv :: MuPerfOps -> String -> DecEnv
mkDecEnv perf s = mkDecEnvFromLines perf.unescapeLine (perf.splitLines s)

mkDecEnvFromLines :: (String -> String) -> Array String -> DecEnv
mkDecEnvFromLines unesc lines = DecEnv unesc lines (Array.length lines)

nextRaw :: DecEnv -> Int -> DecRes String
nextRaw (DecEnv _ lines len) idx =
  if idx >= len then Left "unexpected EOF in externs"
  else
    let
      line = case Array.index lines idx of
        Just s -> s
        Nothing -> ""
    in
      Right (Tuple line (idx + 1))

decStr :: DecEnv -> Int -> DecRes String
decStr (DecEnv unesc lines len) idx =
  if idx >= len then Left "unexpected EOF in externs"
  else
    let
      line = case Array.index lines idx of
        Just s -> s
        Nothing -> ""
    in
      Right (Tuple (unesc line) (idx + 1))

decInt :: DecEnv -> Int -> DecRes Int
decInt env idx = case nextRaw env idx of
  Left err -> Left err
  Right (Tuple s i1) -> case Int.fromString s of
    Nothing -> Left ("invalid int in externs: " <> s)
    Just n -> Right (Tuple n i1)

decBool :: DecEnv -> Int -> DecRes Boolean
decBool env idx = case nextRaw env idx of
  Left err -> Left err
  Right (Tuple s i1) ->
    if s == "1" then Right (Tuple true i1)
    else if s == "0" then Right (Tuple false i1)
    else Left ("invalid bool in externs: " <> s)

data ArrChunks a
  = ACNil
  | ACCons (Array a) (ArrChunks a)

decArray :: forall a. (DecEnv -> Int -> DecRes a) -> DecEnv -> Int -> DecRes (Array a)
decArray f env i0 = case decInt env i0 of
  Left err -> Left err
  Right (Tuple n i1) ->
    if n <= 64 then goSmall n i1 []
    else goChunked n i1 ACNil []
  where
  goSmall rem idx acc =
    if rem <= 0 then Right (Tuple acc idx)
    else case f env idx of
      Left err -> Left err
      Right (Tuple x i') -> goSmall (rem - 1) i' (Array.snoc acc x)

  goChunked rem idx chunks cur =
    if rem <= 0 then
      Right (Tuple (Array.concat (revChunks (ACCons cur chunks) [])) idx)
    else case f env idx of
      Left err -> Left err
      Right (Tuple x i') ->
        if Array.length cur >= 64 then
          goChunked (rem - 1) i' (ACCons cur chunks) [ x ]
        else
          goChunked (rem - 1) i' chunks (Array.snoc cur x)

  revChunks cs out = case cs of
    ACNil -> out
    ACCons c rest -> revChunks rest (Array.cons c out)

decStrArray :: DecEnv -> Int -> DecRes (Array String)
decStrArray env@(DecEnv unesc lines len) i0 = case decInt env i0 of
  Left err -> Left err
  Right (Tuple n i1) ->
    if i1 + n > len then Left "unexpected EOF in externs"
    else Right (Tuple (go n i1 SLNil) (i1 + n))
  where
  go rem idx acc =
    if rem <= 0 then strListToArray acc
    else
      let
        s = case Array.index lines idx of
          Just raw -> unesc raw
          Nothing -> ""
      in
        go (rem - 1) (idx + 1) (SLCons s acc)

decIntArray :: DecEnv -> Int -> DecRes (Array Int)
decIntArray env i0 = case decInt env i0 of
  Left err -> Left err
  Right (Tuple n i1) -> go n i1 []
  where
  go rem idx acc =
    if rem <= 0 then Right (Tuple acc idx)
    else case decInt env idx of
      Left err -> Left err
      Right (Tuple k i') -> go (rem - 1) i' (Array.snoc acc k)

decStrPairArray :: DecEnv -> Int -> DecRes (Array (Tuple String String))
decStrPairArray env@(DecEnv unesc lines len) i0 = case decInt env i0 of
  Left err -> Left err
  Right (Tuple n i1) ->
    if i1 + n * 2 > len then Left "unexpected EOF in externs"
    else go n i1 []
  where
  go rem idx acc =
    if rem <= 0 then Right (Tuple acc idx)
    else
      let
        k = case Array.index lines idx of
          Just raw -> unesc raw
          Nothing -> ""
        v = case Array.index lines (idx + 1) of
          Just raw -> unesc raw
          Nothing -> ""
      in
        go (rem - 1) (idx + 2) (Array.snoc acc (Tuple k v))

decMaybe :: forall a. (DecEnv -> Int -> DecRes a) -> DecEnv -> Int -> DecRes (Maybe a)
decMaybe f env i0 = case nextRaw env i0 of
  Left err -> Left err
  Right (Tuple tag i1) ->
    if tag == "0" then Right (Tuple Nothing i1)
    else if tag == "1" then case f env i1 of
      Left err -> Left err
      Right (Tuple x i2) -> Right (Tuple (Just x) i2)
    else Left ("invalid maybe tag in externs: " <> tag)

decStrMap :: forall a. (DecEnv -> Int -> DecRes a) -> DecEnv -> Int -> DecRes (Map String a)
decStrMap f env i0 = case decInt env i0 of
  Left err -> Left err
  Right (Tuple n i1) -> go n i1 Map.empty
  where
  go rem idx acc =
    if rem <= 0 then Right (Tuple acc idx)
    else case decStr env idx of
      Left err -> Left err
      Right (Tuple k i1) -> case f env i1 of
        Left err -> Left err
        Right (Tuple v i2) -> go (rem - 1) i2 (Map.insert k v acc)

-- | Core type codecs

encModName :: (String -> String) -> ModuleName -> Enc -> Enc
encModName esc = emitStrArray esc

decModName :: DecEnv -> Int -> DecRes ModuleName
decModName = decStrArray

encQualified :: (String -> String) -> Qualified String -> Enc -> Enc
encQualified esc (Qualified mm s) e = emitStr esc s (emitMaybe (encModName esc) mm e)

decQualified :: DecEnv -> Int -> DecRes (Qualified String)
decQualified env i0 = do
  Tuple mm i1 <- decMaybe decModName env i0
  Tuple s i2 <- decStr env i1
  Right (Tuple (Qualified mm s) i2)

encCtorType :: ConstructorType -> Enc -> Enc
encCtorType ct e = case ct of
  ProductType -> emit "P" e
  SumType -> emit "S" e

decCtorType :: DecEnv -> Int -> DecRes ConstructorType
decCtorType env i0 = do
  Tuple tag i1 <- nextRaw env i0
  if tag == "P" then Right (Tuple ProductType i1)
  else if tag == "S" then Right (Tuple SumType i1)
  else Left ("invalid ConstructorType: " <> tag)

encMeta :: (String -> String) -> Meta -> Enc -> Enc
encMeta esc m e = case m of
  IsConstructor ct fs -> emitStrArray esc fs (encCtorType ct (emit "C" e))
  IsNewtype -> emit "N" e
  IsTypeClassConstructor -> emit "T" e
  IsForeign -> emit "F" e
  IsWhere -> emit "W" e
  IsSyntheticApp -> emit "A" e

decMeta :: DecEnv -> Int -> DecRes Meta
decMeta env i0 = do
  Tuple tag i1 <- nextRaw env i0
  case tag of
    "C" -> do
      Tuple ct i2 <- decCtorType env i1
      Tuple fs i3 <- decStrArray env i2
      Right (Tuple (IsConstructor ct fs) i3)
    "N" -> Right (Tuple IsNewtype i1)
    "T" -> Right (Tuple IsTypeClassConstructor i1)
    "F" -> Right (Tuple IsForeign i1)
    "W" -> Right (Tuple IsWhere i1)
    "A" -> Right (Tuple IsSyntheticApp i1)
    _ -> Left ("invalid Meta tag: " <> tag)

encAssoc :: Associativity -> Enc -> Enc
encAssoc a e = case a of
  InfixNone -> emit "N" e
  InfixLeft -> emit "L" e
  InfixRight -> emit "R" e

decAssoc :: DecEnv -> Int -> DecRes Associativity
decAssoc env i0 = do
  Tuple tag i1 <- nextRaw env i0
  case tag of
    "N" -> Right (Tuple InfixNone i1)
    "L" -> Right (Tuple InfixLeft i1)
    "R" -> Right (Tuple InfixRight i1)
    _ -> Left ("invalid Associativity: " <> tag)

encTy :: (String -> String) -> Ty -> Enc -> Enc
encTy esc ty e = case ty of
  TMeta n -> emitInt n (emit "M" e)
  TRigid s -> emitStr esc s (emit "R" e)
  TInt -> emit "I" e
  TNumber -> emit "D" e
  TString -> emit "S" e
  TBoolean -> emit "B" e
  TChar -> emit "C" e
  TUnit -> emit "U" e
  TAny -> emit "Y" e
  TArray t -> encTy esc t (emit "A" e)
  TAdt fqn args -> encTyArray esc args (emitStrArray esc fqn (emit "T" e))
  TApp h args -> encTyArray esc args (encTy esc h (emit "P" e))
  TFunc a b -> encTy esc b (encTy esc a (emit "F" e))
  TRecord r -> encTy esc r (emit "O" e)
  TRow fs tail -> emitMaybe (encTy esc) tail (encRowFields esc fs (emit "W" e))
  TForall vs vis body -> encTy esc body (emitIntArray vis (emitStrArray esc vs (emit "Q" e)))
  TConstrained cs body -> encTy esc body (encConstraintArray esc cs (emit "K" e))

encTyArray :: (String -> String) -> Array Ty -> Enc -> Enc
encTyArray esc xs e0 =
  let
    n = Array.length xs
    go i e =
      if i >= n then e
      else case Array.index xs i of
        Just t -> go (i + 1) (encTy esc t e)
        Nothing -> e
  in
    go 0 (emitInt n e0)

encRowFields :: (String -> String) -> Array (Tuple String Ty) -> Enc -> Enc
encRowFields esc fs e0 =
  let
    n = Array.length fs
    go i e =
      if i >= n then e
      else case Array.index fs i of
        Just (Tuple k v) -> go (i + 1) (encTy esc v (SLCons (esc k) e))
        Nothing -> e
  in
    go 0 (emitInt n e0)

encConstraintArray :: (String -> String) -> Array TyConstraint -> Enc -> Enc
encConstraintArray esc cs e0 =
  let
    n = Array.length cs
    go i e =
      if i >= n then e
      else case Array.index cs i of
        Just c -> go (i + 1) (encConstraint esc c e)
        Nothing -> e
  in
    go 0 (emitInt n e0)

decTy :: DecEnv -> Int -> DecRes Ty
decTy env i0 = do
  Tuple tag i1 <- nextRaw env i0
  case tag of
    "M" -> do
      Tuple n i2 <- decInt env i1
      Right (Tuple (TMeta n) i2)
    "R" -> do
      Tuple s i2 <- decStr env i1
      Right (Tuple (TRigid s) i2)
    "I" -> Right (Tuple TInt i1)
    "D" -> Right (Tuple TNumber i1)
    "S" -> Right (Tuple TString i1)
    "B" -> Right (Tuple TBoolean i1)
    "C" -> Right (Tuple TChar i1)
    "U" -> Right (Tuple TUnit i1)
    "Y" -> Right (Tuple TAny i1)
    "A" -> do
      Tuple t i2 <- decTy env i1
      Right (Tuple (TArray t) i2)
    "T" -> do
      Tuple fqn i2 <- decStrArray env i1
      Tuple args i3 <- decArray decTy env i2
      Right (Tuple (TAdt fqn args) i3)
    "P" -> do
      Tuple h i2 <- decTy env i1
      Tuple args i3 <- decArray decTy env i2
      Right (Tuple (TApp h args) i3)
    "F" -> do
      Tuple a i2 <- decTy env i1
      Tuple b i3 <- decTy env i2
      Right (Tuple (TFunc a b) i3)
    "O" -> do
      Tuple r i2 <- decTy env i1
      Right (Tuple (TRecord r) i2)
    "W" -> do
      Tuple fs i2 <- decArray decRowField env i1
      Tuple tail i3 <- decMaybe decTy env i2
      Right (Tuple (TRow fs tail) i3)
    "Q" -> do
      Tuple vs i2 <- decStrArray env i1
      Tuple vis i3 <- decIntArray env i2
      Tuple body i4 <- decTy env i3
      Right (Tuple (TForall vs vis body) i4)
    "K" -> do
      Tuple cs i2 <- decArray decConstraint env i1
      Tuple body i3 <- decTy env i2
      Right (Tuple (TConstrained cs body) i3)
    _ -> Left ("invalid Ty tag: " <> tag)
  where
  decRowField e i = do
    Tuple k i1 <- decStr e i
    Tuple v i2 <- decTy e i1
    Right (Tuple (Tuple k v) i2)

encConstraint :: (String -> String) -> TyConstraint -> Enc -> Enc
encConstraint esc c e = encTyArray esc c.args (emitStrArray esc c.classFqn e)

decConstraint :: DecEnv -> Int -> DecRes TyConstraint
decConstraint env i0 = do
  Tuple classFqn i1 <- decStrArray env i0
  Tuple args i2 <- decArray decTy env i1
  Right (Tuple { classFqn, args } i2)

encScheme :: (String -> String) -> Scheme -> Enc -> Enc
encScheme esc sc e =
  encTy esc sc.ty (encConstraintArray esc sc.constraints (emitIntArray sc.visibleVars (emitStrArray esc sc.vars e)))

decScheme :: DecEnv -> Int -> DecRes Scheme
decScheme env i0 = do
  Tuple vars i1 <- decStrArray env i0
  Tuple visibleVars i2 <- decIntArray env i1
  Tuple constraints i3 <- decArray decConstraint env i2
  Tuple ty i4 <- decTy env i3
  Right (Tuple { vars, visibleVars, constraints, ty } i4)

encTypeSynInfo :: (String -> String) -> TypeSynInfo -> Enc -> Enc
encTypeSynInfo esc s e = encTy esc s.bodyTy (emitStrArray esc s.vars e)

decTypeSynInfo :: DecEnv -> Int -> DecRes TypeSynInfo
decTypeSynInfo env i0 = do
  Tuple vars i1 <- decStrArray env i0
  Tuple bodyTy i2 <- decTy env i1
  Right (Tuple { vars, bodyTy } i2)

encCtorInfo :: (String -> String) -> CtorInfo -> Enc -> Enc
encCtorInfo esc ci e =
  encScheme esc ci.scheme
    (encTy esc ci.resultType
      (encTyArray esc ci.fieldTypes
        (emitStrArray esc ci.typeVars
          (emitStrArray esc ci.fieldNames
            (emitBool ci.isNewtype
              (encCtorType ci.ctorType
                (encQualified esc ci.ctorName
                  (encQualified esc ci.typeName e))))))))

decCtorInfo :: DecEnv -> Int -> DecRes CtorInfo
decCtorInfo env i0 = do
  Tuple typeName i1 <- decQualified env i0
  Tuple ctorName i2 <- decQualified env i1
  Tuple ctorType i3 <- decCtorType env i2
  Tuple isNewtype i4 <- decBool env i3
  Tuple fieldNames i5 <- decStrArray env i4
  Tuple typeVars i6 <- decStrArray env i5
  Tuple fieldTypes i7 <- decArray decTy env i6
  Tuple resultType i8 <- decTy env i7
  Tuple scheme i9 <- decScheme env i8
  Right (Tuple { typeName, ctorName, ctorType, isNewtype, fieldNames, typeVars, fieldTypes, resultType, scheme } i9)

encVarBinding :: (String -> String) -> VarBinding -> Enc -> Enc
encVarBinding esc vb e =
  emitMaybe (encMeta esc) vb.meta (encQualified esc vb.qualified (encScheme esc vb.scheme e))

decVarBinding :: DecEnv -> Int -> DecRes VarBinding
decVarBinding env i0 = do
  Tuple scheme i1 <- decScheme env i0
  Tuple qualified i2 <- decQualified env i1
  Tuple meta i3 <- decMaybe decMeta env i2
  Right (Tuple { scheme, qualified, meta } i3)

encFunDep :: ClassFunDep -> Enc -> Enc
encFunDep fd e = emitIntArray fd.rhs (emitIntArray fd.lhs e)

decFunDep :: DecEnv -> Int -> DecRes ClassFunDep
decFunDep env i0 = do
  Tuple lhs i1 <- decIntArray env i0
  Tuple rhs i2 <- decIntArray env i1
  Right (Tuple { lhs, rhs } i2)

encClassInfo :: (String -> String) -> ClassInfo -> Enc -> Enc
encClassInfo esc ci e =
  encRowFields esc ci.methods
    (encConstraintArray esc ci.superclasses
      (emitArray encFunDep ci.fundeps
        (emitStrArray esc ci.typeVars
          (emitStr esc ci.dictCtorName
            (emitStr esc ci.name
              (encModName esc ci.modName
                (emitStrArray esc ci.fqn e)))))))

decClassInfo :: DecEnv -> Int -> DecRes ClassInfo
decClassInfo env i0 = do
  Tuple fqn i1 <- decStrArray env i0
  Tuple modName i2 <- decModName env i1
  Tuple name i3 <- decStr env i2
  Tuple dictCtorName i4 <- decStr env i3
  Tuple typeVars i5 <- decStrArray env i4
  Tuple fundeps i6 <- decArray decFunDep env i5
  Tuple superclasses i7 <- decArray decConstraint env i6
  Tuple methods i8 <- decArray decMethod env i7
  Right (Tuple { fqn, modName, name, dictCtorName, typeVars, fundeps, superclasses, methods } i8)
  where
  decMethod e i = do
    Tuple k i1 <- decStr e i
    Tuple v i2 <- decTy e i1
    Right (Tuple (Tuple k v) i2)

encInstanceInfo :: (String -> String) -> InstanceInfo -> Enc -> Enc
encInstanceInfo esc ii e =
  emitInt ii.chainIndex
    (emitInt ii.chainId
      (encTyArray esc ii.args
        (encConstraintArray esc ii.constraints
          (emitArray (\(Tuple k v) acc -> emitStr esc v (emitStr esc k acc)) ii.varKinds
            (emitStrArray esc ii.typeVars
              (emitStrArray esc ii.classFqn
                (emitStr esc ii.name
                  (encModName esc ii.modName e))))))))

decInstanceInfo :: DecEnv -> Int -> DecRes InstanceInfo
decInstanceInfo env i0 = do
  Tuple modName i1 <- decModName env i0
  Tuple name i2 <- decStr env i1
  Tuple classFqn i3 <- decStrArray env i2
  Tuple typeVars i4 <- decStrArray env i3
  Tuple varKinds i5 <- decArray decKindPair env i4
  Tuple constraints i6 <- decArray decConstraint env i5
  Tuple args i7 <- decArray decTy env i6
  Tuple chainId i8 <- decInt env i7
  Tuple chainIndex i9 <- decInt env i8
  Right (Tuple { modName, name, classFqn, typeVars, varKinds, constraints, args, chainId, chainIndex } i9)
  where
  decKindPair e i = do
    Tuple k i1 <- decStr e i
    Tuple v i2 <- decStr e i1
    Right (Tuple (Tuple k v) i2)

encOpInfo :: (String -> String) -> OpInfo -> Enc -> Enc
encOpInfo esc oi e =
  encVarBinding esc oi.targetBinding
    (emitStr esc oi.targetName
      (encModName esc oi.targetMod
        (emitInt oi.prec
          (encAssoc oi.assoc e))))

decOpInfo :: DecEnv -> Int -> DecRes OpInfo
decOpInfo env i0 = do
  Tuple assoc i1 <- decAssoc env i0
  Tuple prec i2 <- decInt env i1
  Tuple targetMod i3 <- decModName env i2
  Tuple targetName i4 <- decStr env i3
  Tuple targetBinding i5 <- decVarBinding env i4
  Right (Tuple { assoc, prec, targetMod, targetName, targetBinding } i5)

-- | Public ModuleInterface codec

encodeInterface :: ModuleInterface -> String
encodeInterface = encodeInterfaceWith purePerfOps

encodeInterfaceWith :: MuPerfOps -> ModuleInterface -> String
encodeInterfaceWith perf iface =
  let esc = perf.escapeLine
  in
    finishEnc perf
      (emitStrMap esc (encOpInfo esc) iface.operators
        (emitArray (encInstanceInfo esc) iface.instances
          (emitStrMap esc (encClassInfo esc) iface.classes
            (emitStrMap esc (encTypeSynInfo esc) iface.syns
              (emitStrMap esc (emitStrArray esc) iface.typeCtors
                (emitStrMap esc (emitStrArray esc) iface.types
                  (emitStrMap esc (encCtorInfo esc) iface.ctors
                    (emitStrMap esc (encVarBinding esc) iface.values
                      (encModName esc iface.moduleName
                        (emit formatVersion SLNil))))))))))

decodeInterface :: String -> Either String ModuleInterface
decodeInterface = decodeInterfaceWith purePerfOps

decodeInterfaceWith :: MuPerfOps -> String -> Either String ModuleInterface
decodeInterfaceWith perf raw = do
  let env = mkDecEnv perf raw
  Tuple ver i1 <- nextRaw env 0
  if ver /= formatVersion then Left ("externs version mismatch: " <> ver)
  else do
    Tuple moduleName i2 <- decModName env i1
    Tuple values i3 <- decStrMap decVarBinding env i2
    Tuple ctors i4 <- decStrMap decCtorInfo env i3
    Tuple types i5 <- decStrMap decStrArray env i4
    Tuple typeCtors i6 <- decStrMap decStrArray env i5
    Tuple syns i7 <- decStrMap decTypeSynInfo env i6
    Tuple classes i8 <- decStrMap decClassInfo env i7
    Tuple instances i9 <- decArray decInstanceInfo env i8
    Tuple operators _ <- decStrMap decOpInfo env i9
    Right { moduleName, values, ctors, types, typeCtors, syns, classes, instances, operators }

-- | Public LocalClasses + LocalInstances codec (tiny file loaded for transitive global env)

encNewtypeInfo :: (String -> String) -> NewtypeInfo -> Enc -> Enc
encNewtypeInfo esc nt e =
  encTy esc nt.fieldType
    (emitStrArray esc nt.typeVars
      (emitStrArray esc nt.fqn e))

decNewtypeInfo :: DecEnv -> Int -> DecRes NewtypeInfo
decNewtypeInfo env i0 = do
  Tuple fqn i1 <- decStrArray env i0
  Tuple typeVars i2 <- decStrArray env i1
  Tuple fieldType i3 <- decTy env i2
  Right (Tuple { fqn, typeVars, fieldType } i3)

encodeLocalInsts :: Array ClassInfo -> Array InstanceInfo -> Array NewtypeInfo -> String
encodeLocalInsts = encodeLocalInstsWith purePerfOps

encodeLocalInstsWith :: MuPerfOps -> Array ClassInfo -> Array InstanceInfo -> Array NewtypeInfo -> String
encodeLocalInstsWith perf cs is nts =
  let esc = perf.escapeLine
  in
    finishEnc perf
      (emitArray (encNewtypeInfo esc) nts
        (emitArray (encInstanceInfo esc) is
          (emitArray (encClassInfo esc) cs
            (emit formatVersion SLNil))))

decodeLocalInsts :: String -> Either String CachedInsts
decodeLocalInsts = decodeLocalInstsWith purePerfOps

decodeLocalInstsWith :: MuPerfOps -> String -> Either String CachedInsts
decodeLocalInstsWith perf raw = do
  let env = mkDecEnv perf raw
  Tuple ver i1 <- nextRaw env 0
  if ver /= formatVersion then Left ("insts version mismatch: " <> ver)
  else do
    Tuple localClasses i2 <- decArray decClassInfo env i1
    Tuple localInstances i3 <- decArray decInstanceInfo env i2
    Tuple localNewtypes _ <- decArray decNewtypeInfo env i3
    Right { localClasses, localInstances, localNewtypes }

-- | Public Manifest codec

encManifestEntry :: (String -> String) -> ManifestEntry -> Enc -> Enc
encManifestEntry esc m e =
  emitArray (\(Tuple k v) e' -> emitStr esc v (emitStr esc k e')) m.depHashes
    (emitStrArray esc m.deps
      (emitBool m.hasInsts
        (emitStr esc m.transInstHash
          (emitStr esc m.ifaceHash
            (emitStr esc m.sourceHash
              (emitInt m.size
                (emitStr esc m.mtimeNs
                  (emitStr esc m.sourcePath
                    (emitStr esc m.modKey e)))))))))

decManifestEntry :: DecEnv -> Int -> DecRes ManifestEntry
decManifestEntry env i0 = do
  Tuple modKey i1 <- decStr env i0
  Tuple sourcePath i2 <- decStr env i1
  Tuple mtimeNs i3 <- decStr env i2
  Tuple size i4 <- decInt env i3
  Tuple sourceHash i5 <- decStr env i4
  Tuple ifaceHash i6 <- decStr env i5
  Tuple transInstHash i7 <- decStr env i6
  Tuple hasInsts i8 <- decBool env i7
  Tuple deps i9 <- decStrArray env i8
  Tuple depHashes i10 <- decStrPairArray env i9
  Right (Tuple { modKey, sourcePath, mtimeNs, size, sourceHash, ifaceHash, transInstHash, hasInsts, deps, depHashes } i10)

encodeManifestEntry :: ManifestEntry -> String
encodeManifestEntry = encodeManifestEntryWith purePerfOps

encodeManifestEntryWith :: MuPerfOps -> ManifestEntry -> String
encodeManifestEntryWith perf m = finishEnc perf (encManifestEntry perf.escapeLine m SLNil)

encodeManifest :: Array ManifestEntry -> String
encodeManifest = encodeManifestWith purePerfOps

encodeManifestWith :: MuPerfOps -> Array ManifestEntry -> String
encodeManifestWith perf entries =
  finishEnc perf (emitArray (encManifestEntry perf.escapeLine) entries (emit manifestFormatVersion SLNil))

decodeManifest :: String -> Either String (Array ManifestEntry)
decodeManifest = decodeManifestWith purePerfOps

decodeManifestWith :: MuPerfOps -> String -> Either String (Array ManifestEntry)
decodeManifestWith perf raw = do
  let env = mkDecEnv perf raw
  Tuple ver i1 <- nextRaw env 0
  if ver /= manifestFormatVersion then Left ("manifest version mismatch: " <> ver)
  else do
    Tuple entries _ <- decArray decManifestEntry env i1
    Right entries
