module Mu.Module.Externs
  ( CachedInsts
  , ManifestEntry
  , encodeInterface
  , decodeInterface
  , encodeLocalInsts
  , decodeLocalInsts
  , encodeManifest
  , decodeManifest
  , formatVersion
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl)
import Data.Int as Int
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Mu.CoreFn.Types (ConstructorType(..), Meta(..), ModuleName, Qualified(..))
import Mu.FFI.Host as Host
import Mu.Module.Interface (ClassFunDep, ClassInfo, CtorInfo, InstanceInfo, ModuleInterface, NewtypeInfo, OpInfo, TypeSynInfo, VarBinding)
import Mu.Syntax.Ast (Associativity(..))
import Mu.Type.Types (Scheme, Ty(..), TyConstraint)

formatVersion :: String
formatVersion = "mu-externs-v2"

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

-- | O(N) chunked token builder to avoid O(N^2) snoc during serialization.
data TokChunks
  = TCNil
  | TCCons (Array String) TokChunks

type Enc =
  { chunks :: TokChunks
  , cur :: Array String
  }

emptyEnc :: Enc
emptyEnc = { chunks: TCNil, cur: [] }

emit :: String -> Enc -> Enc
emit s e =
  if Array.length e.cur >= 128 then
    { chunks: TCCons e.cur e.chunks, cur: [ s ] }
  else
    { chunks: e.chunks, cur: Array.snoc e.cur s }

emitStr :: String -> Enc -> Enc
emitStr s e = emit (Host.escapeLine s) e

emitInt :: Int -> Enc -> Enc
emitInt n e = emit (show n) e

emitBool :: Boolean -> Enc -> Enc
emitBool b e = emit (if b then "1" else "0") e

emitArray :: forall a. (a -> Enc -> Enc) -> Array a -> Enc -> Enc
emitArray f xs e0 =
  foldl (\e x -> f x e) (emitInt (Array.length xs) e0) xs

emitMaybe :: forall a. (a -> Enc -> Enc) -> Maybe a -> Enc -> Enc
emitMaybe f m e = case m of
  Nothing -> emit "0" e
  Just x -> f x (emit "1" e)

emitStrMap :: forall a. (a -> Enc -> Enc) -> Map String a -> Enc -> Enc
emitStrMap f m e0 =
  let pairs = Map.toUnfoldable m :: Array (Tuple String a)
  in emitArray (\(Tuple k v) e -> f v (emitStr k e)) pairs e0

finishEnc :: Enc -> String
finishEnc e =
  let
    rev cs out = case cs of
      TCNil -> out
      TCCons c rest -> rev rest (Array.cons c out)
    allChunks = rev (TCCons e.cur e.chunks) []
  in
    Host.joinStrings "\n" (Array.concat allChunks)

-- | Cursor-based flat token decoder backed by opaque O(1) LineBuf pointer (zero slice copies).
type Dec =
  { buf :: Host.LineBuf
  , len :: Int
  , idx :: Int
  }

type DecRes a = Either String (Tuple a Dec)

mkDec :: String -> Dec
mkDec s =
  let buf = Host.mkLineBuf s
  in { buf, len: Host.lineBufLen buf, idx: 0 }

nextRaw :: Dec -> DecRes String
nextRaw d =
  if d.idx >= d.len then Left "unexpected EOF in externs"
  else Right (Tuple (Host.lineBufAt d.idx d.buf) (d { idx = d.idx + 1 }))

decStr :: Dec -> DecRes String
decStr d = case nextRaw d of
  Left err -> Left err
  Right (Tuple s d1) -> Right (Tuple (Host.unescapeLine s) d1)

decInt :: Dec -> DecRes Int
decInt d = case nextRaw d of
  Left err -> Left err
  Right (Tuple s d1) -> case Int.fromString s of
    Nothing -> Left ("invalid int in externs: " <> s)
    Just n -> Right (Tuple n d1)

decBool :: Dec -> DecRes Boolean
decBool d = case nextRaw d of
  Left err -> Left err
  Right (Tuple s d1) ->
    if s == "1" then Right (Tuple true d1)
    else if s == "0" then Right (Tuple false d1)
    else Left ("invalid bool in externs: " <> s)

data ArrChunks a
  = ACNil
  | ACCons (Array a) (ArrChunks a)

decArray :: forall a. (Dec -> DecRes a) -> Dec -> DecRes (Array a)
decArray f d0 = case decInt d0 of
  Left err -> Left err
  Right (Tuple n d1) ->
    if n <= 64 then goSmall n d1 []
    else goChunked n d1 ACNil []
  where
  goSmall rem d acc =
    if rem <= 0 then Right (Tuple acc d)
    else case f d of
      Left err -> Left err
      Right (Tuple x d') -> goSmall (rem - 1) d' (Array.snoc acc x)

  goChunked rem d chunks cur =
    if rem <= 0 then
      Right (Tuple (Array.concat (revChunks (ACCons cur chunks) [])) d)
    else case f d of
      Left err -> Left err
      Right (Tuple x d') ->
        if Array.length cur >= 64 then
          goChunked (rem - 1) d' (ACCons cur chunks) [ x ]
        else
          goChunked (rem - 1) d' chunks (Array.snoc cur x)

  revChunks cs out = case cs of
    ACNil -> out
    ACCons c rest -> revChunks rest (Array.cons c out)

decMaybe :: forall a. (Dec -> DecRes a) -> Dec -> DecRes (Maybe a)
decMaybe f d0 = case nextRaw d0 of
  Left err -> Left err
  Right (Tuple tag d1) ->
    if tag == "0" then Right (Tuple Nothing d1)
    else if tag == "1" then case f d1 of
      Left err -> Left err
      Right (Tuple x d2) -> Right (Tuple (Just x) d2)
    else Left ("invalid maybe tag in externs: " <> tag)

decStrMap :: forall a. (Dec -> DecRes a) -> Dec -> DecRes (Map String a)
decStrMap f d0 = case decInt d0 of
  Left err -> Left err
  Right (Tuple n d1) -> go n d1 Map.empty
  where
  go rem d acc =
    if rem <= 0 then Right (Tuple acc d)
    else case decStr d of
      Left err -> Left err
      Right (Tuple k d1) -> case f d1 of
        Left err -> Left err
        Right (Tuple v d2) -> go (rem - 1) d2 (Map.insert k v acc)

-- | Core type codecs

encModName :: ModuleName -> Enc -> Enc
encModName = emitArray emitStr

decModName :: Dec -> DecRes ModuleName
decModName = decArray decStr

encQualified :: Qualified String -> Enc -> Enc
encQualified (Qualified mm s) e = emitStr s (emitMaybe encModName mm e)

decQualified :: Dec -> DecRes (Qualified String)
decQualified d0 = do
  Tuple mm d1 <- decMaybe decModName d0
  Tuple s d2 <- decStr d1
  Right (Tuple (Qualified mm s) d2)

encCtorType :: ConstructorType -> Enc -> Enc
encCtorType ct e = case ct of
  ProductType -> emit "P" e
  SumType -> emit "S" e

decCtorType :: Dec -> DecRes ConstructorType
decCtorType d0 = do
  Tuple tag d1 <- nextRaw d0
  if tag == "P" then Right (Tuple ProductType d1)
  else if tag == "S" then Right (Tuple SumType d1)
  else Left ("invalid ConstructorType: " <> tag)

encMeta :: Meta -> Enc -> Enc
encMeta m e = case m of
  IsConstructor ct fs -> emitArray emitStr fs (encCtorType ct (emit "C" e))
  IsNewtype -> emit "N" e
  IsTypeClassConstructor -> emit "T" e
  IsForeign -> emit "F" e
  IsWhere -> emit "W" e
  IsSyntheticApp -> emit "A" e

decMeta :: Dec -> DecRes Meta
decMeta d0 = do
  Tuple tag d1 <- nextRaw d0
  case tag of
    "C" -> do
      Tuple ct d2 <- decCtorType d1
      Tuple fs d3 <- decArray decStr d2
      Right (Tuple (IsConstructor ct fs) d3)
    "N" -> Right (Tuple IsNewtype d1)
    "T" -> Right (Tuple IsTypeClassConstructor d1)
    "F" -> Right (Tuple IsForeign d1)
    "W" -> Right (Tuple IsWhere d1)
    "A" -> Right (Tuple IsSyntheticApp d1)
    _ -> Left ("invalid Meta tag: " <> tag)

encAssoc :: Associativity -> Enc -> Enc
encAssoc a e = case a of
  InfixNone -> emit "N" e
  InfixLeft -> emit "L" e
  InfixRight -> emit "R" e

decAssoc :: Dec -> DecRes Associativity
decAssoc d0 = do
  Tuple tag d1 <- nextRaw d0
  case tag of
    "N" -> Right (Tuple InfixNone d1)
    "L" -> Right (Tuple InfixLeft d1)
    "R" -> Right (Tuple InfixRight d1)
    _ -> Left ("invalid Associativity: " <> tag)

encTy :: Ty -> Enc -> Enc
encTy ty e = case ty of
  TMeta n -> emitInt n (emit "M" e)
  TRigid s -> emitStr s (emit "R" e)
  TInt -> emit "I" e
  TNumber -> emit "D" e
  TString -> emit "S" e
  TBoolean -> emit "B" e
  TChar -> emit "C" e
  TUnit -> emit "U" e
  TAny -> emit "Y" e
  TArray t -> encTy t (emit "A" e)
  TAdt fqn args -> emitArray encTy args (emitArray emitStr fqn (emit "T" e))
  TApp h args -> emitArray encTy args (encTy h (emit "P" e))
  TFunc a b -> encTy b (encTy a (emit "F" e))
  TRecord r -> encTy r (emit "O" e)
  TRow fs tail -> emitMaybe encTy tail (emitArray (\(Tuple k v) e' -> encTy v (emitStr k e')) fs (emit "W" e))
  TForall vs body -> encTy body (emitArray emitStr vs (emit "Q" e))
  TConstrained cs body -> encTy body (emitArray encConstraint cs (emit "K" e))

decTy :: Dec -> DecRes Ty
decTy d0 = do
  Tuple tag d1 <- nextRaw d0
  case tag of
    "M" -> do
      Tuple n d2 <- decInt d1
      Right (Tuple (TMeta n) d2)
    "R" -> do
      Tuple s d2 <- decStr d1
      Right (Tuple (TRigid s) d2)
    "I" -> Right (Tuple TInt d1)
    "D" -> Right (Tuple TNumber d1)
    "S" -> Right (Tuple TString d1)
    "B" -> Right (Tuple TBoolean d1)
    "C" -> Right (Tuple TChar d1)
    "U" -> Right (Tuple TUnit d1)
    "Y" -> Right (Tuple TAny d1)
    "A" -> do
      Tuple t d2 <- decTy d1
      Right (Tuple (TArray t) d2)
    "T" -> do
      Tuple fqn d2 <- decArray decStr d1
      Tuple args d3 <- decArray decTy d2
      Right (Tuple (TAdt fqn args) d3)
    "P" -> do
      Tuple h d2 <- decTy d1
      Tuple args d3 <- decArray decTy d2
      Right (Tuple (TApp h args) d3)
    "F" -> do
      Tuple a d2 <- decTy d1
      Tuple b d3 <- decTy d2
      Right (Tuple (TFunc a b) d3)
    "O" -> do
      Tuple r d2 <- decTy d1
      Right (Tuple (TRecord r) d2)
    "W" -> do
      Tuple fs d2 <- decArray decRowField d1
      Tuple tail d3 <- decMaybe decTy d2
      Right (Tuple (TRow fs tail) d3)
    "Q" -> do
      Tuple vs d2 <- decArray decStr d1
      Tuple body d3 <- decTy d2
      Right (Tuple (TForall vs body) d3)
    "K" -> do
      Tuple cs d2 <- decArray decConstraint d1
      Tuple body d3 <- decTy d2
      Right (Tuple (TConstrained cs body) d3)
    _ -> Left ("invalid Ty tag: " <> tag)
  where
  decRowField d = do
    Tuple k d1 <- decStr d
    Tuple v d2 <- decTy d1
    Right (Tuple (Tuple k v) d2)

encConstraint :: TyConstraint -> Enc -> Enc
encConstraint c e = emitArray encTy c.args (emitArray emitStr c.classFqn e)

decConstraint :: Dec -> DecRes TyConstraint
decConstraint d0 = do
  Tuple classFqn d1 <- decArray decStr d0
  Tuple args d2 <- decArray decTy d1
  Right (Tuple { classFqn, args } d2)

encScheme :: Scheme -> Enc -> Enc
encScheme sc e =
  encTy sc.ty (emitArray encConstraint sc.constraints (emitArray emitStr sc.vars e))

decScheme :: Dec -> DecRes Scheme
decScheme d0 = do
  Tuple vars d1 <- decArray decStr d0
  Tuple constraints d2 <- decArray decConstraint d1
  Tuple ty d3 <- decTy d2
  Right (Tuple { vars, constraints, ty } d3)

encTypeSynInfo :: TypeSynInfo -> Enc -> Enc
encTypeSynInfo s e = encTy s.bodyTy (emitArray emitStr s.vars e)

decTypeSynInfo :: Dec -> DecRes TypeSynInfo
decTypeSynInfo d0 = do
  Tuple vars d1 <- decArray decStr d0
  Tuple bodyTy d2 <- decTy d1
  Right (Tuple { vars, bodyTy } d2)

encCtorInfo :: CtorInfo -> Enc -> Enc
encCtorInfo ci e =
  encScheme ci.scheme
    (encTy ci.resultType
      (emitArray encTy ci.fieldTypes
        (emitArray emitStr ci.typeVars
          (emitArray emitStr ci.fieldNames
            (emitBool ci.isNewtype
              (encCtorType ci.ctorType
                (encQualified ci.ctorName
                  (encQualified ci.typeName e))))))))

decCtorInfo :: Dec -> DecRes CtorInfo
decCtorInfo d0 = do
  Tuple typeName d1 <- decQualified d0
  Tuple ctorName d2 <- decQualified d1
  Tuple ctorType d3 <- decCtorType d2
  Tuple isNewtype d4 <- decBool d3
  Tuple fieldNames d5 <- decArray decStr d4
  Tuple typeVars d6 <- decArray decStr d5
  Tuple fieldTypes d7 <- decArray decTy d6
  Tuple resultType d8 <- decTy d7
  Tuple scheme d9 <- decScheme d8
  Right (Tuple { typeName, ctorName, ctorType, isNewtype, fieldNames, typeVars, fieldTypes, resultType, scheme } d9)

encVarBinding :: VarBinding -> Enc -> Enc
encVarBinding vb e =
  emitMaybe encMeta vb.meta (encQualified vb.qualified (encScheme vb.scheme e))

decVarBinding :: Dec -> DecRes VarBinding
decVarBinding d0 = do
  Tuple scheme d1 <- decScheme d0
  Tuple qualified d2 <- decQualified d1
  Tuple meta d3 <- decMaybe decMeta d2
  Right (Tuple { scheme, qualified, meta } d3)

encFunDep :: ClassFunDep -> Enc -> Enc
encFunDep fd e = emitArray emitInt fd.rhs (emitArray emitInt fd.lhs e)

decFunDep :: Dec -> DecRes ClassFunDep
decFunDep d0 = do
  Tuple lhs d1 <- decArray decInt d0
  Tuple rhs d2 <- decArray decInt d1
  Right (Tuple { lhs, rhs } d2)

encClassInfo :: ClassInfo -> Enc -> Enc
encClassInfo ci e =
  emitArray (\(Tuple k v) e' -> encTy v (emitStr k e')) ci.methods
    (emitArray encConstraint ci.superclasses
      (emitArray encFunDep ci.fundeps
        (emitArray emitStr ci.typeVars
          (emitStr ci.dictCtorName
            (emitStr ci.name
              (encModName ci.modName
                (emitArray emitStr ci.fqn e)))))))

decClassInfo :: Dec -> DecRes ClassInfo
decClassInfo d0 = do
  Tuple fqn d1 <- decArray decStr d0
  Tuple modName d2 <- decModName d1
  Tuple name d3 <- decStr d2
  Tuple dictCtorName d4 <- decStr d3
  Tuple typeVars d5 <- decArray decStr d4
  Tuple fundeps d6 <- decArray decFunDep d5
  Tuple superclasses d7 <- decArray decConstraint d6
  Tuple methods d8 <- decArray decMethod d7
  Right (Tuple { fqn, modName, name, dictCtorName, typeVars, fundeps, superclasses, methods } d8)
  where
  decMethod d = do
    Tuple k d1 <- decStr d
    Tuple v d2 <- decTy d1
    Right (Tuple (Tuple k v) d2)

encInstanceInfo :: InstanceInfo -> Enc -> Enc
encInstanceInfo ii e =
  emitArray encTy ii.args
    (emitArray encConstraint ii.constraints
      (emitArray emitStr ii.typeVars
        (emitArray emitStr ii.classFqn
          (emitStr ii.name
            (encModName ii.modName e)))))

decInstanceInfo :: Dec -> DecRes InstanceInfo
decInstanceInfo d0 = do
  Tuple modName d1 <- decModName d0
  Tuple name d2 <- decStr d1
  Tuple classFqn d3 <- decArray decStr d2
  Tuple typeVars d4 <- decArray decStr d3
  Tuple constraints d5 <- decArray decConstraint d4
  Tuple args d6 <- decArray decTy d5
  Right (Tuple { modName, name, classFqn, typeVars, constraints, args } d6)

encOpInfo :: OpInfo -> Enc -> Enc
encOpInfo oi e =
  encVarBinding oi.targetBinding
    (emitStr oi.targetName
      (encModName oi.targetMod
        (emitInt oi.prec
          (encAssoc oi.assoc e))))

decOpInfo :: Dec -> DecRes OpInfo
decOpInfo d0 = do
  Tuple assoc d1 <- decAssoc d0
  Tuple prec d2 <- decInt d1
  Tuple targetMod d3 <- decModName d2
  Tuple targetName d4 <- decStr d3
  Tuple targetBinding d5 <- decVarBinding d4
  Right (Tuple { assoc, prec, targetMod, targetName, targetBinding } d5)

-- | Public ModuleInterface codec

encodeInterface :: ModuleInterface -> String
encodeInterface iface =
  finishEnc
    (emitStrMap encOpInfo iface.operators
      (emitArray encInstanceInfo iface.instances
        (emitStrMap encClassInfo iface.classes
          (emitStrMap encTypeSynInfo iface.syns
            (emitStrMap (emitArray emitStr) iface.typeCtors
              (emitStrMap (emitArray emitStr) iface.types
                (emitStrMap encCtorInfo iface.ctors
                  (emitStrMap encVarBinding iface.values
                    (encModName iface.moduleName
                      (emit formatVersion emptyEnc))))))))))

decodeInterface :: String -> Either String ModuleInterface
decodeInterface raw = do
  let d0 = mkDec raw
  Tuple ver d1 <- nextRaw d0
  if ver /= formatVersion then Left ("externs version mismatch: " <> ver)
  else do
    Tuple moduleName d2 <- decModName d1
    Tuple values d3 <- decStrMap decVarBinding d2
    Tuple ctors d4 <- decStrMap decCtorInfo d3
    Tuple types d5 <- decStrMap (decArray decStr) d4
    Tuple typeCtors d6 <- decStrMap (decArray decStr) d5
    Tuple syns d7 <- decStrMap decTypeSynInfo d6
    Tuple classes d8 <- decStrMap decClassInfo d7
    Tuple instances d9 <- decArray decInstanceInfo d8
    Tuple operators _ <- decStrMap decOpInfo d9
    Right { moduleName, values, ctors, types, typeCtors, syns, classes, instances, operators }

-- | Public LocalClasses + LocalInstances codec (tiny file loaded for transitive global env)

encNewtypeInfo :: NewtypeInfo -> Enc -> Enc
encNewtypeInfo nt e =
  encTy nt.fieldType
    (emitArray emitStr nt.typeVars
      (emitArray emitStr nt.fqn e))

decNewtypeInfo :: Dec -> DecRes NewtypeInfo
decNewtypeInfo d0 = do
  Tuple fqn d1 <- decArray decStr d0
  Tuple typeVars d2 <- decArray decStr d1
  Tuple fieldType d3 <- decTy d2
  Right (Tuple { fqn, typeVars, fieldType } d3)

encodeLocalInsts :: Array ClassInfo -> Array InstanceInfo -> Array NewtypeInfo -> String
encodeLocalInsts cs is nts =
  finishEnc
    (emitArray encNewtypeInfo nts
      (emitArray encInstanceInfo is
        (emitArray encClassInfo cs
          (emit formatVersion emptyEnc))))

decodeLocalInsts :: String -> Either String CachedInsts
decodeLocalInsts raw = do
  let d0 = mkDec raw
  Tuple ver d1 <- nextRaw d0
  if ver /= formatVersion then Left ("insts version mismatch: " <> ver)
  else do
    Tuple localClasses d2 <- decArray decClassInfo d1
    Tuple localInstances d3 <- decArray decInstanceInfo d2
    Tuple localNewtypes _ <- decArray decNewtypeInfo d3
    Right { localClasses, localInstances, localNewtypes }

-- | Public Manifest codec

encManifestEntry :: ManifestEntry -> Enc -> Enc
encManifestEntry m e =
  emitArray (\(Tuple k v) e' -> emitStr v (emitStr k e')) m.depHashes
    (emitArray emitStr m.deps
      (emitBool m.hasInsts
        (emitStr m.transInstHash
          (emitStr m.ifaceHash
            (emitStr m.sourceHash
              (emitInt m.size
                (emitStr m.mtimeNs
                  (emitStr m.sourcePath
                    (emitStr m.modKey e)))))))))

decManifestEntry :: Dec -> DecRes ManifestEntry
decManifestEntry d0 = do
  Tuple modKey d1 <- decStr d0
  Tuple sourcePath d2 <- decStr d1
  Tuple mtimeNs d3 <- decStr d2
  Tuple size d4 <- decInt d3
  Tuple sourceHash d5 <- decStr d4
  Tuple ifaceHash d6 <- decStr d5
  Tuple transInstHash d7 <- decStr d6
  Tuple hasInsts d8 <- decBool d7
  Tuple deps d9 <- decArray decStr d8
  Tuple depHashes d10 <- decArray decPair d9
  Right (Tuple { modKey, sourcePath, mtimeNs, size, sourceHash, ifaceHash, transInstHash, hasInsts, deps, depHashes } d10)
  where
  decPair d = do
    Tuple k d1 <- decStr d
    Tuple v d2 <- decStr d1
    Right (Tuple (Tuple k v) d2)

encodeManifest :: Array ManifestEntry -> String
encodeManifest entries =
  finishEnc (emitArray encManifestEntry entries (emit formatVersion emptyEnc))

decodeManifest :: String -> Either String (Array ManifestEntry)
decodeManifest raw = do
  let d0 = mkDec raw
  Tuple ver d1 <- nextRaw d0
  if ver /= formatVersion then Left ("manifest version mismatch: " <> ver)
  else do
    Tuple entries _ <- decArray decManifestEntry d1
    Right entries
