#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
MU_BIN="${MU_BIN:-$ROOT/bin/mu}"
if [[ -z "${GOPURS_BIN:-}" ]]; then
  if [[ -x "$ROOT/../gopurs/gopurs/bin/gopurs" ]]; then
    GOPURS_BIN="$ROOT/../gopurs/gopurs/bin/gopurs"
  else
    GOPURS_BIN="$(command -v gopurs 2>/dev/null || echo gopurs)"
  fi
fi
TYPED_PURS="$HOME/.local/bin/purs"

TMP="$(mktemp -d /tmp/mu-test-XXXXXX)"
trap 'rm -rf "$TMP"' EXIT

pass=0
fail=0

ok() {
  echo "  [PASS] $1"
  pass=$((pass + 1))
}

ko() {
  echo "  [FAIL] $1"
  fail=$((fail + 1))
}

run_e2e_single() {
  local name="$1"
  local ex_dir="$2"
  local expected="$3"
  local work="$TMP/$name"
  mkdir -p "$work/src"
  cp -R "$ex_dir/src/"* "$work/src/"
  (cd "$work" && "$MU_BIN" src/Main.purs output >/dev/null 2>&1)
  (cd "$work" && "$GOPURS_BIN" --main Main >/dev/null 2>&1)
  (cd "$work/output" && GOWORK=off GOPROXY=off GOTOOLCHAIN=local go build -o "$work/app" ./main)
  local got
  got="$("$work/app")"
  if [[ "$got" == "$expected" ]]; then
    ok "$name -> $got"
  else
    ko "$name: expected '$expected', got '$got'"
  fi
}

run_e2e_multi() {
  local name="$1"
  local ex_dir="$2"
  local expected="$3"
  shift 3
  local files=("$@")
  local work="$TMP/$name"
  mkdir -p "$work/src"
  cp -R "$ex_dir/src/"* "$work/src/"
  (cd "$work" && "$MU_BIN" compile "${files[@]}" -o output >/dev/null 2>&1)
  (cd "$work" && "$GOPURS_BIN" --main Main >/dev/null 2>&1)
  (cd "$work/output" && GOWORK=off GOPROXY=off GOTOOLCHAIN=local go build -o "$work/app" ./main)
  local got
  got="$("$work/app")"
  if [[ "$got" == "$expected" ]]; then
    ok "$name -> $got"
  else
    ko "$name: expected '$expected', got '$got'"
  fi
}

echo "=== 1. End-to-end: mu -> tcorefn -> gopurs -> Go ==="
run_e2e_single "hello" "$ROOT/examples/hello" "Hello from Mu -> tcorefn -> gopurs -> Go!"
run_e2e_single "adt" "$ROOT/examples/adt" "ok=42 | row=17 | dsum=12 | zsum=12 | eval=42 | nested=99 | even10=true | odd7=true"

if ! grep -rq "Rebox" "$TMP/adt/output/purescript"; then
  ok "adt unboxed Go (0 Rebox in generated Go)"
else
  ko "adt generated unexpected Rebox calls"
fi

# Notice: intentionally pass Main.purs BEFORE Core.purs to verify topological import sorting!
run_e2e_multi "classes (multi-module)" "$ROOT/examples/classes" \
  "rec=(15,20) | listEq=true | doMaybe=42 | doEither=42 | super=same:S#7;diff:#1,#2 | guards=zero/one/many" \
  src/Main.purs src/Core.purs

echo "=== 2. Oracle parity: mu vs typed purs (multi-module + type classes + operators + records) ==="
if [[ -x "$TYPED_PURS" ]]; then
  mkdir -p "$TMP/oracle-purs/src" "$TMP/oracle-mu/src"
  cat << 'EOF' > "$TMP/oracle-purs/src/Effect.purs"
module Effect where
foreign import data Effect :: Type -> Type
EOF
  cat << 'EOF' > "$TMP/oracle-purs/src/DataUnit.purs"
module Data.Unit where
foreign import data Unit :: Type
foreign import unit :: Unit
EOF
  cat << 'EOF' > "$TMP/oracle-purs/src/Lib.purs"
module Lib
  ( Box(..)
  , Point
  , moveX
  , class MyEq
  , myEq
  , (===)
  , class MyShow
  , myShow
  , addInt
  , (+)
  , concatStr
  , (<>)
  ) where

foreign import eqIntImpl :: Int -> Int -> Boolean
foreign import showIntImpl :: Int -> String
foreign import addInt :: Int -> Int -> Int
foreign import concatStr :: String -> String -> String

data Box a = Box a
type Point = { x :: Int, y :: Int }

class MyEq a where
  myEq :: a -> a -> Boolean

class MyEq a <= MyShow a where
  myShow :: a -> String

infix 4 myEq as ===
infixl 6 addInt as +
infixr 5 concatStr as <>

instance myEqInt :: MyEq Int where
  myEq = eqIntImpl

instance myEqBox :: MyEq a => MyEq (Box a) where
  myEq (Box a) (Box b) = a === b

instance myShowInt :: MyShow Int where
  myShow = showIntImpl

moveX :: Int -> Point -> Point
moveX dx p = p { x = p.x + dx }
EOF
  cat << 'EOF' > "$TMP/oracle-purs/src/Lib.go"
package libffi
import "strconv"
func EqIntImpl(a int64, b int64) bool { return a == b }
func ShowIntImpl(n int64) string { return strconv.FormatInt(n, 10) }
func AddInt(a int64, b int64) int64 { return a + b }
func ConcatStr(a string, b string) string { return a + b }
EOF
  cat << 'EOF' > "$TMP/oracle-purs/src/Main.purs"
module Main where

import Effect (Effect)
import Data.Unit (Unit)
import Lib (Box(..), class MyShow, myShow, (===), (+), (<>))
import Lib as L

foreign import printLine :: String -> Effect Unit

checkAndShow :: forall a. MyShow a => a -> a -> String
checkAndShow a b = if a === b then "eq:" <> myShow a else "neq"

main :: Effect Unit
main =
  let
    p = L.moveX 12 { x: 30, y: 7 }
    sameBox = Box 5 === Box 5
    msg = checkAndShow p.x 42 <> "|y=" <> myShow p.y <> "|box=" <> (if sameBox then "true" else "false")
  in
    printLine msg
EOF
  cat << 'EOF' > "$TMP/oracle-purs/src/Main.go"
package mainffi
import "fmt"
func PrintLine(msg string) { fmt.Println(msg) }
EOF
  cat << 'EOF' > "$TMP/oracle-purs/src/DataUnit.go"
package dataunit
var Unit = struct{}{}
EOF
  cp "$TMP/oracle-purs/src/Lib.purs" "$TMP/oracle-mu/src/Lib.purs"
  cp "$TMP/oracle-purs/src/Lib.go" "$TMP/oracle-mu/src/Lib.go"
  cp "$TMP/oracle-purs/src/Main.purs" "$TMP/oracle-mu/src/Main.purs"
  cp "$TMP/oracle-purs/src/Main.go" "$TMP/oracle-mu/src/Main.go"

  (cd "$TMP/oracle-purs" && "$TYPED_PURS" compile src/Effect.purs src/DataUnit.purs src/Lib.purs src/Main.purs --codegen corefn -o output >/dev/null 2>&1)
  (cd "$TMP/oracle-purs" && "$GOPURS_BIN" --main Main >/dev/null 2>&1)
  (cd "$TMP/oracle-purs/output" && GOWORK=off GOPROXY=off GOTOOLCHAIN=local go build -o "$TMP/oracle-purs/app" ./main)
  purs_out="$("$TMP/oracle-purs/app")"

  (cd "$TMP/oracle-mu" && "$MU_BIN" compile src/Main.purs src/Lib.purs -o output >/dev/null 2>&1)
  (cd "$TMP/oracle-mu" && "$GOPURS_BIN" --main Main >/dev/null 2>&1)
  (cd "$TMP/oracle-mu/output" && GOWORK=off GOPROXY=off GOTOOLCHAIN=local go build -o "$TMP/oracle-mu/app" ./main)
  mu_out="$("$TMP/oracle-mu/app")"

  if [[ "$mu_out" == "$purs_out" && "$mu_out" == "eq:42|y=7|box=true" ]]; then
    ok "oracle parity: mu ($mu_out) == typed purs ($purs_out)"
  else
    ko "oracle parity mismatch: mu='$mu_out' vs purs='$purs_out'"
  fi
fi

echo "=== 3. Negative typechecking & module tests (must reject) ==="
expect_reject() {
  local name="$1"
  local pattern="$2"
  local src="$3"
  local file="$TMP/$name.purs"
  printf "%s\n" "$src" > "$file"
  local err
  if err="$("$MU_BIN" "$file" "$TMP/neg-out" 2>&1)"; then
    ko "$name: unexpectedly succeeded"
  elif echo "$err" | grep -q "$pattern"; then
    ok "$name rejected ($pattern)"
  else
    ko "$name: rejected with unexpected message: $err"
  fi
}

expect_reject "type-mismatch" "cannot unify String with Int" \
  $'module Bad where\nx :: Int\nx = "nope"'

expect_reject "occurs-check" "infinite type" \
  $'module Bad where\nomega x = x x'

expect_reject "rigid-escape" "cannot unify a with Int" \
  $'module Bad where\nbad :: forall a. a -> Int\nbad x = x'

expect_reject "rigid-swap" "cannot unify b with a" \
  $'module Bad where\nbad :: forall a b. a -> b -> a\nbad x y = y'

expect_reject "missing-row-field" "missing required fields" \
  $'module Bad where\ngetZ r = r.z\nval = getZ { x: 1 }'

expect_reject "ctor-arity" "expects 1 argument" \
  $'module Bad where\ndata Box a = Box a\nf b = case b of\n  Box x y -> x'

expect_reject "unknown-ident" "unknown identifier" \
  $'module Bad where\nx = nope'

expect_reject "cyclic-synonym" "cyclic type synonym" \
  $'module Bad where\ntype A = B\ntype B = A\nx :: A\nx = 1'

expect_reject "branch-mismatch" "cannot unify Int with String" \
  $'module Bad where\ndata B = T | F\nx = case T of\n  T -> 1\n  F -> "two"'

expect_reject "missing-instance" "no type class instance found" \
  $'module Bad where\nclass Foo a where\n  foo :: a -> Int\nx = foo "str"'

expect_reject "missing-method" "missing method" \
  $'module Bad where\nclass Foo a where\n  foo :: a -> Int\ninstance fooInt :: Foo Int where'

expect_reject "non-assoc-op" "ambiguous/non-associative operator precedence" \
  $'module Bad where\nforeign import eqI :: Int -> Int -> Boolean\ninfix 4 eqI as ===\nx = 1 === 2 === 3'

expect_reject "unknown-op" "unknown operator" \
  $'module Bad where\nx = 1 +++ 2'

expect_reject "non-exhaustive-adt" "PartialCase" \
  $'module Bad where\ndata Color = Red | Green | Blue\nf :: Color -> Int\nf c = case c of\n  Red -> 1\n  Green -> 2'

expect_reject "non-exhaustive-bool" "PartialCase" \
  $'module Bad where\nf :: Boolean -> Int\nf b = case b of\n  true -> 1'

# Partial constraint allows partial pattern matching, and redundant branch emits RedundantPattern warning in --json-errors
cat << 'EOF' > "$TMP/ExhWarn.purs"
module ExhWarn where
data Color = Red | Green
fPartial :: Partial => Color -> Int
fPartial Red = 1
fRedundant :: Color -> Int
fRedundant c = case c of
  Red -> 1
  Green -> 2
  _ -> 3
EOF
json_warn_out="$("$MU_BIN" purs compile "$TMP/ExhWarn.purs" -o "$TMP/exh-warn-out" --json-errors 2>&1)"
if echo "$json_warn_out" | grep -q '"errorCode":"RedundantPattern"' && echo "$json_warn_out" | grep -q '"errors":\[\]'; then
  ok "exhaustivity: Partial accepted + RedundantPattern emitted in --json-errors"
else
  ko "exhaustivity warning/Partial check failed: $json_warn_out"
fi

# Cyclic module import test
printf "module CycA where\nimport CycB\na = 1\n" > "$TMP/CycA.purs"
printf "module CycB where\nimport CycA\nb = 2\n" > "$TMP/CycB.purs"
if err="$("$MU_BIN" compile "$TMP/CycA.purs" "$TMP/CycB.purs" -o "$TMP/neg-out" 2>&1)"; then
  ko "cyclic-import: unexpectedly succeeded"
elif echo "$err" | grep -q "cyclic module import"; then
  ok "cyclic-import rejected (cyclic module import)"
else
  ko "cyclic-import: unexpected message: $err"
fi

echo "=== 4. M7.1 tcorefn JSON contract regression (TAST v1/v2/v3 + early cutoff) ==="
mkdir -p "$TMP/json-contract/src"
cat << 'EOF' > "$TMP/json-contract/src/Base.purs"
module Base where

foreign import addInt :: Int -> Int -> Int

data MaybeInt = NoInt | SomeInt Int

newtype Label = Label String
data TagBox = TagBox Label

class Wrap a where
  wrapVal :: a -> Int

instance wrapInt :: Wrap Int where
  wrapVal x = x

type OrderedRec r = { z :: Int, a :: String, m :: Boolean | r }

useWrap :: forall a. Wrap a => a -> Int
useWrap x = wrapVal x

sampleRec :: OrderedRec ()
sampleRec = { z: 1, a: "hi", m: true }

helper :: Int -> Int
helper x = addInt x 1
EOF
cat << 'EOF' > "$TMP/json-contract/src/User.purs"
module User where

import Base (MaybeInt(..), useWrap, helper, sampleRec)

run :: Int
run = case SomeInt (helper (useWrap sampleRec.z)) of
  SomeInt n -> n
  NoInt -> 0
EOF
(cd "$TMP/json-contract" && "$MU_BIN" compile src/Base.purs src/User.purs -o output >/dev/null 2>&1)
if python3 - "$TMP/json-contract/output" <<'PY'
import json, sys
from pathlib import Path

out = Path(sys.argv[1])
base = json.loads((out / "Base/corefn.json").read_text())
user = json.loads((out / "User/corefn.json").read_text())

required_top = ["builtWith", "comments", "sourceSpan", "moduleName", "modulePath", "imports", "exports", "reExports", "foreign", "foreignAnnotations", "typeTable", "dataDecls", "classDecls", "decls"]
for name, doc in [("Base", base), ("User", user)]:
    for k in required_top:
        assert k in doc, f"{name} missing {k}"

# dataDecls & classDecls (TAST v1/v2) + newtype unwrapping (TAST parity with Haskell simplifyType)
assert any(d["name"] == "MaybeInt" and len(d["constructors"]) == 2 for d in base["dataDecls"]), "missing MaybeInt in dataDecls"
tagbox = next((d for d in base["dataDecls"] if d["name"] == "TagBox"), None)
assert tagbox is not None and len(tagbox["constructors"]) == 1, "missing TagBox in dataDecls"
tag_field_idx = tagbox["constructors"][0]["fields"][0]
tag_field_ty = base["typeTable"][tag_field_idx] if isinstance(tag_field_idx, int) else tag_field_idx
assert tag_field_ty == {"type": "String"}, f"expected newtype Label field to unwrap to String, got {tag_field_ty}"
assert any(c["name"] == "Wrap" and len(c["methods"]) == 1 for c in base["classDecls"]), "missing Wrap in classDecls"
assert "addInt" in base["foreign"] and "addInt" in base["foreignAnnotations"], "missing foreignAnnotations"

# Ordered Row preservation & ConstrainedType in typeTable (TAST v2)
tt = base["typeTable"]
rows = [t for t in tt if isinstance(t, dict) and t.get("type") == "Row" and len(t.get("fields", [])) == 3]
assert any([f["label"] for f in r["fields"]] == ["z", "a", "m"] for r in rows), f"row order not preserved: {rows}"
assert any(isinstance(t, dict) and t.get("type") == "ConstrainedType" for t in tt), "missing ConstrainedType"

# TypeApp at polymorphic call site in User (TAST v3)
def has_type_app(node):
    if isinstance(node, dict):
        if node.get("type") == "TypeApp":
            return True
        return any(has_type_app(v) for v in node.values())
    if isinstance(node, list):
        return any(has_type_app(v) for v in node)
    return False
assert has_type_app(user["decls"]), "missing TypeApp in User decls"

# bindingUsage & variableUse (M8.1 CoreFn Usage parity)
def has_key(node, target):
    if isinstance(node, dict):
        if target in node:
            return True
        return any(has_key(v, target) for v in node.values())
    if isinstance(node, list):
        return any(has_key(v, target) for v in node)
    return False
assert has_key(base["decls"], "bindingUsage"), "missing bindingUsage in Base decls"
assert has_key(base["decls"], "variableUse"), "missing variableUse in Base decls"
PY
then
  ok "tcorefn JSON schema v1/v2/v3 (typeTable, dataDecls, classDecls, TypeApp, ConstrainedType, ordered Row, foreignAnnotations)"
else
  ko "tcorefn JSON schema regression failed"
fi

# Verify early cutoff: body-only literal change in Base rewrites Base/corefn.json without touching User/corefn.json
user_mtime_before="$(stat -f '%m.%N' "$TMP/json-contract/output/User/corefn.json" 2>/dev/null || stat -c '%Y.%N' "$TMP/json-contract/output/User/corefn.json")"
sleep 0.05
sed -i.bak 's/addInt x 1/addInt x 2/' "$TMP/json-contract/src/Base.purs" && rm -f "$TMP/json-contract/src/Base.purs.bak"
(cd "$TMP/json-contract" && "$MU_BIN" compile src/Base.purs src/User.purs -o output >/dev/null 2>&1)
user_mtime_after="$(stat -f '%m.%N' "$TMP/json-contract/output/User/corefn.json" 2>/dev/null || stat -c '%Y.%N' "$TMP/json-contract/output/User/corefn.json")"
if [[ "$user_mtime_before" == "$user_mtime_after" ]] && grep -q '"value":2' "$TMP/json-contract/output/Base/corefn.json"; then
  ok "tcorefn JSON early cutoff (Base updated, User untouched)"
else
  ko "tcorefn JSON early cutoff failed ($user_mtime_before vs $user_mtime_after)"
fi

echo "=== 5. M7.2 / M11 Mu.Api zero-FFI isolation, pure compileSourcesInMemory & custom MuHost ==="
if python3 - "$ROOT/src" <<'PY'
import re, sys
from pathlib import Path

src_root = Path(sys.argv[1])
mod_files = {}
for p in src_root.rglob("*.purs"):
    rel = p.relative_to(src_root).with_suffix("")
    mod_name = ".".join(rel.parts)
    mod_files[mod_name] = p

visited = set()
stack = ["Mu.Api"]
forbidden = []
while stack:
    m = stack.pop()
    if m in visited or m not in mod_files:
        continue
    visited.add(m)
    text = mod_files[m].read_text()
    for line in text.splitlines():
        match = re.match(r"^\s*import\s+([A-Z][A-Za-z0-9_.]*)", line)
        if not match:
            continue
        dep = match.group(1)
        if dep == "Mu.FFI.Host" or dep == "Mu.Host.Default" or dep.startswith("Mu.Host.Default."):
            forbidden.append((m, dep))
        if dep in mod_files and dep not in visited:
            stack.append(dep)

assert "Mu.Driver" in visited and "Mu.Check" in visited and "Mu.CoreFn.ToJson" in visited, f"incomplete graph: {visited}"
assert not forbidden, f"Mu.Api transitively imports forbidden host FFI modules: {forbidden}"
PY
then
  ok "M11 Mu.Api transitive import graph has 0 imports of Mu.FFI.Host / Mu.Host.Default"
else
  ko "M11 Mu.Api transitive FFI isolation check failed"
fi

if ! grep -rn "gopurs_runtime" "$ROOT/src/" >/dev/null 2>&1 \
  && GOWORK=off GO111MODULE=off GOTOOLCHAIN=local go vet "$ROOT/src/Mu/FFI/Host.go" >/dev/null 2>&1; then
  ok "Host FFI hygiene: src/ has 0 gopurs_runtime refs and src/Mu/FFI/Host.go passes standalone go vet"
else
  ko "Host FFI hygiene failed: gopurs_runtime leaked into src/ or src/Mu/FFI/Host.go failed standalone go vet"
fi

mkdir -p "$TMP/api-consumer/src" "$TMP/api-consumer/proj"
ln -s "$ROOT/src" "$TMP/api-consumer/mu-src"
ln -s "$ROOT/bootstrap" "$TMP/api-consumer/bootstrap"
cat << 'EOF' > "$TMP/api-consumer/proj/A.purs"
module A where
data Box = Box Int
class Id a where
  idVal :: a -> a
instance idInt :: Id Int where
  idVal x = x
val :: Int
val = idVal 41
EOF
cat << 'EOF' > "$TMP/api-consumer/proj/B.purs"
module B where
import A (Box(..), val)
answer :: Box
answer = Box val
EOF
mkdir -p "$TMP/api-consumer/proj-test"
cat << 'EOF' > "$TMP/api-consumer/proj-test/TMain.purs"
module TMain where
import A (val)
testVal :: Int
testVal = val
EOF
cat << 'EOF' > "$TMP/api-consumer/src/Main.purs"
module Main where

import Prelude
import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl)
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Effect (Effect)
import Mu.Api (PruneFilter, compileFilesStreamingWithHost, compileFilesWithHost, compileSourcesInMemory, defaultCompileOptions, mkMuHost, moduleToJson)
import Mu.FFI.Host as Host
import Mu.Host.Default.ToJson as FastToJson

selectRoot :: String -> Array { name :: String, path :: String, depsCsv :: String } -> Effect (Set String)
selectRoot root nodes =
  if Array.any (\n -> n.name == root) nodes then
    pure (Set.insert root (Set.singleton "A"))
  else
    pure Set.empty

selectAll :: Array { name :: String, path :: String, depsCsv :: String } -> Effect (Set String)
selectAll nodes =
  pure (foldl (\s n -> Set.insert n.name s) Set.empty nodes)

mkPrune :: String -> (Array { name :: String, path :: String, depsCsv :: String } -> Effect (Set String)) -> Maybe PruneFilter
mkPrune scopeKey sel = Just { scopeKey, select: sel }

main :: Effect Unit
main = do
  let
    memRes = compileSourcesInMemory
      [ { path: "B.purs", source: "module B where\nimport A (Box(..), x, f, h, nz, pz, msg)\ny = case Box x of\n  Box n -> n\n" }
      , { path: "A.purs", source: "module A where\ndata Box = Box Int\nx = 1\nf = 3.25e1\nh = 0x2a\nnz = -0.0\npz = 0.0\nmsg = \"hi\\nμ→ok\"\n" }
      ]
  case memRes of
    Left errs -> do
      Host.printErrLine ("mem err: " <> Host.joinStrings "; " (map (\e -> e.message) errs))
      Host.exitCode 1
    Right memMods -> do
      let
        jsonParity =
          Array.all (\m -> moduleToJson m.coreModule == FastToJson.moduleToJson m.coreModule) memMods
        -- Build a minimal custom MuHost using mkMuHost (pure sequential parMap/runDag/purePerfOps/dir-pack)
        customHost = mkMuHost
          { expandGlobs: Host.expandGlobs
          , readTextFile: Host.readTextFile
          , writeTextFile: Host.writeTextFile
          , statFile: \p -> do
              xs <- Host.statFilesPar [ p ]
              pure case Array.head xs of
                Just st -> st
                Nothing -> { path: p, exists: false, mtimeNs: "", size: 0 }
          , mkdirAll: Host.mkdirAll
          , fileExists: Host.fileExists
          , sha256Hex: Host.sha256Hex
          , printLine: Host.printLine
          , printErrLine: Host.printErrLine
          }
        opts = (defaultCompileOptions "api-out") { emitCoreFnJson = false, quiet = true }
      res1 <- compileFilesStreamingWithHost customHost opts [ "proj/B.purs", "proj/A.purs" ] (\lvl -> Host.printLine ("level:" <> Host.joinStrings "," (map (\m -> m.modKey) lvl)))
      case res1 of
        Left errs -> do
          Host.printErrLine ("stream1 err: " <> Host.joinStrings "; " (map (\e -> e.message) errs))
          Host.exitCode 1
        Right r1 -> do
          res2 <- compileFilesStreamingWithHost customHost opts [ "proj/B.purs", "proj/A.purs" ] (\lvl -> Host.printLine ("level2:" <> Host.joinStrings "," (map (\m -> m.modKey) lvl)))
          case res2 of
            Left errs -> do
              Host.printErrLine ("stream2 err: " <> Host.joinStrings "; " (map (\e -> e.message) errs))
              Host.exitCode 1
            Right r2 -> do
              -- Test .mu-cache prune-scope + source-set invalidation across root changes
              let pOpts = (defaultCompileOptions "prune-out") { emitCoreFnJson = false, quiet = true }
              pr1 <- compileFilesWithHost customHost (pOpts { pruneFilter = mkPrune "TMain" (selectRoot "TMain") }) [ "proj/A.purs", "proj/B.purs" ]
              pr2 <- compileFilesWithHost customHost (pOpts { pruneFilter = mkPrune "TMain" (selectRoot "TMain") }) [ "proj/A.purs", "proj/B.purs", "proj-test/TMain.purs" ]
              pr3 <- compileFilesWithHost customHost (pOpts { pruneFilter = mkPrune "TMain" (selectRoot "TMain") }) [ "proj/A.purs", "proj/B.purs", "proj-test/TMain.purs" ]
              pr4 <- compileFilesWithHost customHost (pOpts { pruneFilter = mkPrune "TMain" (selectRoot "TMain") }) [ "proj/A.purs", "proj-test/TMain.purs" ]
              pr5 <- compileFilesWithHost customHost (pOpts { pruneFilter = mkPrune "B" (selectRoot "B") }) [ "proj/A.purs", "proj/B.purs" ]
              pr6 <- compileFilesWithHost customHost (pOpts { pruneFilter = mkPrune "B" selectAll }) [ "proj/A.purs", "proj/B.purs", "proj-test/TMain.purs" ]
              -- Test explicit Just { scopeKey: "", select } never conflates with Nothing fast-exit or samePruneScope
              let ekOpts = (defaultCompileOptions "empty-key-out") { emitCoreFnJson = false, quiet = true }
              ek1 <- compileFilesWithHost customHost ekOpts [ "proj/A.purs", "proj/B.purs" ]
              ek2 <- compileFilesWithHost customHost (ekOpts { pruneFilter = mkPrune "" (\_ -> pure (Set.singleton "A")) }) [ "proj/A.purs", "proj/B.purs" ]
              ek3 <- compileFilesWithHost customHost (ekOpts { pruneFilter = mkPrune "" (selectRoot "B") }) [ "proj/A.purs", "proj/B.purs" ]
              ek4 <- compileFilesWithHost customHost (ekOpts { pruneFilter = mkPrune "" (\_ -> pure (Set.singleton "A")) }) [ "proj/A.purs", "proj/B.purs" ]
              case pr1, pr2, pr3, pr4, pr5, pr6, ek1, ek2, ek3, ek4 of
                Right a1, Right a2, Right a3, Right a4, Right a5, Right a6, Right e1, Right e2, Right e3, Right e4 ->
                  Host.printLine
                    ( "mem=" <> show (Array.length memMods)
                      <> "|parity=" <> show jsonParity
                      <> "|c1=" <> show (Array.length r1.compiled)
                      <> "|k1=" <> show (Array.length r1.cachedKeys)
                      <> "|c2=" <> show (Array.length r2.compiled)
                      <> "|k2=" <> show (Array.length r2.cachedKeys)
                      <> "|p1=" <> show (Array.length a1.compiled) <> ":" <> show (Array.length a1.moduleEntries)
                      <> "|p2=" <> show (Array.length a2.compiled) <> ":" <> show (Array.length a2.cachedKeys) <> ":" <> show (Array.any (\e -> e.name == "TMain") a2.moduleEntries)
                      <> "|p3=" <> show (Array.length a3.compiled) <> ":" <> show (Array.length a3.cachedKeys)
                      <> "|p4=" <> show (Array.length a4.compiled) <> ":" <> show (Array.length a4.cachedKeys)
                      <> "|p5=" <> show (Array.length a5.compiled) <> ":" <> show (Array.length a5.cachedKeys)
                      <> "|p6=" <> show (Array.any (\e -> e.name == "TMain") a6.moduleEntries)
                      <> "|ek=" <> show (Array.length e1.moduleEntries)
                        <> ":" <> Host.joinStrings "," (map (\e -> e.name) e2.moduleEntries)
                        <> ":" <> show (Array.length e3.moduleEntries)
                        <> ":" <> Host.joinStrings "," (map (\e -> e.name) e4.moduleEntries)
                    )
                _, _, _, _, _, _, _, _, _, _ -> do
                  Host.printErrLine "prune-scope check failed"
                  Host.exitCode 1
EOF
API_SRCS=()
while IFS= read -r f; do
  API_SRCS+=("$f")
done < <(cd "$TMP/api-consumer" && find bootstrap/lib/ mu-src/ -name '*.purs' | sed 's|//|/|g' | sort)
API_SRCS+=("src/Main.purs")
(cd "$TMP/api-consumer" && "$MU_BIN" compile "${API_SRCS[@]}" -o output >/dev/null 2>&1)
(cd "$TMP/api-consumer" && "$GOPURS_BIN" --dev --main Main >/dev/null 2>&1)
(cd "$TMP/api-consumer/output" && GOWORK=off GOPROXY=off GOTOOLCHAIN=local go build -o "$TMP/api-consumer/app" ./main)
api_out="$(cd "$TMP/api-consumer" && "$TMP/api-consumer/app")"
json_count="$(find "$TMP/api-consumer/api-out" -name 'corefn.json' 2>/dev/null | wc -l | tr -d ' ')"
expected_api=$'level:A\nlevel:B\nmem=2|parity=true|c1=2|k1=0|c2=0|k2=2|p1=2:2|p2=1:1:true|p3=0:2|p4=0:2|p5=1:1|p6=true|ek=2:A:2:A'
if [[ "$api_out" == "$expected_api" && "$json_count" == "0" ]]; then
  ok "Mu.Api pure in-memory + pure/fast ToJson bit-for-bit parity + custom mkMuHost streaming + .mu-cache prune-scope invalidation"
else
  ko "Mu.Api consumer failed: out='$api_out' expected='$expected_api' json_count=$json_count"
fi

echo "=== 6. M8.2 Exhaustivity, RedundantPattern & Multi-clause Pattern Guards ==="
mkdir -p "$TMP/exhaustivity/src"
cat << 'EOF' > "$TMP/exhaustivity/src/PartialBad.purs"
module PartialBad where
data Color = Red | Green | Blue
toNum :: Color -> Int
toNum Red = 1
toNum Green = 2
EOF
partial_json="$("$MU_BIN" compile --json-errors "$TMP/exhaustivity/src/PartialBad.purs" -o "$TMP/exhaustivity/out-bad" 2>&1 || true)"
if python3 - "$partial_json" <<'PY'
import json, sys
doc = json.loads(sys.argv[1])
errs = doc.get("errors", [])
assert len(errs) >= 1, f"expected >=1 error, got {doc}"
assert any(e.get("errorCode") == "PartialCase" and "Blue" in e.get("message", "") for e in errs), f"unexpected errors: {errs}"
PY
then
  ok "M8.2 PartialCase detected with missing constructor & --json-errors"
else
  ko "M8.2 PartialCase detection failed: $partial_json"
fi

cat << 'EOF' > "$TMP/exhaustivity/src/RedundantWarn.purs"
module RedundantWarn where
data Color = Red | Green
toNum :: Color -> Int
toNum Red = 1
toNum Green = 2
toNum _ = 3
EOF
red_json="$("$MU_BIN" compile --json-errors "$TMP/exhaustivity/src/RedundantWarn.purs" -o "$TMP/exhaustivity/out-warn" 2>/dev/null)"
if python3 - "$red_json" <<'PY'
import json, sys
doc = json.loads(sys.argv[1])
assert doc.get("errors") == [], f"expected 0 errors, got {doc}"
warns = doc.get("warnings", [])
assert any(w.get("errorCode") == "RedundantPattern" for w in warns), f"expected RedundantPattern warning, got {warns}"
PY
then
  ok "M8.2 RedundantPattern warning emitted cleanly"
else
  ko "M8.2 RedundantPattern warning failed: $red_json"
fi

cat << 'EOF' > "$TMP/exhaustivity/src/GuardsMain.purs"
module Main where
import Prelude
import Data.Maybe (Maybe(..))
import Effect (Effect)
import Mu.FFI.Host as Host

data Item = Pair Int (Maybe Int) | Single Int

-- Multi-clause with fallible pattern guard falling through to clause 2, plus single-clause `otherwise`
extract :: Item -> Int
extract (Pair a mb) | Just b <- mb, b > 10 = a + b
extract (Pair a _) = a
extract (Single n)
  | n > 0 = n * 2
  | otherwise = 0

main :: Effect Unit
main = do
  Host.printLine
    ( show (extract (Pair 3 (Just 20)))
      <> "," <> show (extract (Pair 3 (Just 5)))
      <> "," <> show (extract (Pair 3 Nothing))
      <> "," <> show (extract (Single 4))
      <> "," <> show (extract (Single (0 - 1)))
    )
EOF
G_SRCS=()
while IFS= read -r f; do
  G_SRCS+=("$f")
done < <(find "$ROOT/bootstrap/lib" -name '*.purs' | sort)
G_SRCS+=("$ROOT/src/Mu/Pure.purs" "$ROOT/src/Mu/CoreFn/Types.purs" "$ROOT/src/Mu/Host.purs" "$ROOT/src/Mu/FFI/Host.purs" "$TMP/exhaustivity/src/GuardsMain.purs")
(cd "$TMP/exhaustivity" && "$MU_BIN" compile "${G_SRCS[@]}" -o output >/dev/null 2>&1)
(cd "$TMP/exhaustivity" && "$GOPURS_BIN" --dev --main Main >/dev/null 2>&1)
(cd "$TMP/exhaustivity/output" && GOWORK=off GOPROXY=off GOTOOLCHAIN=local go build -o "$TMP/exhaustivity/app" ./main)
g_out="$("$TMP/exhaustivity/app")"
if [[ "$g_out" == "23,3,3,8,0" ]]; then
  ok "M8.2 multi-clause pattern-guard fallthrough + otherwise runtime & exhaustivity ($g_out)"
else
  ko "M8.2 pattern-guard runtime failed: got '$g_out', expected '23,3,3,8,0'"
fi

echo "=== 7. M8.3 Structured Diagnostics, Essential Warnings & --censor-codes ==="
mkdir -p "$TMP/m83/src"
cat << 'EOF' > "$TMP/m83/src/DepA.purs"
module DepA (Foo(..), helperA, unusedVal) where
data Foo = MkFoo Int | MkBar Int
helperA :: Int -> Int
helperA x = x
unusedVal :: Int
unusedVal = 0
EOF
cat << 'EOF' > "$TMP/m83/src/DepB.purs"
module DepB (valB) where
valB :: Int
valB = 1
EOF
cat << 'EOF' > "$TMP/m83/src/WarnAll.purs"
module WarnAll where
import DepA (Foo(MkFoo, MkBar), helperA, unusedVal)
import DepB as B
import DepB
import DepB

wildFn :: _ -> Int
wildFn x = helperA x

shadowAndUnused :: Int -> Int
shadowAndUnused x =
  let
    dead = 99
    f x = case MkFoo x of
      MkFoo n -> n
      MkBar n -> n
  in f x
EOF
m83_json="$("$MU_BIN" compile --json-errors "$TMP/m83/src/DepA.purs" "$TMP/m83/src/DepB.purs" "$TMP/m83/src/WarnAll.purs" -o "$TMP/m83/out-warn" 2>/dev/null)"
if python3 - "$m83_json" <<'PY'
import json, sys
doc = json.loads(sys.argv[1])
assert doc.get("errors") == [], f"expected 0 errors, got {doc}"
codes = {w["errorCode"] for w in doc.get("warnings", [])}
expected = {
    "UnusedImport",
    "UnusedExplicitImport",
    "DuplicateImport",
    "ShadowedName",
    "UnusedName",
    "WildcardInferredType",
}
missing = expected - codes
assert not missing, f"missing warning codes: {missing} (got {codes})"
for w in doc["warnings"]:
    assert w.get("position") is not None and w["position"]["startLine"] > 0, f"missing position in {w}"
    assert w.get("moduleName") == "WarnAll", f"unexpected moduleName in {w}"
PY
then
  ok "M8.3 warnings emitted with exact spans (UnusedImport, UnusedExplicitImport, DuplicateImport, ShadowedName, UnusedName, WildcardInferredType)"
else
  ko "M8.3 warnings check failed: $m83_json"
fi

# UnusedDctorExplicitImport (type Foo used, MkFoo used, MkBar unused)
cat << 'EOF' > "$TMP/m83/src/DctorWarn.purs"
module DctorWarn where
import DepA (Foo(MkFoo, MkBar))
mk :: Int -> Foo
mk n = MkFoo n
EOF
dctor_json="$("$MU_BIN" compile --json-errors "$TMP/m83/src/DepA.purs" "$TMP/m83/src/DctorWarn.purs" -o "$TMP/m83/out-dctor" 2>/dev/null)"
if python3 - "$dctor_json" <<'PY'
import json, sys
doc = json.loads(sys.argv[1])
codes = [w["errorCode"] for w in doc.get("warnings", [])]
assert "UnusedDctorExplicitImport" in codes, f"expected UnusedDctorExplicitImport, got {codes}"
PY
then
  ok "M8.3 UnusedDctorExplicitImport emitted cleanly"
else
  ko "M8.3 UnusedDctorExplicitImport failed: $dctor_json"
fi

# --censor-codes filters out censored warnings & --strict fails on uncensored warnings
censored_json="$("$MU_BIN" compile --json-errors --censor-codes=UnusedDctorExplicitImport "$TMP/m83/src/DepA.purs" "$TMP/m83/src/DctorWarn.purs" -o "$TMP/m83/out-censor" 2>/dev/null)"
if python3 - "$censored_json" <<'PY'
import json, sys
doc = json.loads(sys.argv[1])
assert doc["warnings"] == [] and doc["errors"] == [], f"expected empty warnings/errors, got {doc}"
PY
then
  ok "M8.3 --censor-codes filters warnings cleanly"
else
  ko "M8.3 --censor-codes failed: $censored_json"
fi

if "$MU_BIN" compile --json-errors --strict "$TMP/m83/src/DepA.purs" "$TMP/m83/src/DctorWarn.purs" -o "$TMP/m83/out-strict" >/dev/null 2>&1; then
  ko "M8.3 --strict unexpectedly succeeded with warnings"
else
  ok "M8.3 --strict rejects uncensored warnings"
fi

# Structured error code & position for type error in --json-errors
cat << 'EOF' > "$TMP/m83/src/TypeBad.purs"
module TypeBad where
x :: Int
x = "oops"
EOF
type_json="$("$MU_BIN" compile --json-errors "$TMP/m83/src/TypeBad.purs" -o "$TMP/m83/out-typebad" 2>/dev/null || true)"
if python3 - "$type_json" <<'PY'
import json, sys
doc = json.loads(sys.argv[1])
errs = doc.get("errors", [])
assert len(errs) == 1, f"expected 1 error, got {doc}"
e = errs[0]
assert e["errorCode"] == "TypesDoNotUnify", f"expected TypesDoNotUnify, got {e}"
assert e["moduleName"] == "TypeBad", f"expected TypeBad, got {e}"
assert e["position"] is not None and e["position"]["startLine"] == 3, f"expected line 3, got {e}"
PY
then
  ok "M8.3 structured TypesDoNotUnify JSON error with exact line/col & moduleName"
else
  ko "M8.3 structured type error check failed: $type_json"
fi

echo "=== 8. Local class synonyms & CFTypeLam higher-kinded types ==="
mkdir -p "$TMP/local-class-syn/src"
cat << 'EOF' > "$TMP/local-class-syn/src/Main.purs"
module Main where

class Scale p where
  scale :: forall a. Int -> p a a -> p a a

type Transform s t a b = forall p. Scale p => p a b -> p s t

newtype Wrap a b = Wrap (a -> b)

instance scaleWrap :: Scale Wrap where
  scale _ w = w

applyWrap :: forall a b. Wrap a b -> a -> b
applyWrap (Wrap f) = f

idTransform :: forall a. Transform a a a a
idTransform p = p

newtype TagBox a b = TagBox (a -> b)

runBox :: forall a b. TagBox a b -> a -> b
runBox (TagBox f) = f

result :: Int
result = applyWrap (idTransform (Wrap (\x -> x))) 42
EOF
if "$MU_BIN" compile "$TMP/local-class-syn/src/Main.purs" -o "$TMP/local-class-syn/out" >/dev/null 2>&1; then
  ok "local class constraining same-module type synonym compiles cleanly"
else
  ko "local class constraining same-module type synonym failed to compile"
fi

if python3 - "$TMP/local-class-syn/out/Main/corefn.json" <<'PY'
import json, sys
doc = json.load(open(sys.argv[1]))
assert doc["moduleName"] == ["Main"]
tt = doc["typeTable"]
decls = {d["identifier"]: d for d in doc["decls"] if d.get("bindType") == "NonRec"}
assert "idTransform" in decls
def collect(tid, seen):
    if tid is None or tid in seen or not isinstance(tid, int):
        return []
    seen.add(tid)
    node = tt[tid]
    out = [node]
    for k in ("body", "ret", "row", "tail", "constructor", "elem"):
        if isinstance(node.get(k), int):
            out.extend(collect(node[k], seen))
    for k in ("args",):
        for a in node.get(k, []) or []:
            if isinstance(a, int):
                out.extend(collect(a, seen))
    for c in node.get("constraints", []) or []:
        for a in c.get("args", []) or []:
            if isinstance(a, int):
                out.extend(collect(a, seen))
    for f in node.get("fields", []) or []:
        if isinstance(f.get("type"), int):
            out.extend(collect(f["type"], seen))
    return out
nodes = collect(decls["idTransform"]["annotation"]["type"], set())
text = json.dumps(nodes)
assert "Scale" in text, f"expected local class Scale in idTransform type, got {text}"
PY
then
  ok "local class synonym preserves class constraint in corefn.json"
else
  ko "local class synonym corefn.json check failed"
fi

echo "=== 16. Capture-avoiding intermediate TypeApp annotations (zonkInstVar) ==="
mkdir -p "$TMP/capture-avoid/src"
cat << 'EOF' > "$TMP/capture-avoid/src/Main.purs"
module Main where

data Box a = Box a

flipFn :: forall a b c. (a -> b -> c) -> b -> a -> c
flipFn f y x = f x y

putBox :: forall a. a -> Box a -> Box a
putBox x _ = Box x

useFlip :: forall b. Box b -> b -> Box b
useFlip = flipFn putBox
EOF
if "$MU_BIN" compile "$TMP/capture-avoid/src/Main.purs" -o "$TMP/capture-avoid/out" >/dev/null 2>&1; then
  if python3 - "$TMP/capture-avoid/out/Main/corefn.json" <<'PY'
import json, sys
doc = json.load(open(sys.argv[1]))
tt = doc["typeTable"]
decls = {d["identifier"]: d for d in doc["decls"] if d.get("bindType") == "NonRec"}
expr = decls["useFlip"]["expression"]
# Walk intermediate TypeApp nodes on flipFn and verify none binds "b" while
# also referring to the free rigid "b" from useFlip's scope.
def walk(e):
    if not isinstance(e, dict):
        return
    if e.get("type") == "TypeApp":
        tid = e.get("annotation", {}).get("type")
        if isinstance(tid, int):
            node = tt[tid]
            if node.get("type") == "ForAll":
                vars_list = node.get("vars", [])
                body = tt[node["body"]]
                if body.get("type") == "Func" and len(body.get("args", [])) == 3:
                    # flipFn instantiated with a := b must not keep bound "b"
                    assert "b" not in vars_list, f"captured rigid b in ForAll vars {vars_list}: {node}"
        walk(e.get("expression"))
    for k in ("abstraction", "argument", "body", "expression"):
        if isinstance(e.get(k), dict):
            walk(e[k])
walk(expr)
PY
  then
    ok "capture-avoiding TypeApp avoids capturing rigid vars in intermediate ForAll"
  else
    ko "capture-avoiding TypeApp failed corefn.json verification"
  fi
else
  ko "capture-avoiding TypeApp fixture failed to compile"
fi

echo "=== 17. General typechecker regressions (constraints, reverse Append, Int.Compare, polykind, scoped vars, wildcards) ==="
mkdir -p "$TMP/gen-regress/src"
cat << 'EOF' > "$TMP/gen-regress/src/Main.purs"
module Main where

import Prim.Int (class Compare)
import Prim.Ordering (EQ, GT, LT)
import Prim.Row (class Cons)
import Prim.Symbol (class Append)

data Proxy :: forall k. k -> Type
data Proxy a = Proxy

class ShowK a where
  showK :: a -> String

instance showKType :: ShowK (Proxy (a :: Type)) where
  showK _ = "Type"

instance showKSym :: ShowK (Proxy (a :: Symbol)) where
  showK _ = "Symbol"

class Balanced (s :: Symbol)
instance balEmpty :: Balanced ""
else instance balWrap :: (Append "(" s1 s, Append s2 ")" s1, Balanced s2) => Balanced s

checkBal :: forall s. Balanced s => Proxy s -> Int
checkBal _ = 1

class IsGT o where
  isGT :: Proxy o -> Int

instance isGTInst :: IsGT GT where
  isGT _ = 1

inferGT :: forall l r o. Compare l r o => IsGT o => Proxy l -> Proxy r -> Int
inferGT _ _ = isGT (Proxy :: Proxy o)

transGT :: forall m n p. Compare m n GT => Compare n p GT => Proxy m -> Proxy n -> Proxy p -> Int
transGT m _ p = inferGT m p

class TypeEq a b | a -> b, b -> a where
  fromB :: b -> a

instance typeEqRefl :: TypeEq a a where
  fromB x = x

newtype Wrap = Wrap { x :: Int }

class Unwrap t a where
  unw :: t -> a

instance unwWrap :: TypeEq inner { x :: Int } => Unwrap Wrap inner where
  unw (Wrap r) = fromB r

hrf = \(g :: (forall a. a -> a) -> Int) -> g (\x -> x)
hrUse = hrf \idFn -> if idFn true then idFn 1 else idFn 2

scopedId :: Int
scopedId = ((\b -> (b :: b)) :: forall b. b -> b) 42

wildApply :: (_ -> _) -> _
wildApply g = g 1

wildConst :: _ -> _
wildConst _ = "ok"

wildUse :: String
wildUse = wildApply wildConst

class Tag a where
  tag :: a -> Int

instance tagInt :: Tag Int where
  tag _ = 7

inferredConstraint x = tag x

unwRes :: Int
unwRes = (unw (Wrap { x: 9 })).x

balRes :: Int
balRes = checkBal (Proxy :: Proxy "(())")

kindType :: String
kindType = showK (Proxy :: Proxy Int)

kindSym :: String
kindSym = showK (Proxy :: Proxy "hi")

inferredRes :: Int
inferredRes = inferredConstraint 0

class Flag (b :: Boolean) where
  flagInt :: Proxy b -> Int

instance flagTrue :: Flag True where
  flagInt _ = 1

instance flagFalse :: Flag False where
  flagInt _ = 0

reifyFlag :: forall r. Boolean -> (forall b. Flag b => Proxy b -> r) -> r
reifyFlag true k = k (Proxy :: Proxy True)
reifyFlag false k = k (Proxy :: Proxy False)

reifyRes :: Int
reifyRes = reifyFlag true flagInt

foreign import unsafeGetField :: forall a r. String -> Record r -> a

getRec :: forall l a r1 r2. Cons l a r1 r2 => Proxy l -> Record r2 -> a
getRec _ r = unsafeGetField "" r

class EqField (l :: Symbol) (r :: Row Type) where
  eqField :: Proxy l -> Record r -> Record r -> Int

instance eqFieldInst :: (Cons l a tail r, Tag a) => EqField l r where
  eqField p x _ = tag (getter x)
    where
      getter = getRec p

eqFieldRes :: Int
eqFieldRes = eqField (Proxy :: Proxy "k") { k: 1 } { k: 1 }

foreign import unsafePartialLocal :: forall a. (Partial => a) -> a

partialHead :: forall a. Partial => Array a -> a
partialHead [ x ] = x

useUnsafePartialWhere :: Array Int -> Int
useUnsafePartialWhere xs = run xs
  where
    run = unsafePartialLocal partialHead

instance tagStr :: Tag String where
  tag _ = 8

localAliasPoly :: Int
localAliasPoly =
  let t = tag
      _ = t "hi"
  in t 1

localAliasUnused :: Int
localAliasUnused =
  let _unused = tag
  in 42

class MakeBox f where
  makeBox :: Int -> f Int

instance makeBoxArr :: MakeBox Array where
  makeBox x = [ x ]

class UseBox f where
  useBox :: f Int -> Int

instance useBoxArr :: UseBox Array where
  useBox _ = 1

asArrBox :: Array Int -> Int
asArrBox _ = 2

localMonoShared :: Boolean -> Int
localMonoShared b =
  let xs = makeBox 3
  in if b then asArrBox xs else useBox xs

localExplicitConstrained :: Int
localExplicitConstrained =
  case helper "ok" of
    _ -> helper 1
  where
    helper :: forall a. Tag a => a -> Int
    helper x = tag x

localConstrainedSig :: Int
localConstrainedSig = helper (\_ -> 1) 42
  where
  helper :: forall a. Tag a => (a -> Int) -> a -> Int
  helper f x = case f x of
    _ -> tag x

localConstrainedLetRhs :: Int
localConstrainedLetRhs = helper 42
  where
  helper :: forall a. Tag a => a -> Int
  helper = inner
    where
    inner y = tag y

localRecConstrained :: Boolean -> Int
localRecConstrained b = go b 42
  where
  go :: forall a. Tag a => Boolean -> a -> Int
  go flag x = if flag then go false x else tag x
EOF
if "$MU_BIN" compile "$TMP/gen-regress/src/Main.purs" -o "$TMP/gen-regress/out" >/dev/null 2>&1; then
  if python3 - "$TMP/gen-regress/out/Main/corefn.json" <<'PY'
import json, sys
doc = json.load(open(sys.argv[1]))
decls = {d["identifier"]: d for d in doc["decls"] if d.get("bindType") == "NonRec"}
# Verify polykind dispatch selected showKType vs showKSym distinctly
s_type = json.dumps(decls["kindType"]["expression"])
s_sym = json.dumps(decls["kindSym"]["expression"])
assert "showKType" in s_type and "showKSym" not in s_type, f"kindType dispatched wrong: {s_type}"
assert "showKSym" in s_sym and "showKType" not in s_sym, f"kindSym dispatched wrong: {s_sym}"
# Verify explicit-signature constrained local binding abstracts exactly ONE dict lambda (no double wrap)
def count_lams(expr):
    n = 0
    while isinstance(expr, dict) and expr.get("type") == "Abs":
        n += 1
        expr = expr["body"]
    return n
lec = decls["localExplicitConstrained"]["expression"]
assert lec.get("type") == "Let", f"expected Let: {lec}"
helper_binds = [b for b in lec["binds"] if b.get("identifier") == "helper"]
assert len(helper_binds) == 1, f"expected 1 helper bind: {helper_binds}"
# helper :: forall a. Tag a => a -> Int takes 1 dict + 1 value arg = 2 nested Abs, not 3!
assert count_lams(helper_binds[0]["expression"]) == 2, f"double dict wrap on helper: {helper_binds[0]['expression']}"

def abs_args(e):
    args = []
    while isinstance(e, dict) and e.get("type") == "Abs":
        args.append(e["argument"])
        e = e["body"]
    return args, e

def find_local_bind(e, name):
    if isinstance(e, dict):
        if e.get("identifier") == name and "expression" in e:
            return e["expression"]
        for v in e.values():
            r = find_local_bind(v, name)
            if r is not None:
                return r
    elif isinstance(e, list):
        for v in e:
            r = find_local_bind(v, name)
            if r is not None:
                return r
    return None

# Verify local constrained bindings emit exactly one dict lambda (never double-wrapped)
h_sig = find_local_bind(decls["localConstrainedSig"]["expression"], "helper")
assert h_sig is not None, "missing localConstrainedSig.helper"
args_sig, body_sig = abs_args(h_sig)
assert len(args_sig) == 3, f"expected 1 dict + 2 params for localConstrainedSig.helper, got {args_sig}"
assert args_sig[0] in json.dumps(body_sig), f"dict param {args_sig[0]} unused in localConstrainedSig.helper"

h_let = find_local_bind(decls["localConstrainedLetRhs"]["expression"], "helper")
assert h_let is not None, "missing localConstrainedLetRhs.helper"
args_let, body_let = abs_args(h_let)
assert len(args_let) == 1 and body_let.get("type") == "Let", f"expected 1 dict wrapping Let for localConstrainedLetRhs.helper, got {args_let} / {body_let.get('type')}"
assert args_let[0] in json.dumps(body_let), f"dict param {args_let[0]} unused in localConstrainedLetRhs.helper"

t_alias = find_local_bind(decls["localAliasPoly"]["expression"], "t")
assert t_alias is not None, "missing localAliasPoly.t"
args_alias, body_alias = abs_args(t_alias)
assert len(args_alias) == 1, f"expected 1 dict param for localAliasPoly.t, got {args_alias}"
assert args_alias[0] in json.dumps(body_alias), f"dict param {args_alias[0]} unused in localAliasPoly.t"

go_rec = find_local_bind(decls["localRecConstrained"]["expression"], "go")
assert go_rec is not None, "missing localRecConstrained.go"
args_rec, body_rec = abs_args(go_rec)
assert len(args_rec) == 3, f"expected 1 dict + 2 params for localRecConstrained.go, got {args_rec}"
assert args_rec[0] in json.dumps(body_rec), f"dict param {args_rec[0]} unused in localRecConstrained.go"
PY
  then
    ok "general regressions (reverse Append, Int.Compare transitivity, polykind dispatch, unique-instance ctx, higher-rank lambda, scoped vars, wildcards, constraint inference)"
  else
    ko "polykind dispatch selected wrong instance in corefn.json"
  fi
else
  ko "general regressions fixture failed to compile"
fi

echo "=== 18. Module header comments (@inline directives) & canonical sorted reExports ==="
mkdir -p "$TMP/comments-reexports/src"
cat << 'EOF' > "$TMP/comments-reexports/src/ModZ.purs"
module ModZ (zVal) where
zVal :: Int
zVal = 1
EOF
cat << 'EOF' > "$TMP/comments-reexports/src/ModA.purs"
module ModA (aVal) where
aVal :: Int
aVal = 2
EOF
cat << 'EOF' > "$TMP/comments-reexports/src/Hub.purs"
-- @inline export hubVal always
{- block {- nested -} note -}

-- trailing header comment
module Hub (hubVal, module ModZ, module ModA) where
import ModZ (zVal)
import ModA (aVal)
-- body comment (must not appear in module.comments)
hubVal :: Int
hubVal = 3
negZero :: Number
negZero = -0.0
posZero :: Number
posZero = 0.0
topOp :: Int -> Int -> Int
topOp a _ = a
infixl 6 topOp as %
useShadowedTop :: Int -> Int -> Int
useShadowedTop a b = let topOp = 99 in a % b
shadowTyVar :: forall a. a -> Int
shadowTyVar _ = inner 1
  where
  inner :: forall a. a -> Int
  inner z = case (z :: a) of
    _ -> 7
EOF
if "$MU_BIN" compile "$TMP/comments-reexports/src/ModZ.purs" "$TMP/comments-reexports/src/ModA.purs" "$TMP/comments-reexports/src/Hub.purs" -o "$TMP/comments-reexports/out" >/dev/null 2>&1; then
  if python3 - "$TMP/comments-reexports/out/Hub/corefn.json" <<'PY'
import json, math, sys
raw = open(sys.argv[1]).read()
doc = json.loads(raw)
assert doc["comments"] == [
    {"LineComment": " @inline export hubVal always"},
    {"BlockComment": " block {- nested -} note "},
    {"LineComment": " trailing header comment"},
], f"unexpected comments: {doc['comments']}"
assert list(doc["reExports"].keys()) == ["ModA", "ModZ"], f"reExports not sorted: {list(doc['reExports'].keys())}"
decls = {d["identifier"]: d["expression"] for d in doc["decls"] if d.get("bindType") == "NonRec"}
nz = decls["negZero"]["value"]["value"]
pz = decls["posZero"]["value"]["value"]
assert nz == 0.0 and math.copysign(1.0, nz) == -1.0, f"expected -0.0, got {nz!r}"
assert pz == 0.0 and math.copysign(1.0, pz) == 1.0, f"expected +0.0, got {pz!r}"
# Verify local binder shadowing top-level `topOp` is renamed away from `topOp`
let_node = decls["useShadowedTop"]["body"]["body"]
assert let_node["type"] == "Let"
local_id = let_node["binds"][0]["identifier"]
assert local_id != "topOp", f"local binder still shadows top-level topOp: {local_id}"
assert '"moduleName": ["Hub"]' in json.dumps(let_node["expression"]) or let_node["expression"]["abstraction"]["abstraction"]["value"] == {"moduleName": ["Hub"], "identifier": "topOp"}
# Verify local shadowed forall `a` in `shadowTyVar.inner` is freshened away from outer `a`
inner_bind = decls["shadowTyVar"]["body"]["binds"][0]
inner_ty = doc["typeTable"][inner_bind["annotation"]["type"]]
assert inner_ty["type"] == "ForAll" and inner_ty["vars"] != ["a"], f"expected freshened local forall var, got {inner_ty}"
PY
  then
    ok "module header comments preserved and reExports emitted in canonical sorted order"
  else
    ko "module header comments or sorted reExports mismatch in corefn.json"
  fi
else
  ko "comments/reExports fixture failed to compile"
fi

# Regression: local polymorphic explicit signatures (with no local constraints)
# must still improve inner constraints that mention locally quantified variables
# (e.g. Prim.Row.Union / fundeps) for both annotated and unannotated outer decls,
# recursive local bindings, and bindings depending on outer givens.
mkdir -p "$TMP/local-poly-improve/src"
cat > "$TMP/local-poly-improve/src/Main.purs" <<'EOF'
module Main where

import Prim.Row as R

foreign import data Tag :: Row Type -> Type

class LabelOf a where
  labelOf :: a -> String

instance LabelOf Int where
  labelOf _ = "int"

instance LabelOf Boolean where
  labelOf _ = "bool"

class MapRow (ri :: Row Type) (ro :: Row Type) | ri -> ro

instance MapRow (foo :: Int) (foo :: String)

class FunDepGiven a b | a -> b where
  fdGiven :: a -> b

useUnion
  :: forall ri r2 r1 r3
   . R.Union ri r2 r1
  => Record ri
  -> Tag r1
  -> Tag r3
useUnion _ _ = unsafeTag

foreign import unsafeTag :: forall r. Tag r

-- 1. Annotated outer decl with local forall-quantified binding using Prim.Row.Union
annotatedLocalPoly :: Unit
annotatedLocalPoly =
  let
    f :: forall r. Tag (foo :: Int -> String, baz :: Boolean -> String | r) -> Tag (foo :: String, baz :: String | r)
    f = useUnion { foo: \a -> labelOf a, baz: \a -> labelOf a }
  in unsafeUnit

foreign import unsafeUnit :: Unit

-- 2. Unannotated outer decl: inner metas must be improved before outer generalization
unannotatedLocalPoly =
  let
    f :: forall r. Tag (foo :: Int -> String | r) -> Tag (foo :: String | r)
    f = useUnion { foo: \a -> labelOf a }
  in unsafeUnit

-- 3. Recursive local polymorphic binding using Prim.Row.Union
recursiveLocalPoly :: Unit
recursiveLocalPoly =
  let
    go :: forall r. Boolean -> Tag (foo :: Int -> String | r) -> Tag (foo :: String | r)
    go flag t = if flag then go false t else useUnion { foo: \a -> labelOf a } t
  in unsafeUnit

-- 4. Local polymorphic binding depending on an outer given fundep
outerGivenLocalPoly :: forall a b. FunDepGiven a b => LabelOf b => a -> String
outerGivenLocalPoly x =
  let
    g :: forall r. Tag (foo :: a | r) -> String
    g _ = labelOf (fdGiven x)
  in g unsafeTag
EOF
if "$MU_BIN" compile "$TMP/local-poly-improve/src/Main.purs" -o "$TMP/local-poly-improve/out" >/dev/null 2>&1; then
  if python3 - "$TMP/local-poly-improve/out/Main/corefn.json" <<'PY'
import json, sys
doc = json.loads(open(sys.argv[1]).read())
decls = {d["identifier"]: d for d in doc["decls"] if d.get("bindType") == "NonRec"}
# unannotatedLocalPoly must not generalize leaked constraints from local `f`
unann_expr = decls["unannotatedLocalPoly"]["expression"]
assert unann_expr["type"] == "Let", f"expected Let (not Abs dict lambda) for unannotatedLocalPoly, got {unann_expr['type']}"
PY
  then
    ok "local polymorphic signatures improve inner constraints (annotated, unannotated, outer givens)"
  else
    ko "local polymorphic signature constraint improvement produced unexpected corefn"
  fi
else
  ko "local-poly-improve fixture failed to compile"
fi

echo "=== 19. --skip-corefn-opt & --skip-expr-types diagnostics & exhaustivity parity ==="
mkdir -p "$TMP/fast-opts/src" "$TMP/fast-opts-partial/src"
cat > "$TMP/fast-opts/src/Main.purs" <<'EOF'
module Main where

foreign import addInt :: Int -> Int -> Int
foreign import addNum :: Number -> Number -> Number

data Color = Red | Green | Blue
newtype Box a = Box a

type Rec = { i :: Int, n :: Number, s :: String, b :: Boolean, c :: Color, bx :: Box Int }

mkRec :: Int -> Number -> Rec
mkRec x y = { i: addInt x 1, n: addNum y (-0.0), s: "ok", b: true, c: Red, bx: Box x }

updRec :: Rec -> Rec
updRec r = r { i = addInt r.i 2 }

partialColorOk :: Partial => Color -> Int
partialColorOk = case _ of
  Red -> 1
  Green -> 2

redundantBool :: Boolean -> Int
redundantBool = case _ of
  true -> 1
  false -> 2
  _ -> 3
EOF
cat > "$TMP/fast-opts-partial/src/Main.purs" <<'EOF'
module Main where

data Color = Red | Green | Blue

partialColorErr :: Color -> Int
partialColorErr = case _ of
  Red -> 1
  Green -> 2
EOF
if "$MU_BIN" compile "$TMP/fast-opts/src/Main.purs" --no-corefn-json --json-errors -o "$TMP/fast-opts/out-full" >"$TMP/fast-opts/full.json" 2>/dev/null \
  && "$MU_BIN" compile "$TMP/fast-opts/src/Main.purs" --no-corefn-json --skip-corefn-opt --skip-expr-types --json-errors -o "$TMP/fast-opts/out-fast" >"$TMP/fast-opts/fast.json" 2>/dev/null \
  && ! "$MU_BIN" compile "$TMP/fast-opts-partial/src/Main.purs" --no-corefn-json --json-errors -o "$TMP/fast-opts-partial/out-full" >"$TMP/fast-opts-partial/full.json" 2>/dev/null \
  && ! "$MU_BIN" compile "$TMP/fast-opts-partial/src/Main.purs" --no-corefn-json --skip-corefn-opt --skip-expr-types --json-errors -o "$TMP/fast-opts-partial/out-fast" >"$TMP/fast-opts-partial/fast.json" 2>/dev/null; then
  if diff -u "$TMP/fast-opts/full.json" "$TMP/fast-opts/fast.json" >/dev/null 2>&1 \
    && diff -u "$TMP/fast-opts-partial/full.json" "$TMP/fast-opts-partial/fast.json" >/dev/null 2>&1 \
    && grep -q '"RedundantPattern"' "$TMP/fast-opts/fast.json" \
    && grep -q '"PartialCase"' "$TMP/fast-opts-partial/fast.json"; then
    ok "--skip-corefn-opt --skip-expr-types preserves exact diagnostics, PartialCase, and RedundantPattern"
  else
    ko "--skip-corefn-opt --skip-expr-types diagnostic mismatch vs full mode"
  fi
else
  ko "fast-opts fixture failed unexpectedly"
fi

echo "=== 20. Lexer O(1)-stack TCO on huge punctuation-heavy modules ==="
mkdir -p "$TMP/lex-tco/src"
python3 - "$TMP/lex-tco/src/Main.purs" <<'PY'
import sys
# 10,000 record entries = 50,000+ single-char punctuation tokens ({ } , [ ])
entries = [f"{{ a: {i}, b: [{i}, {i+1}] }}" for i in range(10000)]
src = "module Main where\n\nbig :: Array { a :: Int, b :: Array Int }\nbig =\n  [ " + "\n  , ".join(entries) + "\n  ]\n"
open(sys.argv[1], "w").write(src)
PY
if "$MU_BIN" compile "$TMP/lex-tco/src/Main.purs" --no-corefn-json -o "$TMP/lex-tco/out" >/dev/null 2>&1; then
  ok "lexer O(1)-stack TCO handles 50,000+ punctuation tokens without stack overflow"
else
  ko "lexer failed on huge punctuation-heavy module (possible TCO stack overflow)"
fi

echo "=== 21. EscapedSkolem (rank-N / ST region) & TransitiveExportError parity with purs ==="
mkdir -p "$TMP/skolem-exp/src"
cat > "$TMP/skolem-exp/src/ST.purs" <<'EOF'
module ST where
foreign import data Region :: Type
foreign import data ST :: Region -> Type -> Type
foreign import data STArr :: Region -> Type -> Type
foreign import run :: forall a. (forall r. ST r a) -> a
foreign import new_ :: forall r a. ST r (STArr r a)
foreign import push :: forall r a. a -> STArr r a -> ST r Int
foreign import bindST :: forall r a b. ST r a -> (a -> ST r b) -> ST r b
foreign import pureST :: forall r a. a -> ST r a
EOF
cat > "$TMP/skolem-exp/src/Dep.purs" <<'EOF'
module Dep (DepTy(..)) where
data DepTy = DepTy Int
EOF

check_sk_exp_reject() {
  local label="$1"
  local expected_code="$2"
  local body="$3"
  printf '%s\n' "$body" > "$TMP/skolem-exp/src/Test.purs"
  local out
  if out="$("$MU_BIN" compile "$TMP/skolem-exp/src/ST.purs" "$TMP/skolem-exp/src/Dep.purs" "$TMP/skolem-exp/src/Test.purs" --no-corefn-json --json-errors -o "$TMP/skolem-exp/out" 2>&1)"; then
    ko "$label: expected reject [$expected_code], but mu accepted"
  elif echo "$out" | grep -q "\"$expected_code\""; then
    ok "$label rejected [$expected_code]"
  else
    ko "$label: expected [$expected_code], got: $out"
  fi
}

check_sk_exp_accept() {
  local label="$1"
  local body="$2"
  printf '%s\n' "$body" > "$TMP/skolem-exp/src/Test.purs"
  local out
  if out="$("$MU_BIN" compile "$TMP/skolem-exp/src/ST.purs" "$TMP/skolem-exp/src/Dep.purs" "$TMP/skolem-exp/src/Test.purs" --no-corefn-json -o "$TMP/skolem-exp/out" 2>&1)"; then
    ok "$label accepted"
  else
    ko "$label: expected accept, got: $out"
  fi
}

check_sk_exp_reject "skolem: returning STArr from ST.run" "EscapedSkolem" 'module Test where
import ST
bad = run (bindST new_ (\arr -> pureST arr))'

check_sk_exp_reject "skolem: returning closure capturing STArr" "EscapedSkolem" 'module Test where
import ST
bad = run (bindST new_ (\arr -> pureST (\x -> push x arr)))'

check_sk_exp_reject "skolem: outer unannotated let unifying with STArr" "EscapedSkolem" 'module Test where
import ST
bad :: Int -> Int
bad _ =
  let helper x = x
      _ = run (bindST new_ (\arr -> let _ = helper arr in pureST 0))
  in 0'

check_sk_exp_reject "skolem: outer unannotated where helper called inside ST.run" "EscapedSkolem" 'module Test where
import ST
bad :: Int
bad = run (bindST new_ (\arr -> go arr))
  where
  go a = bindST (push 1 a) (\n -> pureST n)'

check_sk_exp_reject "skolem: polymorphic ST action returning STArr" "EscapedSkolem" 'module Test where
import ST
mkArr :: forall r. ST r (STArr r Int)
mkArr = new_
bad = run mkArr'

check_sk_exp_accept "skolem: local let inside ST.run" 'module Test where
import ST
good :: Int
good = run (bindST new_ (\arr ->
  let f x = push x arr
  in bindST (f 1) (\n -> pureST n)))'

check_sk_exp_accept "skolem: outer where helper with explicit forall r signature" 'module Test where
import ST
good :: Int
good = run (bindST new_ (\arr -> go arr))
  where
  go :: forall r. STArr r Int -> ST r Int
  go a = bindST (push 1 a) (\n -> pureST n)'

check_sk_exp_reject "export: unexported data in exported value" "TransitiveExportError" 'module Test (bar) where
data Hidden = Hidden Int
bar :: Hidden -> Int
bar (Hidden n) = n'

check_sk_exp_reject "export: unexported newtype in exported value" "TransitiveExportError" 'module Test (bar) where
newtype Hidden = Hidden Int
bar :: Hidden -> Int
bar (Hidden n) = n'

check_sk_exp_reject "export: unexported data in inferred exported value" "TransitiveExportError" 'module Test (bar) where
data Hidden = Hidden Int
bar x = case x of Hidden n -> n'

check_sk_exp_reject "export: unexported data in exported data constructors" "TransitiveExportError" 'module Test (Public(..)) where
data Hidden = Hidden Int
data Public = Public Hidden'

check_sk_exp_reject "export: unexported syn in exported syn" "TransitiveExportError" 'module Test (Public) where
type Hidden = { x :: Int }
type Public = Hidden'

check_sk_exp_reject "export: unexported foreign data in exported value" "TransitiveExportError" 'module Test (bar) where
foreign import data Hidden :: Type
bar :: Hidden -> Int
bar _ = 1'

check_sk_exp_reject "export: exported class missing method and local type" "TransitiveExportError" 'module Test (class C) where
data Hidden = Hidden Int
class C a where
  foo :: a -> Hidden'

check_sk_exp_accept "export: opaque exported data with private field type" 'module Test (Public) where
data Hidden = Hidden Int
data Public = Public Hidden'

check_sk_exp_accept "export: unexported type syn expanded in exported value" 'module Test (bar) where
type Hidden = { x :: Int }
bar :: Hidden -> Int
bar r = r.x'

check_sk_exp_accept "export: imported type used without re-exporting" 'module Test (bar) where
import Dep (DepTy(..))
bar :: DepTy -> Int
bar (DepTy n) = n'

check_sk_exp_accept "skolem: Foreign.Object.mutate discarded existential b" 'module Test where
import ST
foreign import data Obj :: Type -> Type
foreign import poke :: forall r a. a -> STArr r a -> ST r (STArr r a)
foreign import mutate :: forall a b. (forall r. STArr r a -> ST r b) -> Obj a -> Obj a
ok1 :: Obj Int -> Obj Int
ok1 = mutate (poke 1)
ok2 :: Obj Int -> Obj Int
ok2 = mutate (\s -> poke 1 s)'

check_sk_exp_reject "skolem: mutateRet returning b leaks r" "EscapedSkolem" 'module Test where
import ST
foreign import data Obj :: Type -> Type
foreign import poke :: forall r a. a -> STArr r a -> ST r (STArr r a)
foreign import mutateRet :: forall a b. (forall r. STArr r a -> ST r b) -> Obj a -> b
bad1 o = mutateRet (poke 1) o'

check_sk_exp_reject "skolem: nested runST leaking into mutate discarded b" "EscapedSkolem" 'module Test where
import ST
foreign import data Obj :: Type -> Type
foreign import mutate :: forall a b. (forall r. STArr r a -> ST r b) -> Obj a -> Obj a
badNested :: Obj Int -> Obj Int
badNested = mutate (\_ -> pureST (run new_))'

check_sk_exp_accept "skolem: outer forall r row var not shadowed by ST.run implicit forall r" 'module Test where
import ST
data Box a = Box a
f :: forall r. { x :: Int | r } -> Box { x :: Int | r }
f rec = ST.run (bindST new_ (\arr ->
  let _ = push (rec :: { x :: Int | r }) arr
  in pureST (Box (rec :: { x :: Int | r }))))'

check_sk_exp_accept "skolem: outer forall r row var in let annotation inside ST.run" 'module Test where
import ST
f :: forall r. { x :: Int | r } -> { x :: Int | r }
f rec = ST.run (bindST new_ (\_ ->
  let g :: { x :: Int | r } -> { x :: Int | r }
      g y = y
  in pureST (g rec)))'

check_sk_exp_accept "skolem: outer forall r var not shadowed by higher-rank param forall r" 'module Test where
foreign import useRank :: forall a. (forall r. r -> a) -> a
f :: forall r. r -> r
f x = useRank (\_ -> (x :: r))'

check_sk_exp_accept "skolem: explicit ExprTyped forall r binds its own scoped type var" 'module Test where
f :: forall r. r -> (forall r. r -> r)
f _ = ((\y -> (y :: r)) :: forall r. r -> r)'

check_sk_exp_reject "skolem: explicit ExprTyped forall r shadows outer r" "TypesDoNotUnify" 'module Test where
f :: forall r. r -> (forall r. r -> r)
f x = ((\_ -> (x :: r)) :: forall r. r -> r)'

check_sk_exp_reject "export: partial data constructor export" "TransitiveDctorExportError" 'module Test (Shape(Circle)) where
data Shape = Circle Int | Square Int'

check_sk_exp_accept "export: all data constructors explicitly listed" 'module Test (Shape(Circle, Square)) where
data Shape = Circle Int | Square Int'

echo "=== 22. Prim.Row.Nub & Record.merge overlapping labels (multi-type + polymorphic) ==="
mkdir -p "$TMP/row-nub/src"
cat > "$TMP/row-nub/src/RowOps.purs" <<'EOF'
module RowOps where

import Prim.Row (class Nub, class Union)

foreign import unsafeMerge :: forall r1 r2 r3. Record r1 -> Record r2 -> Record r3

merge :: forall r1 r2 r3 r4. Union r1 r2 r3 => Nub r3 r4 => Record r1 -> Record r2 -> Record r4
merge = unsafeMerge

disjointUnion :: forall r1 r2 r3. Union r1 r2 r3 => Nub r3 r3 => Record r1 -> Record r2 -> Record r3
disjointUnion = unsafeMerge

unionRec :: forall r1 r2 r3. Union r1 r2 r3 => Record r1 -> Record r2 -> Record r3
unionRec = unsafeMerge

unionLeft :: forall l r u. Union l r u => Record r -> Record u -> Record l
unionLeft = unsafeMerge

unionRight :: forall l r u. Union l r u => Record l -> Record u -> Record r
unionRight = unsafeMerge

class MyShow a where
  myShow :: a -> String

foreign import showInt :: Int -> String
foreign import showNum :: Number -> String
foreign import concatStr :: String -> String -> String

infixr 5 concatStr as <>

instance myShowInt :: MyShow Int where
  myShow = showInt

instance myShowNum :: MyShow Number where
  myShow = showNum

instance myShowStr :: MyShow String where
  myShow s = s

instance myShowBool :: MyShow Boolean where
  myShow b = if b then "true" else "false"
EOF

cat > "$TMP/row-nub/src/Main.purs" <<'EOF'
module Main where

import Prim.Row (class Nub, class Union)
import RowOps (class MyShow, disjointUnion, merge, myShow, unionLeft, unionRight, (<>))

data Tag = TagInt Int | TagStr String

instance myShowTag :: MyShow Tag where
  myShow = case _ of
    TagInt n -> "TagInt(" <> myShow n <> ")"
    TagStr s -> "TagStr(" <> s <> ")"

newtype Wrap a = Wrap a

instance myShowWrap :: MyShow a => MyShow (Wrap a) where
  myShow (Wrap x) = "Wrap(" <> myShow x <> ")"

-- RC-S3 exact shape: overlapping label projected before Nub runs
rcS3 :: String
rcS3 =
  let
    rSmall = { x: 2, y: (-7) }
    merged = merge { x: 999, extra: "hi" } rSmall
  in myShow merged.x <> "," <> myShow merged.y <> "," <> merged.extra

-- Left-biased heterogeneous overlap across Int, Number, String, Boolean, nested Record, ADT, newtype
multiTypeOverlap :: String
multiTypeOverlap =
  let
    m = merge
      { i: 999, n: -0.0, s: "left", b: true, r: { k: 1 }, a: TagInt 7, w: Wrap "ok" }
      { i: "drop", n: 99, s: false, b: 0, r: 123, a: TagStr "drop", w: 0, extra: 42 }
  in myShow m.i <> "|" <> myShow m.n <> "|" <> m.s <> "|" <> myShow m.b <> "|" <> myShow m.r.k <> "|" <> myShow m.a <> "|" <> myShow m.w <> "|" <> myShow m.extra

-- 3-way overlapping chained merges
tripleOverlap :: String
tripleOverlap =
  let
    m = merge { x: "one" } (merge { x: 2, y: 10 } { x: false, y: "no", z: 3.25 })
  in m.x <> "," <> myShow m.y <> "," <> myShow m.z

-- Polymorphic open row with explicit Nub given
withDefault :: forall r1 r3. Nub (x :: Int | r1) r3 => Record r1 -> Record r3
withDefault r = merge { x: 10 } r

withDefaultUse :: String
withDefaultUse =
  let m = withDefault { x: "old", y: 2 }
  in myShow m.x <> "," <> myShow m.y

-- Polymorphic open row with Nub given + direct projection
withX :: forall r1 r3. Nub (x :: Int | r1) (x :: Int | r3) => Record r1 -> Int
withX r = (merge { x: 10 } r).x

withXUse :: Int
withXUse = withX { x: "ignored", y: 2 }

-- Polymorphic Union + Nub forwarding
mergeBoth :: forall r1 r2 r3 r4. Union r1 r2 r3 => Nub r3 r4 => Record r1 -> Record r2 -> Record r4
mergeBoth a b = merge a b

mergeBothUse :: String
mergeBothUse =
  let m = mergeBoth { x: "poly", a: 1 } { x: 99, b: false }
  in m.x <> "," <> myShow m.a <> "," <> myShow m.b

-- Empty left row with polymorphic right row (requires Nub r r given)
idLeft :: forall r. Nub r r => Record r -> Record r
idLeft r = merge {} r

idLeftUse :: Int
idLeftUse = (idLeft { a: 5 }).a

-- Valid disjointUnion
disjointOk :: String
disjointOk =
  let m = disjointUnion { x: 1 } { y: "ok" }
  in myShow m.x <> m.y

-- Valid backwards Union fundeps (matching tails for right-union -> left; closed left for left-union -> right)
unionLeftClosed :: Int
unionLeftClosed = (unionLeft { y: "hi" } { x: 42, y: "hi" }).x

unionLeftSameTail :: forall r. Record r -> Record (x :: Int | r) -> { x :: Int }
unionLeftSameTail r u = unionLeft r u

unionRightOpen :: forall r. Record (x :: Int | r) -> Record r
unionRightOpen rec = unionRight { x: 1 } rec
EOF

if "$MU_BIN" compile "$TMP/row-nub/src/RowOps.purs" "$TMP/row-nub/src/Main.purs" -o "$TMP/row-nub/out" >/dev/null 2>&1; then
  if python3 - "$TMP/row-nub/out/Main/corefn.json" <<'PY'
import json, sys
doc = json.loads(open(sys.argv[1]).read())
tt = doc["typeTable"]
def resolve(tid):
    return tt[tid] if isinstance(tid, int) else None
def find_let_type(expr, ident):
    if isinstance(expr, dict):
        if expr.get("type") == "Let":
            for b in expr.get("binds", []):
                if b.get("identifier") == ident:
                    return b["annotation"]["type"]
        for v in expr.values():
            r = find_let_type(v, ident)
            if r is not None:
                return r
    elif isinstance(expr, list):
        for v in expr:
            r = find_let_type(v, ident)
            if r is not None:
                return r
    return None
decls = {d["identifier"]: d["expression"] for d in doc["decls"] if d.get("bindType") == "NonRec"}
def row_fields(tid):
    rec = resolve(tid)
    assert rec and rec["type"] == "Record", f"expected Record, got {rec}"
    row = resolve(rec["row"])
    assert row and row["type"] == "Row" and row["tail"] is None, f"expected closed Row, got {row}"
    return {f["label"]: resolve(f["type"])["type"] for f in row["fields"]}

assert row_fields(find_let_type(decls["rcS3"], "merged")) == {"x": "Int", "y": "Int", "extra": "String"}
assert row_fields(find_let_type(decls["multiTypeOverlap"], "m")) == {
    "i": "Int", "n": "Number", "s": "String", "b": "Boolean",
    "r": "Record", "a": "Adt", "w": "String", "extra": "Int",
}
assert row_fields(find_let_type(decls["tripleOverlap"], "m")) == {"x": "String", "y": "Int", "z": "Number"}
assert row_fields(find_let_type(decls["withDefaultUse"], "m")) == {"x": "Int", "y": "Int"}
assert row_fields(find_let_type(decls["mergeBothUse"], "m")) == {"x": "String", "a": "Int", "b": "Boolean"}
PY
  then
    ok "Prim.Row.Nub / Record.merge overlapping labels (RC-S3, multi-type, triple, polymorphic) typecheck & emit exact closed Row types"
  else
    ko "Prim.Row.Nub / Record.merge emitted unexpected tcorefn row types"
  fi
else
  ko "Prim.Row.Nub / Record.merge positive regression suite failed to compile"
fi

check_nub_reject() {
  local label="$1"
  local body="$2"
  printf '%s\n' "$body" > "$TMP/row-nub/src/Bad.purs"
  if "$MU_BIN" compile "$TMP/row-nub/src/RowOps.purs" "$TMP/row-nub/src/Bad.purs" --no-corefn-json -o "$TMP/row-nub/out-bad" >/dev/null 2>&1; then
    ko "row-nub negative ($label): unexpectedly succeeded"
  else
    ok "row-nub negative ($label) rejected"
  fi
}

check_nub_reject "wrong-merged-field-type" 'module Bad where
import RowOps (merge)
bad :: { x :: String, y :: Int }
bad = merge { x: 1 } { y: 2 }'

check_nub_reject "right-biased-overlap-type" 'module Bad where
import RowOps (merge)
bad :: { x :: Int, y :: Int }
bad = merge { x: "left" } { x: 2, y: 3 }'

check_nub_reject "disjointUnion-overlap" 'module Bad where
import RowOps (disjointUnion)
bad :: { x :: Int, x :: Int }
bad = disjointUnion { x: 1 } { x: 2 }'

check_nub_reject "ungiven-open-row-nub" 'module Bad where
import RowOps (merge)
bad :: forall r. Record r -> { x :: Int | r }
bad r = merge { x: 1 } r'

check_nub_reject "empty-left-missing-nub-given" 'module Bad where
import RowOps (merge)
bad :: forall r. Record r -> Record r
bad r = merge {} r'

check_nub_reject "disjointUnion-overlap-closed-same" 'module Bad where
import RowOps (disjointUnion)
bad :: { x :: Int }
bad = disjointUnion { x: 1 } { x: 2 }'

check_nub_reject "disjointUnion-overlap-closed-type-confusion" 'module Bad where
import RowOps (disjointUnion)
bad :: { x :: Int }
bad = disjointUnion { x: "NOT_AN_INT" } { x: 1 }'

check_nub_reject "unionRec-overlap-closed-type-confusion" 'module Bad where
import RowOps (unionRec)
bad :: { x :: Int }
bad = unionRec { x: "NOT_AN_INT" } { x: 1 }'

check_nub_reject "unionRec-dup-reversed-order" 'module Bad where
import RowOps (unionRec)
bad :: { x :: Int, x :: String }
bad = unionRec { x: "left" } { x: 1 }'

check_nub_reject "open-left-merge-soundness" 'module Bad where
import Prim.Row (class Nub)
import RowOps (merge)
bad :: forall r1 r2. Nub (x :: Int | r1) r2 => Record r1 -> Record r2
bad r = merge r { x: 1 }'

check_nub_reject "open-left-merge-empty-right" 'module Bad where
import Prim.Row (class Nub)
import RowOps (merge)
idRight :: forall r. Nub r r => Record r -> Record r
idRight r = merge r {}'

check_nub_reject "open-left-union-empty-right" 'module Bad where
import RowOps (unionRec)
bad :: forall r. Record r -> Record r
bad r = unionRec r {}'

check_nub_reject "backwards-ru-open-union-mismatch-tail" 'module Bad where
import RowOps (unionLeft)
bad :: forall r. Record (x :: Int | r) -> Record r
bad rec = unionLeft { x: 1 } rec'

check_nub_reject "backwards-lu-missing-label" 'module Bad where
import RowOps (unionRight)
bad = unionRight { x: 1, z: "missing" } { x: 1 }'

echo "=== 23. Backtick infix operator precedence parity with purs 0.15 ==="
mkdir -p "$TMP/bt-prec/src"
cat > "$TMP/bt-prec/src/Helper.purs" <<'EOF'
module Helper where
foreign import qf :: Int -> Int -> Int
EOF
cat > "$TMP/bt-prec/src/Main.purs" <<'EOF'
module Main where

import Helper as H

foreign import f :: Int -> Int -> Int
foreign import g :: Int -> Int -> Int
foreign import h :: Int -> Int -> Int
foreign import neg :: Int -> Int
foreign import addI :: Int -> Int -> Int
foreign import mulI :: Int -> Int -> Int
foreign import eqI :: Int -> Int -> Boolean
foreign import andB :: Boolean -> Boolean -> Boolean
foreign import concatS :: String -> String -> String
foreign import applyFn :: forall a b. (a -> b) -> a -> b
foreign import mkOp :: Int -> Int -> Int -> Int
foreign import inc :: Int -> Int
foreign import comp :: forall a b c. (b -> c) -> (a -> b) -> a -> c
foreign import cmp10 :: Int -> Int -> Int
foreign import shl :: Int -> Int -> Int
foreign import orBits :: Int -> Int -> Int
foreign import joinS :: String -> String -> String

infixr 0 applyFn as $
infixr 3 andB as &&
infix 4 eqI as ==
infixr 5 concatS as <>
infixl 6 addI as +
infixl 7 mulI as *
infixr 9 comp as <<<
infixl 10 g as .|.
infixr 10 h as .&.
infix 10 cmp10 as ===
infixl 100 g as .+.
infixl 10 orBits as .||.

negate :: Int -> Int
negate = neg

t01 :: Int -> Int -> Int
t01 a b = a `f` 4 .|. b

t02 :: Int -> Int -> Int
t02 a b = a .|. 4 `f` b

t03 :: Int -> Int -> Int
t03 a b = a `f` 4 .&. b

t04 :: Int -> Int -> Int
t04 a b = a .&. 4 `f` b

t05 :: Int -> Int -> Int -> Int
t05 a b c = a `f` b === b `f` c

t06 :: Int -> Int -> Int
t06 a b = a `f` 4 .+. b

t07 :: Int -> Int -> Int -> Int
t07 a b c = a `f` b `g` c

t08 :: Int -> Int -> Int
t08 a b = -a `f` b

t09 :: Int -> Int -> Int
t09 a b = a `f` -b

t10 :: Int -> Int -> Int -> Int
t10 a b c = a + b `f` c * 2 .|. 1

t11 :: Int -> Int -> Int -> Boolean
t11 a b c = a `f` b == b `f` c && c `g` a == a

t12 :: String -> String -> String -> String
t12 a b c = a <> b `joinS` c <> a

t13 :: Int -> Int -> Int
t13 a b = inc $ a `f` b .|. 3

t14 :: Int -> Int -> Int
t14 a b = a `H.qf` b .|. 1

t15 :: Int -> Int -> Int
t15 a b = a `mkOp 7` b .|. 9

t16 :: Int -> Int -> Int
t16 a b = a `(\x y -> x + y)` b .|. 1

t17 :: Int -> Int -> Int
t17 a b = a `f <<< inc` b .|. 1

t18 :: Int -> Int -> Int
t18 a b = a `(+)` b .|. 1

t19 :: Int -> Int -> Int -> Int
t19 a b c = a .|. b `f` c `g` 5 .|. 6

tHex4 :: Int -> Int -> Int -> Int -> Int
tHex4 d0 d1 d2 d3 = ((d0 `shl` 4 .||. d1) `shl` 4 .||. d2) `shl` 4 .||. d3
EOF
if "$MU_BIN" compile "$TMP/bt-prec/src/Helper.purs" "$TMP/bt-prec/src/Main.purs" -o "$TMP/bt-prec/out" >/dev/null 2>&1; then
  if python3 - "$TMP/bt-prec/out/Main/corefn.json" <<'PY'
import json, sys

def norm_ast(e, env=None):
    if env is None: env = {}
    t = e["type"]
    if t == "TypeApp": return norm_ast(e["expression"], env)
    if t == "Abs":
        v = f"v{len(env)}"
        env2 = dict(env); env2[e["argument"]] = v
        return f"(\\{v} -> {norm_ast(e['body'], env2)})"
    if t == "App":
        return f"({norm_ast(e['abstraction'], env)} {norm_ast(e['argument'], env)})"
    if t == "Var":
        ident = e["value"]["identifier"]
        mn = e["value"].get("moduleName")
        if not mn and ident in env: return env[ident]
        return f"{'.'.join(mn)}.{ident}" if mn else ident
    if t == "Literal": return str(e["value"]["value"])
    return t

doc = json.loads(open(sys.argv[1]).read())
decls = {d["identifier"]: norm_ast(d["expression"]) for d in doc["decls"] if d.get("bindType") == "NonRec"}

expected = {
    "t01": "(\\v0 -> (\\v1 -> ((Main.g ((Main.f v0) 4)) v1)))",
    "t02": "(\\v0 -> (\\v1 -> ((Main.g v0) ((Main.f 4) v1))))",
    "t03": "(\\v0 -> (\\v1 -> ((Main.h ((Main.f v0) 4)) v1)))",
    "t04": "(\\v0 -> (\\v1 -> ((Main.h v0) ((Main.f 4) v1))))",
    "t05": "(\\v0 -> (\\v1 -> (\\v2 -> ((Main.cmp10 ((Main.f v0) v1)) ((Main.f v1) v2)))))",
    "t06": "(\\v0 -> (\\v1 -> ((Main.g ((Main.f v0) 4)) v1)))",
    "t07": "(\\v0 -> (\\v1 -> (\\v2 -> ((Main.g ((Main.f v0) v1)) v2))))",
    "t08": "(\\v0 -> (\\v1 -> ((Main.f (Main.negate v0)) v1)))",
    "t09": "(\\v0 -> (\\v1 -> ((Main.f v0) (Main.negate v1))))",
    "t10": "(\\v0 -> (\\v1 -> (\\v2 -> ((Main.addI v0) ((Main.mulI ((Main.f v1) v2)) ((Main.g 2) 1))))))",
    "t11": "(\\v0 -> (\\v1 -> (\\v2 -> ((Main.andB ((Main.eqI ((Main.f v0) v1)) ((Main.f v1) v2))) ((Main.eqI ((Main.g v2) v0)) v0)))))",
    "t12": "(\\v0 -> (\\v1 -> (\\v2 -> ((Main.concatS v0) ((Main.concatS ((Main.joinS v1) v2)) v0)))))",
    "t13": "(\\v0 -> (\\v1 -> ((Main.applyFn Main.inc) ((Main.g ((Main.f v0) v1)) 3))))",
    "t14": "(\\v0 -> (\\v1 -> ((Main.g ((Helper.qf v0) v1)) 1)))",
    "t15": "(\\v0 -> (\\v1 -> ((Main.g (((Main.mkOp 7) v0) v1)) 9)))",
    "t16": "(\\v0 -> (\\v1 -> ((Main.g (((\\v2 -> (\\v3 -> ((Main.addI v2) v3))) v0) v1)) 1)))",
    "t17": "(\\v0 -> (\\v1 -> ((Main.g ((((Main.comp Main.f) Main.inc) v0) v1)) 1)))",
    "t18": "(\\v0 -> (\\v1 -> ((Main.g ((Main.addI v0) v1)) 1)))",
    "t19": "(\\v0 -> (\\v1 -> (\\v2 -> ((Main.g ((Main.g v0) ((Main.g ((Main.f v1) v2)) 5))) 6))))",
    "tHex4": "(\\v0 -> (\\v1 -> (\\v2 -> (\\v3 -> ((Main.orBits ((Main.shl ((Main.orBits ((Main.shl ((Main.orBits ((Main.shl v0) 4)) v1)) 4)) v2)) 4)) v3)))))",
}
for k, exp in expected.items():
    got = decls.get(k)
    assert got == exp, f"{k} mismatch:\n  exp: {exp}\n  got: {got}"
PY
  then
    ok "backtick infix precedence matches purs 0.15 across 20 cases (infixl/infixr/infix 10, 100, chained, unary, op-in-backtick, parseHex4)"
  else
    ko "backtick infix precedence CoreFn AST mismatch"
  fi
else
  ko "backtick infix precedence fixture failed to compile"
fi

echo "=== 24. IEEE-754 -0.0 sign bit preservation in tcorefn JSON & negate warning parity ==="
mkdir -p "$TMP/neg-zero/src"
cat > "$TMP/neg-zero/src/RingStub.purs" <<'EOF'
module RingStub (negate, addNum, (+)) where
foreign import negate :: Number -> Number
foreign import addNum :: Number -> Number -> Number
infixl 6 addNum as +
EOF
cat > "$TMP/neg-zero/src/Main.purs" <<'EOF'
module Main where

import RingStub (negate, (+))

data Box = Box Number

nzLit :: Number
nzLit = -0.0

pzLit :: Number
pzLit = 0.0

nzParen :: Number
nzParen = (-0.0)

nzRec :: { a :: Number, b :: Number }
nzRec = { a: -0.0, b: 0.0 }

nzArr :: Array Number
nzArr = [-0.0, 0.0, (-0.0)]

nzCtor :: Box
nzCtor = Box (-0.0)

nzSci1 :: Number
nzSci1 = -0.0e0

nzSci2 :: Number
nzSci2 = -0.0e-5

nzSci3 :: Number
nzSci3 = -0.0e+5

nzAdd :: Number
nzAdd = 1.0 + -0.0

nzNegate :: Number
nzNegate = negate 0.0

nzCase :: Number -> Int
nzCase x = case x of
  -0.0 -> 1
  _ -> 2
EOF
cat > "$TMP/neg-zero/src/WarnOnly.purs" <<'EOF'
module WarnOnly where
import RingStub (negate)
x :: Number
x = -0.0
EOF
if "$MU_BIN" compile "$TMP/neg-zero/src/RingStub.purs" "$TMP/neg-zero/src/Main.purs" "$TMP/neg-zero/src/WarnOnly.purs" --json-errors -o "$TMP/neg-zero/out" >"$TMP/neg-zero/diag.json" 2>/dev/null; then
  if python3 - "$TMP/neg-zero/out/Main/corefn.json" "$TMP/neg-zero/diag.json" <<'PY'
import json, math, sys

raw = open(sys.argv[1]).read()
doc = json.loads(raw)
diag = json.loads(open(sys.argv[2]).read())

assert diag["errors"] == [], f"unexpected errors: {diag['errors']}"
warn_only_warns = [w for w in diag["warnings"] if w.get("moduleName") == "WarnOnly"]
assert warn_only_warns == [], f"spurious warning on -0.0 with negate import: {warn_only_warns}"

decls = {d["identifier"]: d["expression"] for d in doc["decls"] if d.get("bindType") == "NonRec"}

def assert_neg_zero(expr, label):
    assert expr["type"] == "Literal" and expr["value"]["literalType"] == "NumberLiteral", f"{label}: not NumberLiteral: {expr}"
    v = expr["value"]["value"]
    assert v == 0.0 and math.copysign(1.0, v) == -1.0, f"{label}: expected -0.0, got {v!r}"

def assert_pos_zero(expr, label):
    assert expr["type"] == "Literal" and expr["value"]["literalType"] == "NumberLiteral", f"{label}: not NumberLiteral: {expr}"
    v = expr["value"]["value"]
    assert v == 0.0 and math.copysign(1.0, v) == 1.0, f"{label}: expected +0.0, got {v!r}"

for name in ("nzLit", "nzParen", "nzSci1", "nzSci2", "nzSci3"):
    assert_neg_zero(decls[name], name)
assert_pos_zero(decls["pzLit"], "pzLit")

rec_fields = dict(decls["nzRec"]["value"]["value"])
assert_neg_zero(rec_fields["a"], "nzRec.a")
assert_pos_zero(rec_fields["b"], "nzRec.b")

arr_vals = decls["nzArr"]["value"]["value"]
assert_neg_zero(arr_vals[0], "nzArr[0]")
assert_pos_zero(arr_vals[1], "nzArr[1]")
assert_neg_zero(arr_vals[2], "nzArr[2]")

assert_neg_zero(decls["nzCtor"]["argument"], "nzCtor")
assert_neg_zero(decls["nzAdd"]["argument"], "nzAdd")
assert_pos_zero(decls["nzNegate"]["argument"], "nzNegate")

pat_lit = decls["nzCase"]["body"]["caseAlternatives"][0]["binders"][0]["literal"]
assert pat_lit["literalType"] == "NumberLiteral" and pat_lit["value"] == 0.0 and math.copysign(1.0, pat_lit["value"]) == -1.0

assert '"literalType":"NumberLiteral","value":-0.0' in raw, "raw JSON missing -0.0 token"
PY
  then
    ok "IEEE-754 -0.0 preserved bit-for-bit across literals, records, arrays, ctors, scientific, patterns, and negate warning check"
  else
    ko "IEEE-754 -0.0 verification failed"
  fi
else
  ko "IEEE-754 -0.0 fixture failed to compile"
fi

echo "=== 25. .mu-cache source-root switching & sources-scope invalidation (CLI) ==="
mkdir -p "$TMP/cache-roots/src" "$TMP/cache-roots/test/Test"
cat > "$TMP/cache-roots/src/Lib.purs" <<'EOF'
module Lib where
base :: Int
base = 7
EOF
cat > "$TMP/cache-roots/src/Main.purs" <<'EOF'
module Main where
import Lib (base)
res :: Int
res = base
EOF
cat > "$TMP/cache-roots/test/Test/Main.purs" <<'EOF'
module Test.Main where
import Lib (base)
testRes :: Int
testRes = base
EOF
(
  cd "$TMP/cache-roots"
  # 1. Compile src/**/*.purs only
  "$MU_BIN" compile 'src/**/*.purs' -o output >/dev/null 2>&1
  test -f output/Lib/corefn.json
  test -f output/Main/corefn.json
  test -f output/.mu-cache/sources-scope.txt
  scope1="$(cat output/.mu-cache/sources-scope.txt)"
  lib_mtime1="$(stat -f '%m.%N' output/Lib/corefn.json 2>/dev/null || stat -c '%Y.%N' output/Lib/corefn.json)"
  sleep 0.05

  # 2. Expand roots to include test/**/*.purs -> must discover Test.Main while keeping Lib cached
  "$MU_BIN" compile 'src/**/*.purs' 'test/**/*.purs' -o output >/dev/null 2>&1
  test -f output/Test.Main/corefn.json
  scope2="$(cat output/.mu-cache/sources-scope.txt)"
  lib_mtime2="$(stat -f '%m.%N' output/Lib/corefn.json 2>/dev/null || stat -c '%Y.%N' output/Lib/corefn.json)"
  test "$scope1" != "$scope2"
  test "$lib_mtime1" = "$lib_mtime2"

  # 3. Shrink roots back to src/**/*.purs -> manifest removes Test.Main and restores scope1 without recompiling Lib
  "$MU_BIN" compile 'src/**/*.purs' -o output >/dev/null 2>&1
  scope3="$(cat output/.mu-cache/sources-scope.txt)"
  lib_mtime3="$(stat -f '%m.%N' output/Lib/corefn.json 2>/dev/null || stat -c '%Y.%N' output/Lib/corefn.json)"
  test "$scope3" = "$scope1"
  test "$lib_mtime1" = "$lib_mtime3"
  ! grep -q "Test.Main" output/.mu-cache/manifest.txt

  # 4. Re-add test/**/*.purs -> Test.Main re-discovered cleanly
  "$MU_BIN" compile 'src/**/*.purs' 'test/**/*.purs' -o output >/dev/null 2>&1
  grep -q "Test.Main" output/.mu-cache/manifest.txt
)
if [[ $? -eq 0 ]]; then
  ok ".mu-cache CLI source-root switching invalidates sources-scope.txt and preserves incremental reuse"
else
  ko ".mu-cache CLI source-root switching failed"
fi

echo "=== 26. Instance chain precedence/apartness (#34) & visible type application binder visibility (#35) ==="
mkdir -p "$TMP/chain-vta/src" "$TMP/chain-vta-neg/src"
cat > "$TMP/chain-vta/src/Lib.purs" <<'EOF'
module Lib where

data Proxy p = Proxy
data Tuple a b = Tuple a b
data Tree a = Leaf a | Branch (Tree a) (Tree a)
newtype Box a = Box a

foreign import data True :: Type
foreign import data False :: Type
foreign import data First :: Type
foreign import data Second :: Type
foreign import data Third :: Type

class IsEq l r o | l r -> o
isEq :: forall l r o. IsEq l r o => Proxy l -> Proxy r -> Proxy o
isEq _ _ = Proxy
instance reflIsEq :: IsEq a a True
else instance notIsEq :: IsEq a b False

class IncomparableInstances a b c | a b -> c
incomparableInstances :: forall a b c. IncomparableInstances a b c => Proxy a -> Proxy b -> Proxy c
incomparableInstances _ _ = Proxy
instance incomparableInt :: IncomparableInstances Int b True
else instance incomparableString :: IncomparableInstances a String False

class RevIncomp a b c | a b -> c
revIncomp :: forall a b c. RevIncomp a b c => Proxy a -> Proxy b -> Proxy c
revIncomp _ _ = Proxy
instance revWild :: RevIncomp a String False
else instance revInt :: RevIncomp Int b True

class Classify a b c | a b -> c
classify :: forall a b c. Classify a b c => Proxy a -> Proxy b -> Proxy c
classify _ _ = Proxy
instance cFirst :: Classify Int b First
else instance cSecond :: Classify a String Second
else instance cThird :: Classify a b Third

class BroadFirst a b | a -> b
broadFirst :: forall a b. BroadFirst a b => Proxy a -> Proxy b
broadFirst _ = Proxy
instance bfAll :: BroadFirst a True
else instance bfInt :: BroadFirst Int False

class Learn a b | a -> b
instance learnInst :: Learn a a

flipConst :: forall a @b. a -> b -> b
flipConst _ x = x

interleaved :: forall a @b c @d e. a -> b -> c -> d -> e -> Tuple b d
interleaved _ b _ d _ = Tuple b d

skipPair :: forall @a @b. a -> b -> Tuple a b
skipPair a b = Tuple a b

class ConstClass a where
  constClass :: forall x @b. a -> x -> b -> Tuple a b

instance constClassAny :: ConstClass a where
  constClass a _ b = Tuple a b

type FlipFn = forall a @b. a -> b -> b
synFlip :: FlipFn
synFlip _ x = x
EOF

cat > "$TMP/chain-vta/src/Main.purs" <<'EOF'
module Main where

import Lib

-- Issue #34: incomparable instances resolved by instance chain precedence
eg0 :: Proxy True
eg0 = isEq (Proxy :: Proxy True) (incomparableInstances (Proxy :: Proxy Int) (Proxy :: Proxy Boolean))

eg1 :: Proxy True
eg1 = isEq (Proxy :: Proxy True) (incomparableInstances (Proxy :: Proxy Int) (Proxy :: Proxy String))

eg2 :: Proxy True
eg2 = isEq (Proxy :: Proxy False) (incomparableInstances (Proxy :: Proxy Boolean) (Proxy :: Proxy String))

-- Wildcard-first chain precedence (bucket ordering in solveRec + fundep)
rev0 :: Proxy True
rev0 = isEq (Proxy :: Proxy False) (revIncomp (Proxy :: Proxy Int) (Proxy :: Proxy String))

rev1 :: Proxy True
rev1 = isEq (Proxy :: Proxy True) (revIncomp (Proxy :: Proxy Int) (Proxy :: Proxy Boolean))

-- 3-branch chain
cl0 :: Proxy True
cl0 = isEq (Proxy :: Proxy First) (classify (Proxy :: Proxy Int) (Proxy :: Proxy String))

cl1 :: Proxy True
cl1 = isEq (Proxy :: Proxy Second) (classify (Proxy :: Proxy Boolean) (Proxy :: Proxy String))

cl2 :: Proxy True
cl2 = isEq (Proxy :: Proxy Third) (classify (Proxy :: Proxy Boolean) (Proxy :: Proxy Number))

-- Broad-before-narrow chain: earlier branch takes precedence over more specific else branch
bf0 :: Proxy True
bf0 = isEq (Proxy :: Proxy True) (broadFirst (Proxy :: Proxy Int))

-- Deferred unknown on LHS: earlier branch blocks else branch until Learn resolves t
learnIncomp :: forall a t c. IncomparableInstances t String c => Learn a t => Proxy a -> Proxy c
learnIncomp _ = Proxy

learnInt :: Proxy True
learnInt = isEq (Proxy :: Proxy True) (learnIncomp (Proxy :: Proxy Int))

learnBool :: Proxy True
learnBool = isEq (Proxy :: Proxy False) (learnIncomp (Proxy :: Proxy Boolean))

-- Issue #35: visible type applications at non-initial binders
flipConstPass :: Boolean
flipConstPass = flipConst @Boolean 42 true

flipConstNoVta :: Boolean
flipConstNoVta = flipConst 42 true

interleavedPass :: Tuple Boolean String
interleavedPass = interleaved @Boolean @String 1 true 2.0 "hi" 3

interleavedPartial :: Tuple Boolean String
interleavedPartial = interleaved @Boolean 1 true 2.0 "hi" 3

skipPass :: Tuple Int Boolean
skipPass = skipPair @_ @Boolean 42 true

constClassPass :: Tuple Int Boolean
constClassPass = constClass @Int @Boolean 1 "ignored" true

treePass :: Tree Int
treePass = Leaf @Int 42

boxPass :: Box String
boxPass = Box @String "hi"

rankNField :: { fn :: forall a @b. a -> b -> b } -> Boolean
rankNField r = r.fn @Boolean 42 true

typedLamVta :: Boolean
typedLamVta = ((\_ x -> x) :: forall a @b. a -> b -> b) @Boolean 42 true

kinded :: forall (a :: Type) (@b :: Type). a -> b -> b
kinded _ x = x

kindedPass :: Boolean
kindedPass = kinded @Boolean 42 true

synPass :: Boolean
synPass = synFlip @Boolean 42 true

localVta :: Boolean
localVta = helper @Boolean 42 true
  where
  helper :: forall a @b. a -> b -> b
  helper _ x = x
EOF

if (cd "$TMP/chain-vta" && "$MU_BIN" compile src/Lib.purs src/Main.purs -o output >/dev/null 2>&1) \
  && (cd "$TMP/chain-vta" && printf '\n-- touch for externs v4 cache reload\n' >> src/Main.purs && "$MU_BIN" compile src/Lib.purs src/Main.purs -o output >/dev/null 2>&1) \
  && (cd "$TMP/chain-vta" && python3 -c '
p = "output/.mu-cache/externs.pack"
b = open(p, "rb").read()
assert b"mu-externs-v4\n" in b, "expected mu-externs-v4 in pack"
open(p, "wb").write(b.replace(b"mu-externs-v4\n", b"mu-externs-v3\n"))
' && "$MU_BIN" compile src/Lib.purs src/Main.purs -o output >/dev/null 2>&1 && python3 -c '
b = open("output/.mu-cache/externs.pack", "rb").read()
assert b"mu-externs-v4\n" in b and b"mu-externs-v3\n" not in b, "stale v3 pack not upgraded to v4"
'); then
  ok "instance chain precedence/apartness (#34) & VTA binder visibility (#35) pass cold + cached externs reload + stale v3->v4 upgrade"
else
  ko "instance chain (#34) / VTA (#35) positive fixture failed"
fi

# Negative checks for #34 and #35
check_chain_vta_neg() {
  local label="$1"
  local src="$2"
  local expect="$3"
  local dir="$TMP/chain-vta-neg/$label"
  mkdir -p "$dir/src"
  printf '%s\n' "$src" > "$dir/src/Main.purs"
  local err
  if err="$(cd "$dir" && "$MU_BIN" compile src/Main.purs -o output 2>&1)"; then
    ko "chain/vta negative ($label) unexpectedly succeeded"
  elif grep -q "$expect" <<< "$err"; then
    ok "chain/vta negative ($label) rejected ($expect)"
  else
    ko "chain/vta negative ($label) failed with unexpected error: $err"
  fi
}

check_chain_vta_neg "chain-wrong-rhs" 'module Main where
data Proxy p = Proxy
foreign import data True :: Type
foreign import data False :: Type
class Incomp a b c | a b -> c
incomp :: forall a b c. Incomp a b c => Proxy a -> Proxy b -> Proxy c
incomp _ _ = Proxy
instance incompInt :: Incomp Int b True
else instance incompStr :: Incomp a String False
bad :: Proxy False
bad = incomp (Proxy :: Proxy Int) (Proxy :: Proxy String)' "NoInstanceFound"

check_chain_vta_neg "chain-rigid-not-apart" 'module Main where
data Proxy p = Proxy
foreign import data True :: Type
foreign import data False :: Type
class Incomp a b c | a b -> c
incomp :: forall a b c. Incomp a b c => Proxy a -> Proxy b -> Proxy c
incomp _ _ = Proxy
instance incompInt :: Incomp Int b True
else instance incompStr :: Incomp a String False
bad :: forall a. Proxy a -> Proxy False
bad p = incomp p (Proxy :: Proxy String)' "NoInstanceFound"

check_chain_vta_neg "vta-invisible-binder" 'module Main where
myId :: forall a. a -> a
myId x = x
bad :: Int
bad = myId @Int 42' "no matching visible forall binder"

check_chain_vta_neg "vta-too-many-args" 'module Main where
flipConst :: forall a @b. a -> b -> b
flipConst _ x = x
bad :: Boolean
bad = flipConst @Boolean @Int 42 true' "no matching visible forall binder"

check_chain_vta_neg "vta-wrong-applied-type" 'module Main where
flipConst :: forall a @b. a -> b -> b
flipConst _ x = x
bad :: Int
bad = flipConst @Boolean 42 99' "cannot unify Int with Boolean"

echo "=== Summary: $pass passed, $fail failed ==="
[[ "$fail" -eq 0 ]]
