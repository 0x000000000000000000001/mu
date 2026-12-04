#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
MU_BIN="${MU_BIN:-$ROOT/bin/mu}"
GOPURS_BIN="$ROOT/../gopurs/gopurs/bin/gopurs"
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

# dataDecls & classDecls (TAST v1/v2)
assert any(d["name"] == "MaybeInt" and len(d["constructors"]) == 2 for d in base["dataDecls"]), "missing MaybeInt in dataDecls"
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

echo "=== 5. M7.2 Mu.Api in-memory library consumer (zero corefn.json I/O + streaming levels) ==="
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
cat << 'EOF' > "$TMP/api-consumer/src/Main.purs"
module Main where

import Prelude
import Data.Array as Array
import Data.Either (Either(..))
import Effect (Effect)
import Mu.Api (compileFilesStreaming, compileSourcesInMemory, defaultCompileOptions)
import Mu.FFI.Host as Host

main :: Effect Unit
main = do
  let
    memRes = compileSourcesInMemory
      [ { path: "B.purs", source: "module B where\nimport A (x)\ny = x\n" }
      , { path: "A.purs", source: "module A where\nx = 1\n" }
      ]
  case memRes of
    Left errs -> do
      Host.printErrLine ("mem err: " <> Host.joinStrings "; " (map (\e -> e.message) errs))
      Host.exitCode 1
    Right memMods -> do
      let
        opts = (defaultCompileOptions "api-out") { emitCoreFnJson = false, quiet = true }
      res1 <- compileFilesStreaming opts [ "proj/B.purs", "proj/A.purs" ] (\lvl -> Host.printLine ("level:" <> Host.joinStrings "," (map (\m -> m.modKey) lvl)))
      case res1 of
        Left errs -> do
          Host.printErrLine ("stream1 err: " <> Host.joinStrings "; " (map (\e -> e.message) errs))
          Host.exitCode 1
        Right r1 -> do
          res2 <- compileFilesStreaming opts [ "proj/B.purs", "proj/A.purs" ] (\lvl -> Host.printLine ("level2:" <> Host.joinStrings "," (map (\m -> m.modKey) lvl)))
          case res2 of
            Left errs -> do
              Host.printErrLine ("stream2 err: " <> Host.joinStrings "; " (map (\e -> e.message) errs))
              Host.exitCode 1
            Right r2 ->
              Host.printLine
                ( "mem=" <> show (Array.length memMods)
                  <> "|c1=" <> show (Array.length r1.compiled)
                  <> "|k1=" <> show (Array.length r1.cachedKeys)
                  <> "|c2=" <> show (Array.length r2.compiled)
                  <> "|k2=" <> show (Array.length r2.cachedKeys)
                )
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
expected_api=$'level:A\nlevel:B\nmem=2|c1=2|k1=0|c2=0|k2=2'
if [[ "$api_out" == "$expected_api" && "$json_count" == "0" ]]; then
  ok "Mu.Api in-memory + streaming levels + zero corefn.json on disk + warm cache reuse"
else
  ko "Mu.Api consumer failed: out='$api_out' json_count=$json_count"
fi

echo "=== Summary: $pass passed, $fail failed ==="
[[ "$fail" -eq 0 ]]
