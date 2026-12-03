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

echo "=== Summary: $pass passed, $fail failed ==="
[[ "$fail" -eq 0 ]]
