#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
MU_BIN="$ROOT/bin/mu"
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

run_e2e() {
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

echo "=== 1. End-to-end: mu -> tcorefn -> gopurs -> Go ==="
run_e2e "hello" "$ROOT/examples/hello" "Hello from Mu -> tcorefn -> gopurs -> Go!"
run_e2e "adt" "$ROOT/examples/adt" "ok=42 | row=17 | dsum=12 | zsum=12 | eval=42 | nested=99 | even10=true | odd7=true"

# Verify zero Rebox regression on examples/adt
if ! grep -rq "Rebox" "$TMP/adt/output/purescript"; then
  ok "adt unboxed Go (0 Rebox in generated Go)"
else
  ko "adt generated unexpected Rebox calls"
fi

echo "=== 2. Oracle parity: mu vs typed purs (identical Go output) ==="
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
  cat << 'EOF' > "$TMP/oracle-purs/src/Main.purs"
module Main where

import Effect (Effect)
import Data.Unit (Unit)

foreign import printLine :: String -> Effect Unit
foreign import addInt :: Int -> Int -> Int
foreign import showInt :: Int -> String

data List a = Nil | Cons a (List a)

mapList :: forall a b. (a -> b) -> List a -> List b
mapList f xs = case xs of
  Nil -> Nil
  Cons h t -> Cons (f h) (mapList f t)

foldList :: forall a b. (b -> a -> b) -> b -> List a -> b
foldList f acc xs = case xs of
  Nil -> acc
  Cons h t -> foldList f (f acc h) t

getX :: forall a r. { x :: a | r } -> a
getX r = r.x

main :: Effect Unit
main =
  let
    xs = Cons 3 (Cons 4 (Cons 5 Nil))
    ys = mapList (\n -> addInt n (getX { x: 10, tag: "purs" })) xs
    total = foldList addInt 0 ys
  in
    printLine (showInt total)
EOF
  cat << 'EOF' > "$TMP/oracle-purs/src/Main.go"
package mainffi
import (
	"fmt"
	"strconv"
)
func PrintLine(msg string) { fmt.Println(msg) }
func AddInt(a int64, b int64) int64 { return a + b }
func ShowInt(n int64) string { return strconv.FormatInt(n, 10) }
EOF
  cat << 'EOF' > "$TMP/oracle-purs/src/DataUnit.go"
package dataunit
var Unit = struct{}{}
EOF
  cp "$TMP/oracle-purs/src/Main.purs" "$TMP/oracle-mu/src/Main.purs"
  cp "$TMP/oracle-purs/src/Main.go" "$TMP/oracle-mu/src/Main.go"

  (cd "$TMP/oracle-purs" && "$TYPED_PURS" compile src/Effect.purs src/DataUnit.purs src/Main.purs --codegen corefn -o output >/dev/null 2>&1)
  (cd "$TMP/oracle-purs" && "$GOPURS_BIN" --main Main >/dev/null 2>&1)
  (cd "$TMP/oracle-purs/output" && GOWORK=off GOPROXY=off GOTOOLCHAIN=local go build -o "$TMP/oracle-purs/app" ./main)
  purs_out="$("$TMP/oracle-purs/app")"

  (cd "$TMP/oracle-mu" && "$MU_BIN" src/Main.purs output >/dev/null 2>&1)
  (cd "$TMP/oracle-mu" && "$GOPURS_BIN" --main Main >/dev/null 2>&1)
  (cd "$TMP/oracle-mu/output" && GOWORK=off GOPROXY=off GOTOOLCHAIN=local go build -o "$TMP/oracle-mu/app" ./main)
  mu_out="$("$TMP/oracle-mu/app")"

  if [[ "$mu_out" == "$purs_out" && "$mu_out" == "42" ]]; then
    ok "oracle parity: mu ($mu_out) == typed purs ($purs_out)"
  else
    ko "oracle parity mismatch: mu='$mu_out' vs purs='$purs_out'"
  fi
fi

echo "=== 3. Negative typechecking tests (must reject) ==="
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

echo "=== Summary: $pass passed, $fail failed ==="
[[ "$fail" -eq 0 ]]
