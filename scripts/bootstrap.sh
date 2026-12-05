#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
MU_STAGE1="${MU_STAGE1:-$ROOT/bin/mu}"
MU_STAGE2="${MU_STAGE2:-$ROOT/bin/mu-stage2}"
if [[ -z "${GOPURS_BIN:-}" ]]; then
  if [[ -x "$ROOT/../gopurs/gopurs/bin/gopurs" ]]; then
    GOPURS_BIN="$ROOT/../gopurs/gopurs/bin/gopurs"
  else
    GOPURS_BIN="$(command -v gopurs 2>/dev/null || echo gopurs)"
  fi
fi
BOOTSTRAP_DIR="$ROOT/.bootstrap"
BOOTSTRAP_MODE="${BOOTSTRAP_MODE:-dev}"

if [[ ! -x "$MU_STAGE1" ]]; then
  echo "error: stage-1 binary not found at $MU_STAGE1 (run 'make dev' or 'make build' first)" >&2
  exit 1
fi

if [[ ! -x "$GOPURS_BIN" ]]; then
  echo "error: gopurs binary not found at $GOPURS_BIN" >&2
  exit 1
fi

cd "$ROOT"

SOURCES=()
while IFS= read -r f; do
  SOURCES+=("$f")
done < <(find bootstrap/lib src -name '*.purs' | sort)

echo "=== Self-Hosting Bootstrap: mu(mu) = mu ==="
echo "  sources: ${#SOURCES[@]} PureScript modules (bootstrap/lib + src)"

rm -rf "$BOOTSTRAP_DIR"
mkdir -p "$BOOTSTRAP_DIR/stage1" "$BOOTSTRAP_DIR/stage2"
ln -s ../../src "$BOOTSTRAP_DIR/stage1/src"
ln -s ../../bootstrap "$BOOTSTRAP_DIR/stage1/bootstrap"

echo "=== 1. Stage 1: bin/mu compiles bootstrap/lib + src -> tcorefn ==="
"$MU_STAGE1" compile "${SOURCES[@]}" -o "$BOOTSTRAP_DIR/stage1/output" >/dev/null
stage1_count="$(find "$BOOTSTRAP_DIR/stage1/output" -mindepth 2 -maxdepth 2 -name corefn.json | wc -l | tr -d ' ')"
echo "  [OK] Stage 1 emitted $stage1_count tcorefn modules"

echo "=== 2. Compile Stage 1 tcorefn -> native Go binary bin/mu-stage2 (zero Haskell purs) ==="
GOPURS_FLAGS=(--main Mu.Cli)
if [[ "$BOOTSTRAP_MODE" == "dev" ]]; then
  GOPURS_FLAGS=(--dev --main Mu.Cli)
fi
(cd "$BOOTSTRAP_DIR/stage1" && "$GOPURS_BIN" "${GOPURS_FLAGS[@]}" >/dev/null)
mkdir -p "$ROOT/bin"
(cd "$BOOTSTRAP_DIR/stage1/output" && GOWORK=off GOPROXY=off GOTOOLCHAIN=local go build -trimpath -o "$MU_STAGE2" ./main)
ver="$("$MU_STAGE2" --version)"
echo "  [OK] Built self-hosted $MU_STAGE2 ($ver)"

echo "=== 3. Stage 2: bin/mu-stage2 compiles bootstrap/lib + src -> tcorefn ==="
"$MU_STAGE2" compile "${SOURCES[@]}" -o "$BOOTSTRAP_DIR/stage2/output" >/dev/null
stage2_count="$(find "$BOOTSTRAP_DIR/stage2/output" -mindepth 2 -maxdepth 2 -name corefn.json | wc -l | tr -d ' ')"
echo "  [OK] Stage 2 emitted $stage2_count tcorefn modules"

echo "=== 4. Fixed-point verification: diff Stage 1 vs Stage 2 corefn.json ==="
if [[ "$stage1_count" != "$stage2_count" ]]; then
  echo "  [FAIL] Module count mismatch: Stage 1=$stage1_count vs Stage 2=$stage2_count" >&2
  exit 1
fi

diffs=0
total=0
for f2 in "$BOOTSTRAP_DIR/stage2/output"/*/corefn.json; do
  mod="$(basename "$(dirname "$f2")")"
  f1="$BOOTSTRAP_DIR/stage1/output/$mod/corefn.json"
  total=$((total + 1))
  if [[ ! -f "$f1" ]]; then
    echo "  [FAIL] Missing Stage 1 output for $mod" >&2
    diffs=$((diffs + 1))
  elif ! diff -u "$f1" "$f2" >/dev/null; then
    echo "  [FAIL] Stage 1 != Stage 2 for $mod" >&2
    diffs=$((diffs + 1))
  fi
done

if [[ "$diffs" -ne 0 ]]; then
  echo "  [FAIL] Fixed-point mismatch in $diffs/$total modules" >&2
  exit 1
fi

hash1="$(for f in "$BOOTSTRAP_DIR/stage1/output"/*/corefn.json; do shasum -a 256 "$f" | awk '{print $1}'; done | shasum -a 256 | awk '{print $1}')"
hash2="$(for f in "$BOOTSTRAP_DIR/stage2/output"/*/corefn.json; do shasum -a 256 "$f" | awk '{print $1}'; done | shasum -a 256 | awk '{print $1}')"
echo "  [PASS] Fixed point reached: $total/$total corefn.json files bit-for-bit identical (0 bytes diff)"
echo "         Stage 1 SHA-256: $hash1"
echo "         Stage 2 SHA-256: $hash2"

echo "=== 5. Verify self-hosted bin/mu-stage2 passes full test suite ==="
MU_BIN="$MU_STAGE2" bash "$ROOT/scripts/test.sh"
