#!/usr/bin/env bash
# Build native mu binary via purust using sibling purust-* FFI packages.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
HTDOCS="$(cd "$ROOT/.." && pwd)"
PURUST_BIN="${PURUST_BIN:-$HTDOCS/purust/purust/bin/purust}"
LIB_ROOT="${PURUST_LIBRARY_ROOT:-$HTDOCS/purust}"
WORK="${MU_RUST_WORK:-/tmp/mu-rust-build}"
OUT_BIN="${MU_RUST_OUTPUT:-$ROOT/bin/mu}"
PROFILE_FLAG=""
KEEP_WORKSPACE=0

while [[ $# -gt 0 ]]; do
  case "$1" in
    --dev) PROFILE_FLAG="--dev"; shift ;;
    --keep-workspace) KEEP_WORKSPACE=1; shift ;;
    --output) OUT_BIN="$2"; shift 2 ;;
    *) echo "Unknown option: $1" >&2; exit 1 ;;
  esac
done

if [[ "$PURUST_BIN" == */* ]]; then
  PURUST_BIN="$(cd "$(dirname "$PURUST_BIN")" && pwd)/$(basename "$PURUST_BIN")"
fi
if [[ ! -x "$PURUST_BIN" ]]; then
  echo "Error: purust executable not found: $PURUST_BIN" >&2
  exit 1
fi

mkdir -p "$(dirname "$OUT_BIN")"
OUT_ABS="$(cd "$(dirname "$OUT_BIN")" && pwd)/$(basename "$OUT_BIN")"

rm -rf "$WORK"
mkdir -p "$WORK/output"
ln -s "$ROOT/src" "$WORK/src"
ln -s "$ROOT/.spago" "$WORK/.spago"
cp "$ROOT/spago.lock" "$WORK/spago.lock"
cp "$ROOT/Cargo.toml" "$WORK/Cargo.toml"

{
  awk '
    /^package:/ { in_pkg = 1 }
    /^workspace:/ { in_pkg = 0 }
    in_pkg { print }
  ' "$ROOT/spago.yaml"
  echo "workspace:"
  echo "  packageSet:"
  echo "    registry: 77.7.0"
  echo "  extraPackages:"
  for d in "$LIB_ROOT"/purust-*; do
    if [[ -d "$d" && -f "$d/spago.yaml" ]]; then
      base="$(basename "$d")"
      pkg="${base#purust-}"
      echo "    $pkg:"
      echo "      path: \"$d\""
    fi
  done
} > "$WORK/spago.yaml"

flags=(--output "$WORK/output" --main Mu.Cli -o "$OUT_ABS")
if [[ -n "$PROFILE_FLAG" ]]; then
  flags=("$PROFILE_FLAG" "${flags[@]}")
fi

(
  cd "$WORK"
  "$PURUST_BIN" "${flags[@]}"
)

if [[ "$KEEP_WORKSPACE" != "1" ]]; then
  rm -rf "$WORK"
fi
