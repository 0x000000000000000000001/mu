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
LTO_MODE="${MU_RUST_LTO:-}"
if [[ -z "$LTO_MODE" ]]; then
  if [[ "$(uname -s)" == "Darwin" ]]; then
    if [[ -x "$(rustc --print sysroot)/lib/rustlib/aarch64-apple-darwin/bin/gcc-ld/ld64.lld" ]]; then
      LTO_MODE="thin"
    else
      LTO_MODE="off"
    fi
  else
    LTO_MODE="thin"
  fi
fi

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

flags=(--rust-only --no-auto-par --output "$WORK/output" --main Mu.Cli)
if [[ -n "$PROFILE_FLAG" ]]; then
  flags=("$PROFILE_FLAG" "${flags[@]}")
fi

(
  cd "$WORK"
  "$PURUST_BIN" "${flags[@]}"
)

CARGO_ARGS=(build --manifest-path "$WORK/output/purust_output/Cargo.toml" --bin purust_output)
BUILT_SUBDIR="release"
if [[ -n "$PROFILE_FLAG" ]]; then
  BUILT_SUBDIR="debug"
else
  CARGO_ARGS+=(--release)
fi

EXTRA_RUSTFLAGS=""
TARGET=""
if [[ "$(uname -s)" == "Darwin" && "$LTO_MODE" != "off" && -z "$PROFILE_FLAG" ]]; then
  GCC_LD_DIR="$(rustc --print sysroot)/lib/rustlib/aarch64-apple-darwin/bin/gcc-ld"
  if [[ -x "$GCC_LD_DIR/ld64.lld" ]]; then
    TARGET="aarch64-apple-darwin"
    CARGO_ARGS+=(--target "$TARGET")
    EXTRA_RUSTFLAGS="-C link-arg=-B$GCC_LD_DIR -C link-arg=-fuse-ld=lld"
  fi
fi
if [[ -n "$TARGET" ]]; then
  BUILT_BIN="$WORK/output/purust_output/target/$TARGET/$BUILT_SUBDIR/purust_output"
else
  BUILT_BIN="$WORK/output/purust_output/target/$BUILT_SUBDIR/purust_output"
fi

if [[ -n "$EXTRA_RUSTFLAGS" && "$TARGET" == "aarch64-apple-darwin" ]]; then
  CARGO_PROFILE_RELEASE_LTO="$LTO_MODE" CARGO_TARGET_AARCH64_APPLE_DARWIN_RUSTFLAGS="$EXTRA_RUSTFLAGS" cargo "${CARGO_ARGS[@]}"
elif [[ -n "$EXTRA_RUSTFLAGS" ]]; then
  CARGO_PROFILE_RELEASE_LTO="$LTO_MODE" RUSTFLAGS="$EXTRA_RUSTFLAGS" cargo "${CARGO_ARGS[@]}"
else
  CARGO_PROFILE_RELEASE_LTO="$LTO_MODE" cargo "${CARGO_ARGS[@]}"
fi

tmp_bin="$(mktemp "$(dirname "$OUT_ABS")/.mu.XXXXXX")"
cp "$BUILT_BIN" "$tmp_bin"
if [[ -z "$PROFILE_FLAG" ]] && command -v strip >/dev/null 2>&1; then
  strip "$tmp_bin" || true
fi
chmod 0755 "$tmp_bin"
mv -f "$tmp_bin" "$OUT_ABS"

if [[ "$KEEP_WORKSPACE" != "1" ]]; then
  rm -rf "$WORK"
fi
