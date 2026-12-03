<p align="center">
  <img src="assets/mu-logo-badge.png" alt="mu logo" width="160" />
</p>

<h1 align="center">μ (mu)</h1>

<p align="center">
  <strong>An experimental PureScript frontend written in PureScript, emitting typed IR (<code>tcorefn</code>) for interchangeable backends. Self-hosting in one formula: <code>build(μ, source(μ)) ≃ μ</code>.</strong>
</p>

---

> [!NOTE]
> **Early experiment.** Everything here remains to be proven. `mu` is an open-ended exploration to test a vision honestly before drawing conclusions.

## Motivation

Keep software as close as possible to **pure mathematical concepts**, decoupled from hardware contingencies (memory management, diverse and future compute architectures, and low-level machine details), and let deterministic compilers handle the translation to specific targets.

This repository is the second step of a two-part question:

1. **The backend question:** *"Can a PureScript-to-Go backend written in PureScript ([`gopurs`](https://github.com/0x000000000000000000001/gopurs)) match the performance of one written in Rust ([`googoo`](https://github.com/i-am-the-slime/iris-go-backend))?"*
   Based on [recent benchmarks](https://github.com/0x000000000000000000001/altbak.pub#focus-on-gopurs--googoo-where-compilation-works-on-both-sides), the answer looks like it may be yes.
2. **The frontend question (`mu`):** *"Can a self-hosted PureScript frontend written in PureScript (compiled via `gopurs`, for example) offer the same developer experience as a Rust frontend like [Iris](https://github.com/purefunctor/purescript-iris), while taking on the fixed-point challenge of compiling itself?"*

In doing so, `mu` picks up the torch of an attempt first undertaken 12 years ago with [`purescript-in-purescript`](https://github.com/purescript/purescript-in-purescript), and revisited in several variations since (often split into separate pieces).

## Why `mu`?

The name **$\mu$** evokes a **fixed point**. Using the compiler to rebuild itself should yield an equivalent compiler: μ -> μ.

`mu` is built around three principles:

- **Pure PureScript core.** Lexing, parsing, type inference, dependency analysis, and serialization are pure functions, with minimal external dependencies so the self-hosting closure stays small.
- **Backend-agnostic, thin host shell.** Only a tiny OS boundary (`argv`, file I/O, stdout/stderr, exit code) sits outside pure PureScript. [`gopurs`](https://github.com/0x000000000000000000001/gopurs) (Go) may one of the backend used to build native binaries, but that choice is neither fundamental nor set in stone: any backend capable of consuming `tcorefn` (Go, JS, Rust, WASM, or future targets) can compile both `mu` and the programs it checks.
- **Typed IR from day one (`tcorefn`).** Rather than erasing types like standard CoreFn, `mu` emits the enriched **`tcorefn`** format (`typeTable`, `dataDecls`, `classDecls`, `foreignAnnotations`, and call-site `TypeApp`) so native AOT backends can emit unboxed target code directly.

## How it works

```text
  PureScript (.purs)
         │
         ▼
        mu           ← written in PureScript, backend-agnostic (currently built via gopurs)
         │
         ▼
  corefn.json        ← typed IR (tcorefn: ADTs, classes, types, call-site TypeApp)
         │
         ▼
  Target backend     ← interchangeable (currently gopurs → Go; could be JS, Rust, WASM, …)
         │
         ▼
   Target binary
```

## Building, Testing & Self-Hosting Bootstrap

```bash
make dev        # Fast incremental build of bin/mu (typed purs + gopurs --dev)
make build      # Optimized Release build of bin/mu (typed purs + gopurs)
bash scripts/test.sh   # 19 E2E, unboxed-Go, oracle-parity & negative typechecker tests
make bootstrap  # Rebuild mu with itself, compare typed IR, and run tests
```

### Self-Hosting Fixed Point

`make bootstrap` runs the complete two-stage self-hosting loop:

1. **Stage 1**: `bin/mu` compiles the 27 bootstrap stdlib modules (`bootstrap/lib/`) and all 16 unmodified compiler modules (`src/`) into `tcorefn`.
2. **Stage 2 binary**: `gopurs` + `go build` compile Stage 1's `tcorefn` output directly into the self-hosted native Go binary `bin/mu-stage2` (with zero Haskell `purs` involved).
3. **Stage 2 & Fixed Point**: `bin/mu-stage2` compiles the same 43 modules and verifies all 43 `corefn.json` outputs are **bit-for-bit identical** to Stage 1 (`0` bytes diff), then runs the full 19-test suite using `bin/mu-stage2`.
