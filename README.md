<p align="center">
  <img src="assets/mu-logo-badge.png" alt="mu logo" width="160" />
</p>

<h1 align="center">μ (mu)</h1>

<p align="center">
  <strong>An experimental self-hosted PureScript frontend written in PureScript, compiled to native Go via <a href="https://github.com/0x000000000000000000001/gopurs">gopurs</a>.</strong>
</p>

---

> [!NOTE]
> **Early experiment.** Everything here remains to be proven. `mu` is an open-ended exploration to test a vision honestly before drawing conclusions.

## The Vision

Keep software as close as possible to **pure mathematical concepts** — decoupled from hardware contingencies (memory management, diverse and future compute architectures, and low-level machine details) — and let deterministic compilers handle the translation to specific targets.

This repository is the second step of a two-part question:

1. **The backend question** — *"Can a PureScript-to-Go backend written in PureScript ([`gopurs`](https://github.com/0x000000000000000000001/gopurs)) match the performance of one written in Rust (`googoo`)?"*
   Based on recent benchmarks, the answer looks like it may be yes.
2. **The frontend question (`mu`)** — *"Can a self-hosted PureScript frontend written in PureScript (compiled via `gopurs`, for example) offer the same developer experience as a Rust frontend like [Iris](https://github.com/purefunctor/purescript-iris), while taking on the fixed-point challenge of compiling itself?"*

## Why `mu`?

In type theory and functional programming, **$\mu$** denotes a **fixed point**. A self-hosted compiler is literally one: compile the compiler with itself, and the output reproduces the same compiler ($C(S) = S$).

`mu` is built around three principles:

- **Pure PureScript core.** Lexing, parsing, type inference, dependency analysis, and serialization are pure functions — no heavy runtime or FFI dependencies (`node-fs`, `node-process`, `argonaut`, `aff`) in the core, keeping the self-hosting closure minimal.
- **Native Go binary, thin host shell.** Compiled ahead of time with [`gopurs`](https://github.com/0x000000000000000000001/gopurs), leaving only a tiny OS boundary (`argv`, file I/O, stdout/stderr, exit code).
- **Typed IR from day one (`tcorefn`).** Rather than erasing types like standard CoreFn, `mu` emits the enriched **`tcorefn`** format (`typeTable`, `dataDecls`, `classDecls`, `foreignAnnotations`, and call-site `TypeApp`) so native AOT backends can emit unboxed target code directly.

## How it works

```text
  PureScript (.purs)
         │
         ▼
        mu           ← written in PureScript, compiled to native Go
         │
         ▼
  corefn.json        ← typed IR (tcorefn: ADTs, types, call-site TypeApp)
         │
         ▼
      gopurs         ← optimizes & emits unboxed Go (via purescript-backend-optimizer)
         │
         ▼
   Native Go binary
```

The bootstrapping fixed point:

```text
  Stage 1:  purs   ──►  mu sources  ──►  gopurs  ──►  mu-v1
  Stage 2:  mu-v1  ──►  mu sources  ──►  gopurs  ──►  mu-v2   (fixed point when mu-v1 ≡ mu-v2)
```
