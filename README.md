<p align="center">
  <img src="assets/mu-logo-badge.png" alt="mu logo" width="160" />
</p>

<h1 align="center">μ (mu)</h1>

<p align="center">
  <strong>An experimental PureScript compiler engine written in PureScript: embed it directly in your PureScript backend (e.g., along with <a href="https://github.com/aristanetworks/purescript-backend-optimizer">PBO</a>) for an in-process typed IR, or run it standalone to emit it in serialized form.</strong>
</p>

---

> [!NOTE]
> **Early experiment.** Everything here remains to be proven. `mu` is an open-ended exploration to test a vision honestly before drawing conclusions.

## Motivation

Keep software as close as possible to **pure mathematical concepts**, decoupled from hardware contingencies (memory management, diverse and future compute architectures, and low-level machine details), and let deterministic compilers handle the translation to specific targets. 

This repo will therefore avoid low-level languages like Rust, C, Zig, etc. (They will preferably be the object of dedicated and autonomous backends, like [`gopurs`](https://github.com/0x000000000000000000001/gopurs), [`purust`](https://github.com/0x000000000000000000001/purust)....). Everything here will be written in PureScript.

The repo is also the second step of a two-part question:

1. **The backend question:** *"Can a PureScript-to-Go backend written in PureScript ([`gopurs`](https://github.com/0x000000000000000000001/gopurs)) match the performance of one written in Rust ([`googoo`](https://github.com/i-am-the-slime/iris-go-backend))?"*
   Based on [recent benchmarks](https://github.com/0x000000000000000000001/altbak.pub#focus-on-gopurs--googoo-where-compilation-works-on-both-sides), the answer looks like it may be yes.
2. **The frontend question (`mu`):** *"Can a self-hosted PureScript frontend written in PureScript (compiled via `gopurs`, for example) offer the same developer experience as a Rust frontend like [Iris](https://github.com/purefunctor/purescript-iris), while taking on the fixed-point challenge of compiling itself?"*

In doing so, `mu` picks up the torch of an attempt first undertaken 12 years ago with [`purescript-in-purescript`](https://github.com/purescript/purescript-in-purescript), and revisited in several variations since (often split into separate pieces).

## Why `mu`?

The name **$\mu$** evokes a **fixed point**. Using the compiler to rebuild itself should yield an equivalent compiler: μ -> μ.

---

(WIP, more info soon.)