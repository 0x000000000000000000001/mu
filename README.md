<p align="center">
  <img src="assets/mu-logo-badge.png" alt="mu logo" width="160" />
</p>

<h1 align="center">💫<br>μ (mu)</h1>

<p align="center">
  An experimental <strong>PureScript compiler written in PureScript</strong>. Embed it directly in your PureScript backend (e.g., along with <a href="https://github.com/aristanetworks/purescript-backend-optimizer">PBO</a>) for an <strong>in-process typed IR</strong>, or run it <strong>standalone</strong> to emit it in serialized form.
</p>

---

## Why `mu`?

The name **$\mu$** evokes a **fixed point**, in type theory. By writing a PureScript compiler in PureScript, we are "tying the knot" (as we like to say in the Haskell community).

The repo is the second step of a two-part question:

1. **The backend question:** *"Can a PureScript-to-Go backend written in PureScript ([`gopurs`](https://github.com/0x000000000000000000001/gopurs)) match the performance of one written in Rust ([`googoo`](https://github.com/i-am-the-slime/iris-go-backend))?"*
   Based on [recent benchmarks](https://github.com/0x000000000000000000001/altbak.pub#focus-on-gopurs--googoo-where-compilation-works-on-both-sides), the answer looks like it may be yes.
2. **The frontend question (`mu`):** *"Can a self-hosted PureScript frontend written in PureScript (compiled via `gopurs`, for example) offer the same developer experience as a Rust frontend like [Iris](https://github.com/purefunctor/purescript-iris), while taking on the fixed-point challenge of compiling itself?"*

But why asking this question?

Because the guiding philosophy is to keep software as close as possible to **pure mathematical concepts**, decoupled from hardware contingencies (memory management, diverse/specialized/future compute architectures/chips, low-level machine details...), and let deterministic compilers handle the translation to specific targets. 

So… the higher the share of PureScript in your codebase, the better. This engine will make that easier for compiler backends.

In doing so, `mu` picks up the torch of an attempt first undertaken (and aborted), by [Gary Burgess](https://github.com/garyb) & [Phil Freeman](https://github.com/paf31) more than a decade ago, with [`purescript-in-purescript`](https://github.com/purescript/purescript-in-purescript). It has been revisited in several variations since (often split into separate pieces).

---

(WIP, more info soon.)