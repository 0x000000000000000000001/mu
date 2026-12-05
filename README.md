<p align="center">
  <img src="assets/mu-logo-badge.png" alt="mu logo" width="160" />
</p>

<h1 align="center">💫<br>μ (mu)</h1>

<p align="center">
  A <strong>PureScript compiler written in PureScript</strong>. Embed it directly in your PureScript backend (e.g., along with <a href="https://github.com/aristanetworks/purescript-backend-optimizer">PBO</a>) for an <strong>in-process typed IR</strong>, or run it <strong>standalone</strong> to emit it in serialized form.
</p>

---

## Why `mu`?

In type theory, μ denotes a fixed point. Writing a PureScript compiler in PureScript is our way of "tying the knot" (as we like to say in the Haskell community).

The repo is the second step of a two-part question:

1. **The backend question:** *"Can a PureScript-to-Go backend written in PureScript ([`gopurs`](https://github.com/0x000000000000000000001/gopurs)) match the performance of one written in Rust ([`googoo`](https://github.com/i-am-the-slime/iris-go-backend))?"*
   Based on [recent benchmarks](https://github.com/0x000000000000000000001/altbak.pub#focus-on-gopurs--googoo-where-compilation-works-on-both-sides), the answer looks like it may be yes.
2. **The frontend question (`mu`):** *"Can a self-hosted PureScript frontend written in PureScript (compiled via `gopurs`, for example) offer the same developer experience as a Rust frontend like [Iris](https://github.com/purefunctor/purescript-iris), while taking on the fixed-point challenge of compiling itself?"*

But why asking this question?

Because the guiding philosophy is to keep software as close as possible to **pure mathematical concepts**, decoupled from hardware contingencies (memory management, diverse/specialized/future compute architectures/chips, low-level machine details...), and let deterministic compilers handle the translation to specific targets. 

So… the higher the share of PureScript in your codebase, the better. This engine will make that easier for compiler backends.

In doing so, `mu` picks up the torch of an attempt first undertaken (and aborted) with [`purescript-in-purescript`](https://github.com/purescript/purescript-in-purescript), by [Gary Burgess](https://github.com/garyb) & [Phil Freeman](https://github.com/paf31) more than a decade ago. It has been revisited in several variations since (often split into separate pieces).

---

## Performance

Because `mu` is written in PureScript, any PureScript-based backend can **import it directly in-process** — removing external `purs`/`spago`/`node` processes and `corefn.json` disk roundtrips — and compile the entire toolchain (frontend + PBO + backend) into a **single multi-core native binary** (e.g. with [`gopurs`](https://github.com/0x000000000000000000001/gopurs)).

Ballpark compilation speedups unlocked by `mu` and its embeddability (higher factor = faster):

| Scope | Baseline | With `mu` (embedded + native Go) | Ballpark speedup | Notes / Workloads |
| --- | --- | --- | --- | --- |
| **Frontend only — Cold** (`PS → IR`) | `purs` (Haskell) | `mu` | **~8–10×** | `0.10–0.12×` across 186–2,711 modules (`altbak.pub`, `b8x`, `backend-erl`) |
| **Frontend only — Inc (leaf edit)** | `purs` (Haskell) | `mu` | **~7–8×** | `0.12–0.14×` on 1-file leaf edits (`13–210 ms`) |
| **Frontend only — Inc (shared module)** | `purs` (Haskell) | `mu` | **up to ~150×** | `b8x` `Util.Json.String`: `0.19 s` vs `28.82 s` (`purs`) / `4.51 s` (`iris`) |
| **Embedded in a PS backend — Cold** *(e.g. `purescript-backend-erl`, `PS → .erl`)* | `purs` + Node.js backend | Single Go binary (`mu` + PBO + backend) | **~3–5×** | `3.3×` on 346 modules (`2.0 s` vs `6.7 s`), `5.1×` on 186 modules (`0.44 s` vs `2.24 s`); **~5–7×** vs `purs` + `purerl` |
| **↳ incl. target compiler** *(`PS → .beam` via `erlc`)* | `purs` + Node.js + `erlc` | Single Go binary + `erlc` | **~1.5–2×** | `1.45–1.91×` end-to-end despite fixed `erlc` time |
| **Backend host only** *(Go multi-core vs Node.js)* | Node.js bundle (`corefn.json`) | Native Go binary (`--from-corefn`) | **~1.5–2.3×** *(Erl)*<br>**~5–9×** *(Go)* | Multi-core parallel PBO + codegen in shared memory; **~14×** in `gopurs --dev` |
| **Full native AOT pipeline** *(`gopurs` + `go build`, `b8x` 2,711 modules)* | `purs → JS` (unoptimized) | `gopurs` (`mu` + PBO + `go build`) | **~1.7×** *(Release)*<br>**~5×** *(`--dev`)* | Full cold + incremental suite (`28.2 s` Rel / `9.4 s` `--dev` vs `48.2 s` `purs → JS`); on par with Rust [`googoo`](https://github.com/i-am-the-slime/iris-go-backend) |

<sub>Measured on Apple M4 Pro (macOS arm64, Go 1.27, Node 24 / V8, `purs 0.15.15`, Erlang/OTP 29; 1 warmup + 5-run medians). Full tables and reproducible suites in [`altbak.pub` — Compilation times](https://github.com/0x000000000000000000001/altbak.pub#compilation-times).</sub>

---

WIP... more info soon.
