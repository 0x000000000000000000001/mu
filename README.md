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

The repo is an answer to this question:

"Can a self-hosted PureScript frontend written in PureScript (compiled via `gopurs`, for example) offer the same developer experience as a Rust frontend like [Iris](https://github.com/purefunctor/purescript-iris), while taking on the fixed-point challenge of compiling itself?"

Why asking this question?

Because the guiding philosophy is to keep software as close as possible to **pure mathematical concepts**, decoupled from hardware contingencies (memory management, diverse/specialized/future compute architectures/chips, low-level machine details...), and let deterministic compilers handle the translation to specific targets. 

So… the higher the share of PureScript in your codebase, the better. This engine will make that easier for compiler backends.

In doing so, `mu` picks up the torch of an attempt first undertaken (and aborted) with [`purescript-in-purescript`](https://github.com/purescript/purescript-in-purescript), by [Gary Burgess](https://github.com/garyb) & [Phil Freeman](https://github.com/paf31) more than a decade ago. It has been revisited in several variations since (often split into separate pieces).

---

## Performance

Because `mu` is written in PureScript, any PureScript backend can **import it directly in-process** — dropping `purs`, `spago`, Node.js, and `corefn.json` disk I/O — and compile the whole toolchain (`mu` + PBO + backend) into a **single multi-core native binary** (e.g. with [`gopurs`](https://github.com/0x000000000000000000001/gopurs)).

### Frontend (`PureScript → IR`)

| Scenario | Speedup vs `purs` | Example (`b8x`, 2,711 modules) |
| --- | :---: | --- |
| **Cold build** | **~8–10×** | `3.55 s` vs `36.26 s` |
| **Incremental (leaf edit)** | **~7–8×** | `0.21 s` vs `1.66 s` |
| **Incremental (shared module)** | **up to ~150×** | `0.19 s` vs `28.82 s` *(vs `4.51 s` `iris`)* |

### Embedded in PureScript backends *(single Go binary via `gopurs`)*

| Backend | Codegen *(cold)* | Incl. target compiler | Highlight |
| --- | :---: | :---: | --- |
| [**`gopurs`**](https://github.com/0x000000000000000000001/gopurs) *(Go)* | **~5–9×** *(vs JS host)* | **~1.7×** Rel / **~5×** `--dev` *(vs `purs → JS`)* | Matches Rust [`googoo`](https://github.com/i-am-the-slime/iris-go-backend) |
| [**`purescript-backend-erl`**](https://github.com/0x000000000000000000001/purescript-backend-erl) *(Erlang)* | **~3–5×** *(vs `purs` + Node)* | **~1.5–2×** *(+ `erlc`)* | **~5–7×** vs `purs` + `purerl` |
| [**`purescm`**](https://github.com/0x000000000000000000001/purescm) *(Chez Scheme)* | **~5–6×** *(vs `purs` + Node)* | **~2.2×** *(+ Chez `-O3`)* | `b8x` in `32.6 s` *(Node OOMs at 16 GB)* |

<sub>Apple M4 Pro (macOS arm64, Go 1.27, Node 24, `purs 0.15.15`, Erlang/OTP 29, Chez Scheme 10.4.1; medians). Full numbers in [`altbak.pub`](https://github.com/0x000000000000000000001/altbak.pub#compilation-times).</sub>

---

WIP... more info soon.
