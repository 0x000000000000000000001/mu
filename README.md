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

μ also stands for *micro*, which fits the nature of the compiler: a microcompiler that doesn't generate JavaScript (or any other language), only the IR that backends need to do so. 

The repo is an answer to this question:

"Can a self-hosted PureScript frontend written in PureScript (compiled via `gopurs`, for example) offer the same developer experience as a Rust frontend like [Iris](https://github.com/purefunctor/purescript-iris), while taking on the fixed-point challenge of compiling itself?"

Why asking this question?

Because the guiding philosophy is to keep software as close as possible to **pure mathematical concepts**, decoupled from hardware contingencies (memory management, diverse/specialized/future compute architectures/chips, low-level machine details...), and let deterministic compilers handle the translation to specific targets. 

So… the higher the share of PureScript in your codebase, the better. This engine will make that easier for compiler backends.

In doing so, `mu` picks up the torch of an attempt first undertaken (and aborted) with [`purescript-in-purescript`](https://github.com/purescript/purescript-in-purescript), by [Gary Burgess](https://github.com/garyb) & [Phil Freeman](https://github.com/paf31) more than a decade ago. It has been revisited in several variations since (often split into separate pieces).

---

## Performance

Because `mu` is written in PureScript, any PureScript backend can **import it directly in-process** (dropping `purs`, `spago`, Node.js, and `corefn.json` disk I/O) and compile the whole toolchain (`mu` + PBO + backend) into a **single multi-core native binary** (e.g. with [`gopurs`](https://github.com/0x000000000000000000001/gopurs)). Lower is better in the charts below.

### Frontend (`PureScript → IR`)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench-frontend-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="docs/assets/bench-frontend-light.svg">
  <img alt="Frontend compilation time: mu vs iris TAST fork vs purs TAST fork vs purs official (lower is better)" src="docs/assets/bench-frontend-light.svg">
</picture>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench-frontend-ratio-purs-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="docs/assets/bench-frontend-ratio-purs-light.svg">
  <img alt="Frontend compilation ratio vs purs official: mu vs iris TAST fork vs purs TAST fork vs purs official (lower is better)" src="docs/assets/bench-frontend-ratio-purs-light.svg">
</picture>

| Scenario | Speedup vs `purs` | Example ([`b8x`](https://github.com/0x000000000000000000001/b8x.pub/tree/main), 2,711 modules) |
| --- | :---: | --- |
| **Cold build** | **~8–10×** | `3.55 s` vs `36.26 s` |
| **Incremental (leaf edit)** | **~7–8×** | `0.21 s` vs `1.66 s` |
| **Incremental (shared module)** | **up to ~150×** | `0.19 s` vs `28.82 s` *(vs `4.51 s` `iris`)* |

### Embedded in PureScript backends *(single Go binary via `gopurs`)*

Single Go binary compiled via `gopurs`, compared to a more classic flow (i.e., `purs` -> `purescript-backend-optimizer` -> ...).

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench-embedded-ratio-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="docs/assets/bench-embedded-ratio-light.svg">
  <img alt="Embedded cold codegen compilation ratio vs baseline purs + Node flow: purescm, gopurs, and purescript-backend-erl (lower is better)" src="docs/assets/bench-embedded-ratio-light.svg">
</picture>

| Backend | Codegen *(cold)* | Measured *(embedded vs `purs` + Node)* |
| --- | :---: | --- |
| [**`gopurs`**](https://github.com/0x000000000000000000001/gopurs) *(Go)* | **~5–9×** | `68.81 s` vs `346.83 s` *(51 projects)* |
| [**`purescript-backend-erl`**](https://github.com/0x000000000000000000001/purescript-backend-erl) *(Erlang, POC)* | **~3–5×** | `2.44 s` vs `8.92 s` *(532 modules)* |
| [**`purescm`**](https://github.com/0x000000000000000000001/purescm) *(Chez Scheme, POC)* | **~5–6×** | `1.03 s` vs `5.70 s` *(384 modules)* |

<sub>Full frontend & `gopurs` numbers in [`altbak.pub`](https://github.com/0x000000000000000000001/altbak.pub#compilation-times).</sub>

---

## Quick start

### Option 1: Embedding in a PureScript backend

Add `mu` to your `spago.yaml`:

```yaml
package:
  dependencies:
    - mu

workspace:
  extraPackages:
    mu:
      git: https://github.com/0x000000000000000000001/mu.git
      ref: main # pin a commit SHA for reproducible builds
```

Key entry points in [`Mu.Api`](src/Mu/Api.purs):

- **`compileSourcesInMemory`**: 100% pure PureScript multi-module compilation from `(path, source)` pairs (zero disk I/O, zero JSON, zero FFI).
- **`compileFilesWithHost` / `compileFilesStreamingWithHost`**: incremental, DAG-parallel compilation using an injected [`MuHost`](src/Mu/Host.purs) capability record (implement just 9 OS primitives via `Mu.Host.mkMuHost`, or use [`Mu.Host.Default.defaultHost`](src/Mu/Host/Default.purs) for Go/JS hosts).
- Leave `emitCoreFnJson: false` (the default in `defaultCompileOptions`) to keep the typed IR entirely in memory and stream each compiled DAG level straight into `purescript-backend-optimizer` and your backend codegen.

See [`gopurs`](https://github.com/0x000000000000000000001/gopurs) for a complete reference embedding `mu` + PBO + codegen into a single native binary.

### Option 2: Standalone CLI

Prerequisites: [`gopurs`](https://github.com/0x000000000000000000001/gopurs#quick-start), Go 1.27+, and [Spago](https://github.com/purescript/spago) (once, to fetch PureScript library dependencies).

Build `bin/mu` from source (zero `purs`):

```bash
git clone https://github.com/0x000000000000000000001/mu.git && cd mu
spago fetch
make build
```

Emit serialized `corefn.json`, a typed superset of PureScript 0.15.x CoreFn (standard CoreFn parsers that ignore extra type annotations can consume it directly, while typed AOT backends get full `typeTable`, `dataDecls`, and `classDecls`):

```bash
# Direct invocation
./bin/mu compile "src/**/*.purs" -o output

# Drop-in `purs compile` compatibility mode (e.g. for Spago or existing backends)
./bin/mu purs compile "src/**/*.purs" -o output
```

You can also symlink [`tools/mu-purs-shim`](tools/mu-purs-shim) as `purs` on your `PATH` to swap `mu` in front of existing toolchains.

Run the test suite and the 2-stage self-hosting fixed-point check (`mu(mu) = mu`):

```bash
make test
make bootstrap
```

---

## License

[MIT License](LICENSE)
