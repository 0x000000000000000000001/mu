<p align="center">
  <img src="assets/mu-logo-badge.png" alt="mu logo" width="160" />
</p>

<h1 align="center">💫<br>μ (mu)</h1>

<p align="center">
  A <strong>PureScript compiler written in PureScript</strong>. Embed it directly in your PureScript backend (e.g., along with <a href="https://github.com/aristanetworks/purescript-backend-optimizer">PBO</a>) for an <strong>in-process typed IR</strong>, or run it <strong>standalone</strong> to emit it in serialized form.
</p>

---

## Performance

Because `mu` is written in PureScript, any PureScript backend can **import it directly in-process** and drop `purs`, `spago`, Node.js, and `corefn.json` disk I/O.

The whole toolchain (`mu` + PBO + backend) compiles into a **single multi-core native binary** (e.g. with [`gopurs`](https://github.com/0x000000000000000000001/gopurs)). Lower is better in the charts below.

### Frontend (`PureScript → IR`)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench-frontend-dark.svg?v=965ad540">
  <source media="(prefers-color-scheme: light)" srcset="docs/assets/bench-frontend-light.svg?v=e53e7a5c">
  <img alt="Frontend compilation time: mu vs iris TAST fork vs purs TAST fork vs purs official (lower is better)" src="docs/assets/bench-frontend-light.svg?v=e53e7a5c">
</picture>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench-frontend-ratio-purs-dark.svg?v=1a83eb51">
  <source media="(prefers-color-scheme: light)" srcset="docs/assets/bench-frontend-ratio-purs-light.svg?v=6d95accf">
  <img alt="Frontend compilation ratio vs purs official: mu vs iris TAST fork vs purs TAST fork vs purs official (lower is better)" src="docs/assets/bench-frontend-ratio-purs-light.svg?v=6d95accf">
</picture>

| Scenario | Speedup vs `purs` | Example ([`b8x`](https://github.com/0x000000000000000000001/b8x.pub/tree/main), 2,711 modules) |
| --- | :---: | --- |
| **Cold build** | **~8–10×** | `3.55 s` vs `36.26 s` |
| **Incremental (leaf edit)** | **~7–8×** | `0.21 s` vs `1.66 s` |
| **Incremental (shared module)** | **up to ~150×** | `0.19 s` vs `28.82 s` *(vs `4.51 s` `iris`)* |

### Embedded in PureScript backends *(single Go binary via `gopurs`)*

Single Go binary compiled via `gopurs`, compared to a classic pipeline (`purs` → `purescript-backend-optimizer` → codegen).

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench-embedded-ratio-dark.svg?v=a7a152a7">
  <source media="(prefers-color-scheme: light)" srcset="docs/assets/bench-embedded-ratio-light.svg?v=a0ccdeeb">
  <img alt="Embedded cold codegen compilation ratio vs baseline purs + Node flow: purescm, gopurs, and purescript-backend-erl (lower is better)" src="docs/assets/bench-embedded-ratio-light.svg?v=a0ccdeeb">
</picture>

| Backend | Codegen *(cold)* | Measured *(embedded vs `purs` + Node)* |
| --- | :---: | --- |
| [**`gopurs`**](https://github.com/0x000000000000000000001/gopurs) *(Go)* | **~5–9×** | `68.81 s` vs `346.83 s` *(51 projects)* |
| [**`purescript-backend-erl`**](https://github.com/0x000000000000000000001/purescript-backend-erl) *(Erlang, POC)* | **~3–5×** | `2.44 s` vs `8.92 s` *(532 modules)* |
| [**`purescm`**](https://github.com/0x000000000000000000001/purescm) *(Chez Scheme, POC)* | **~5–6×** | `1.03 s` vs `5.70 s` *(384 modules)* |

<sub>Full frontend & `gopurs` numbers in [`altbak.pub`](https://github.com/0x000000000000000000001/altbak.pub#compilation-times).</sub>

---

## How it fits into a backend pipeline

`mu` produces the **post-inference typed IR** (a typed superset of PureScript 0.15.x `corefn.json`), while [`purescript-backend-optimizer`](https://github.com/aristanetworks/purescript-backend-optimizer) (PBO) turns it into the **optimized IR** consumed by codegen.

![Before vs after with mu: classic purs + corefn.json + Node.js pipeline compared with a single native in-memory binary (mu -> PBO -> backend)](docs/assets/mu-pipeline.png)

If you maintain a PureScript backend, you can migrate progressively in two steps:

```text
Classic pipeline:
  purs (Haskell) → post-inference IR (serialized files) → PBO (PureScript) → optimized IR (in-process) → [your backend] (PureScript)

Step 1 (drop-in swap, zero backend changes):
  mu (PureScript) → post-inference IR (serialized files) → PBO (PureScript) → optimized IR (in-process) → [your backend] (PureScript)

Step 2 (short-circuit in-process, best performance, zero JSON I/O):
  [your backend] (PureScript, importing mu and PBO directly)
```

For backends not written in PureScript, `mu` also works as a **standalone drop-in frontend**. Standard CoreFn parsers that ignore extra type annotations can consume its serialized `corefn.json` directly:

```text
Non-PureScript backend:
  mu (PureScript) → post-inference IR (serialized files) → [your backend] (your language)
```

---

## Why `mu`?

In type theory, **μ** denotes a **fixed point**. Writing a PureScript compiler in PureScript is our way of "tying the knot" (as we like to say in the Haskell community).

![mu self-hosted fixed point: Stage 1 and Stage 2 compiling mu source in PureScript with 0 bytes diff (mu(mu) = mu)](docs/assets/mu-fixedpoint.png)

**μ** also stands for ***micro***: a microcompiler that doesn't generate JavaScript (or any other language), only the **typed IR** that backends need.

This repo is an answer to a simple question:

> "Can a self-hosted PureScript frontend written in PureScript (compiled via `gopurs`, for example) offer the same developer experience as a Rust frontend like [Iris](https://github.com/purefunctor/purescript-iris), while taking on the fixed-point challenge of compiling itself?"

Why ask this question?

Because the guiding philosophy is to keep software as close as possible to **pure mathematical concepts**, decoupled from hardware contingencies (memory management, diverse or specialized compute architectures, low-level machine details), and let **deterministic compilers** handle the translation to specific targets.

So the **higher the share of PureScript** in your codebase, the better. `mu` makes that practical for compiler backends too.

In doing so, `mu` picks up the torch of an attempt first undertaken (and aborted) with [`purescript-in-purescript`](https://github.com/purescript/purescript-in-purescript) by [Gary Burgess](https://github.com/garyb) & [Phil Freeman](https://github.com/paf31) more than a decade ago. It has been revisited in several variations since (often split into separate pieces).

---

## What it unlocks

Breaking the language barrier between a Haskell frontend (`purs`) and PureScript-written optimizers and backends unlocks capabilities that were previously impractical or impossible.

### Faster pipelines

- **Zero JSON roundtrip on the hot path**: access the typed IR directly in memory, with no `corefn.json` serialization overhead and no schema drift between Haskell and PureScript.
- **Cross-stage DAG pipelining**: as soon as a DAG level finishes typechecking in `mu`, PBO and backend codegen start processing it immediately in the same process, with no full-frontend barrier or disk flush.
- **Unified incremental cache & early cutoff**: share one incremental build graph and interface-based early cutoff across frontend, optimizer, and backend instead of maintaining separate cache layers.

### Composable, multi-backend architecture

- **Progressive migration, zero breakage**: `corefn.json` output remains fully supported for non-PureScript or JSON-based backends (`purescript-backend-erl`, `purescm`, etc.), while PureScript backends (`purescript-backend-es`, `purust`, etc.) can import `mu` as a Spago package to go in-memory and compile into a single native binary via `gopurs`.
- **Backends as regular libraries**: because the frontend, optimizer, and backends share the same in-memory PureScript typed IR, one backend can import another directly instead of gluing separate processes through files (for example, [`gopurs`](https://github.com/0x000000000000000000001/gopurs) importing [`purwgsl`](https://github.com/0x000000000000000000001/purwgsl) to compile GPU calls straight into WGSL compute shaders).
- **Backend-agnostic core (`MuHost`)**: `mu`'s core stays pure PureScript and isolates OS and parallelism primitives behind the small [`MuHost`](src/Mu/Host.purs) capability record. Any PureScript backend can plug in its own host adapter and dogfood itself end-to-end on its own target runtime.

### Self-hosted DX & dogfooding

- **Single static binary (zero GHC, zero Node.js, zero `purs`)**: compile `mu` + PBO + codegen into one standalone native binary, with no Haskell toolchain and no permanent `purs` fork to maintain (keep upstream `purs` untouched for IDE/LSP; see [`gopurs#quick-start`](https://github.com/0x000000000000000000001/gopurs#quick-start)).
- **Virtuous dogfooding loop**: since `mu` and PBO are compiled by the backend (e.g. `gopurs` or `purust`), every codegen optimization directly speeds up the compiler itself, and every bottleneck becomes a concrete benchmark.
- **One language for the whole stack**: frontend, optimizer, and backends are all PureScript, so any PureScript developer can hack across the entire compiler pipeline, embed `mu` as a library, or target other runtimes.

---

## Quick start

Follow the two-step migration path below: test `mu` as a **drop-in replacement** for `purs` first, then **embed it in-process** for maximum compilation speed and single-binary distribution.

### Step 1: Drop-in replacement via standalone CLI (or non-PureScript backends)

**Prerequisites:** [`gopurs`](https://github.com/0x000000000000000000001/gopurs#quick-start), Go 1.27+, and [Spago](https://github.com/purescript/spago) (once, to fetch PureScript library dependencies).

Build `bin/mu` from source (**zero `purs`**):

```bash
git clone https://github.com/0x000000000000000000001/mu.git && cd mu
spago fetch
make build
```

Emit serialized `corefn.json` (a typed superset of PureScript 0.15.x CoreFn). Standard CoreFn parsers that ignore extra type annotations can consume it directly, while typed AOT backends get full `typeTable`, `dataDecls`, and `classDecls`:

```bash
./bin/mu compile "src/**/*.purs" -o output
```

For existing toolchains that invoke `purs` directly (`purs --version` and `purs compile ... -g corefn`), symlink [`tools/mu-purs-shim`](tools/mu-purs-shim) as `purs` on your `PATH` to swap `purs` for `mu` with **zero changes to your backend** (`mu` only emits `corefn.json`, not JavaScript):

```bash
ln -sf "$(pwd)/tools/mu-purs-shim" /path/on/your/PATH/purs
```

### Step 2: Embed in-process in a PureScript backend

Once your backend works with `mu`, short-circuit disk serialization completely by importing `mu` and PBO directly in PureScript.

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

- **`compileSourcesInMemory`**: 100% pure PureScript multi-module compilation from `(path, source)` pairs (**zero disk I/O, zero JSON, zero FFI**).
- **`compileFilesWithHost` / `compileFilesStreamingWithHost`**: incremental, DAG-parallel compilation using an injected [`MuHost`](src/Mu/Host.purs) capability record (implement **9 OS primitives** via `Mu.Host.mkMuHost`, or use [`Mu.Host.Default.defaultHost`](src/Mu/Host/Default.purs) for Go/JS hosts).
- **`emitCoreFnJson: false`** (the default in `defaultCompileOptions`): keeps the typed IR entirely in memory and streams each compiled DAG level straight into `purescript-backend-optimizer` and your backend codegen.

See [`gopurs`](https://github.com/0x000000000000000000001/gopurs) for a complete reference embedding `mu` + PBO + codegen into a single native binary (see [`gopurs#quick-start`](https://github.com/0x000000000000000000001/gopurs#quick-start) for the end-user install flow).

---

## Status and test coverage

`mu` is currently in **public beta**, targeting PureScript 0.15.x frontend compatibility for IR/CoreFn generation. It does not emit JavaScript; keep upstream `purs` or `iris` untouched for IDE/LSP.

Run the core test suite and the 2-stage self-hosting fixed-point verification (`mu(mu) = mu`):

```bash
make test
make bootstrap
```

What is verified today:

- **Self-hosting fixed point (`make bootstrap`)**: `mu` compiles all **55** of its own PureScript modules (27 compiler + 28 bootstrap stdlib) across two native stages with **0 bytes diff** across all emitted `corefn.json` files.
- **Core regression suite (`make test`)**: **35** end-to-end and contract checks covering multi-module compilation, oracle parity against typed `purs`, negative typechecking and exhaustivity/pattern guards, TAST v1/v2/v3 JSON schema & early cutoff, pure zero-FFI `Mu.Api` isolation, and structured `--json-errors` / `--censor-codes` / `--strict` diagnostics.
- **Real-world ecosystem validation**: compiles multi-thousand-module workspaces (including [`b8x`](https://github.com/0x000000000000000000001/b8x.pub/tree/main) with **2,711 modules** and **51** `gopurs` library projects), powers **6 autonomous PureScript backends** (`gopurs`, `javapurs`, `phpurs`, `purust`, `sharpurs`, `purwgsl`), and has been validated in embedded POCs on `purescript-backend-erl` and `purescm`.

---

## Contributing

Issues, bug reports, and pull requests are very welcome (**AI-assisted contributions are accepted** as long as changes are tested and verified).

Before opening a PR, run `make test` and `make bootstrap` to verify regression checks and 2-stage fixed-point self-hosting.

---

## Credits and license

Inspired by [`purescript-in-purescript`](https://github.com/purescript/purescript-in-purescript) (Gary Burgess & Phil Freeman) and [`purescript-iris`](https://github.com/purefunctor/purescript-iris), built to pair with Arista's [`purescript-backend-optimizer`](https://github.com/aristanetworks/purescript-backend-optimizer) and [`gopurs`](https://github.com/0x000000000000000000001/gopurs).

[MIT License](LICENSE)
