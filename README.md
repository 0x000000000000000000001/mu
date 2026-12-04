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

## Embedding `mu` as a Zero-FFI Library (`MuHost` Capability Passing)

`mu` is designed so that **no backend-specific FFI files (`.rs`, `.php`, `.java`, `.cs`, etc.) ever need to be added to `mu`**.

- **100% PureScript core (`Mu.Api`)**: Neither `Mu.Api` nor any module in its transitive import graph (`Mu.Pure`, `Mu.Host`, `Mu.Driver`, `Mu.Check`, `Mu.Type.*`, `Mu.CoreFn.*`, `Mu.Syntax.*`, `Mu.Module.*`, `Mu.Diagnostic`) imports `Mu.FFI.Host` or `Mu.Host.Default`.
- **Pure in-memory compilation (zero FFI, zero disk I/O)**:
  ```purescript
  import Mu.Api (compileSourcesInMemory, moduleToJson)

  -- Compiles `(path, source)` pairs directly to full TAST `CoreFn.Module` values
  -- using 100% pure PureScript fallbacks (`Mu.Pure`).
  result = compileSourcesInMemory [ { path: "Main.purs", source: "..." } ]
  ```
- **Filesystem / incremental / DAG-parallel compilation (`MuHost`)**:
  Backends that embed `mu` supply their own `MuHost` record from their own repository (or a small companion package such as `mu-host-<backend>`) and call:
  - `Mu.Api.compileFilesWithHost :: MuHost -> CompileOptions -> Array String -> Effect (Either (Array Diagnostic) CompileResult)`
  - `Mu.Api.compileFilesStreamingWithHost :: MuHost -> CompileOptions -> Array String -> (Array CompiledModuleMem -> Effect Unit) -> Effect (Either (Array Diagnostic) CompileResult)`
  - `Mu.Api.openCacheSessionWithHost` / `materializeFromSessionWithHost` / `compileModulesFromCacheWithHost` / `compileSourceFromCacheWithHost`

### Implementing a Custom `MuHost` Adapter

Start with `Mu.Api.mkMuHost :: MuMinimalHost -> MuHost`, which only requires **9 OS primitives** (`expandGlobs`, `readTextFile`, `writeTextFile`, `statFile`, `mkdirAll`, `fileExists`, `sha256Hex`, `printLine`, `printErrLine`) and automatically provides pure PureScript defaults for batch I/O, directory-backed externs caching, sequential `parMap`/`runDag`, JSON serialization (`Mu.CoreFn.ToJson.moduleToJson`), and all algorithmic helpers (`purePerfOps`):

```purescript
import Mu.Api (MuHost, compileFilesWithHost, defaultCompileOptions, mkMuHost)

myBackendHost :: MuHost
myBackendHost =
  (mkMuHost
    { expandGlobs: myExpandGlobs
    , readTextFile: myReadTextFile
    , writeTextFile: myWriteTextFile
    , statFile: myStatFile
    , mkdirAll: myMkdirAll
    , fileExists: myFileExists
    , sha256Hex: mySha256Hex
    , printLine: myPrintLine
    , printErrLine: myPrintErrLine
    })
    -- Optional performance overrides (parallelism, packfiles, pointer memoization):
    { parMap = myParMap
    , runDag = myRunDag
    , perf = myFastPerfOps
    }
```

### Overriding Performance-Critical Primitives (`MuPerfOps`)

All algorithmic helpers (`parseNumber`, `parseHexInt`, `charFromCode`, `joinStrings`, `joinInts`, `escapeJsonString`, `escapeLine`, `unescapeLine`, `splitLines`, `mkCodePointSource`, `codePointsToString`, `isUnicodeLower`/`Upper`/`Op`, `buildDagPlan`, `computeAncestors`, `newPtrMemo`) have pure PureScript implementations in `Mu.Pure` (`purePerfOps`).

For large codebases (thousands of modules), a backend adapter can selectively override fields of `host.perf` (in particular `newPtrMemo` for O(1) pointer-identity DAG memoization, plus `parMap`, `runDag`, parallel file I/O, and indexed packfiles) directly in its own repo, via a dedicated `mu-host-<backend>` package, or via backend `--ffi` overrides — without touching `mu`.

### Standalone `mu` CLI (`tcorefn` JSON)

When `mu` is built as a standalone CLI binary (`make build` -> `bin/mu`), `Mu.Cli` binds `Mu.Host.Default.defaultHost` (which confines `Mu.FFI.Host.{purs,go,js}` and `Mu.Host.Default.ToJson` strictly to standalone CLI usage) to emit full TAST `corefn.json` files for backends that consume serialized JSON (e.g. `purerl`, `phpurs`, `javapurs`, `purust`, `sharpurs`).

---

## Building, Testing & Self-Hosting Bootstrap

```bash
make build      # Build standalone bin/mu (Release)
make test       # Run end-to-end, oracle, exhaustivity, diagnostics & MuHost isolation tests
make bootstrap  # Fixed-point self-compilation check: mu(mu) == mu (0 bytes diff)
```
