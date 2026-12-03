<p align="center">
  <img src="assets/mu-logo-badge.png" alt="mu logo" width="160" />
</p>

<h1 align="center">μ (mu)</h1>

<p align="center">
  <strong>An experimental self-hosted PureScript frontend written in PureScript, compiled to native Go via <a href="https://github.com/0x000000000000000000001/gopurs">gopurs</a>.</strong>
</p>

---

> [!NOTE]
> **Early experiment (Milestone 1).** `mu` is a small, growing PureScript compiler frontend exploring whether a pure mathematical codebase — written in PureScript itself and compiled to Go via `gopurs` — can deliver fast native compilation and eventually compile itself (the bootstrapping fixed point, $C(S) = S$).

## Why `mu`?

In type theory and functional programming, **$\mu$** denotes a **fixed point**. A self-hosted compiler is literally one: compile the compiler with itself, and the output reproduces the same compiler.

`mu` is built around three simple ideas:

- **Pure PureScript core.** Lexing, parsing, type inference, dependency sorting, and serialization are pure functions — no `node-fs`, `node-process`, `argonaut`, or `aff` in the compiler core, keeping the self-hosting closure small.
- **Native Go binary, zero Node/GHC runtime.** Compiled ahead of time with [`gopurs`](https://github.com/0x000000000000000000001/gopurs), leaving only a tiny host shell (`readTextFile`, `writeTextFile`, `mkdirAll`, `argv`, `printLine`, `exitCode`).
- **Typed IR from day one (`tcorefn`).** Instead of erasing types like standard CoreFn, `mu` emits the enriched **`tcorefn`** format (`typeTable`, `dataDecls`, `classDecls`, `foreignAnnotations`, and call-site `TypeApp`) so native AOT backends like `gopurs` generate unboxed Go code directly.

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

The long-term bootstrapping target:

```text
  Stage 1:  purs   ──►  mu sources  ──►  gopurs  ──►  mu-v1
  Stage 2:  mu-v1  ──►  mu sources  ──►  gopurs  ──►  mu-v2   (fixed point when mu-v1 ≡ mu-v2)
```

## What works today

`mu` already compiles single-module PureScript programs with algebraic data types, pattern matching, polymorphism, records, and recursion all the way to unboxed Go binaries:

| Area | Supported in Milestone 1 |
| --- | --- |
| **Syntax & layout** | `module`, `import`, `foreign import`, `data`, `type`, `forall`, `case ... of`, `let ... in`, `where`, `if ... then ... else`, `--` and nested `{- -}` comments |
| **Data & patterns** | Sum & product ADTs, nested constructor patterns, multi-scrutinee `case`, `_`, `x@pat`, `Int`/`String`/`Char`/`Boolean` literals, arrays `[...]`, records `{ a: 1 }` and `r.a` |
| **Type system** | Hindley-Milner inference with occurs check, rigid `forall` checking (skolems), open/closed record row polymorphism, type synonyms, local let-polymorphism |
| **Codegen & IR** | Tarjan SCC binding groups (`Rec` / `NonRec`, mutual recursion, forward references), `dataDecls`, interned `typeTable`, call-site `TypeApp` (`0` boxing/reboxing regressions on [`examples/adt`](examples/adt/src/Main.purs)) |

### Roadmap toward self-hosting

- [x] **Milestone 0** — End-to-end vertical slice (`mu` native binary → `tcorefn` → `gopurs` → Go)
- [x] **Milestone 1** — ADTs, pattern matching, HM unification, row polymorphism, SCCs, `TypeApp`, oracle parity vs typed `purs`
- [ ] **Milestone 2** — Multi-module compilation (import/export resolution), infix operators, record updates (`ObjectUpdate`), type classes (`classDecls` + dictionary passing), `do`-notation
- [ ] **Milestone 3** — First self-hosting fixed point (`mu` compiling `mu`)

## Project layout

| Path | Role |
| --- | --- |
| [`src/Mu/Syntax/`](src/Mu/Syntax) | Hand-written lexer, column-layout parser, and surface AST |
| [`src/Mu/Type/`](src/Mu/Type) | Internal inference types and Hindley-Milner + row unifier |
| [`src/Mu/Check/`](src/Mu/Check) | Tarjan SCC binding-group sorting (`SCC.purs`) and typechecker ([`Check.purs`](src/Mu/Check.purs)) |
| [`src/Mu/CoreFn/`](src/Mu/CoreFn) | `tcorefn` AST and zero-FFI JSON serializer |
| [`src/Mu/FFI/`](src/Mu/FFI) | Minimal Go & JS host bindings ([`Host.purs`](src/Mu/FFI/Host.purs), [`Host.go`](src/Mu/FFI/Host.go), [`Host.js`](src/Mu/FFI/Host.js)) |
| [`examples/`](examples) | Working end-to-end programs ([`hello`](examples/hello/src/Main.purs), [`adt`](examples/adt/src/Main.purs)) |

## Quickstart

### Prerequisites

- The [typed PureScript compiler fork](https://github.com/0x000000000000000000001/purescript) (`~/.local/bin/purs`)
- Spago, Go, and a local checkout of [`gopurs`](https://github.com/0x000000000000000000001/gopurs) next to this repository

### Build & test

```bash
# Build the native Go binary ./bin/mu
make build

# Run end-to-end tests (mu -> tcorefn -> gopurs -> Go),
# oracle parity against typed purs, and negative typechecker tests
make test
```

### Try compiling an example

```bash
cd examples/adt
../../bin/mu src/Main.purs output
../../../gopurs/gopurs/bin/gopurs --main Main
(cd output && go build -o ../adt ./main)
./adt
# ok=42 | row=17 | dsum=12 | zsum=12 | eval=42 | nested=99 | even10=true | odd7=true
```
