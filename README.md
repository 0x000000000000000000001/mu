# μ (`mu`) — Experimental Self-Hosted PureScript Frontend Emitting `tcorefn`

**`mu`** (fixed point $\mu$) is an experimental PureScript frontend written in pure PureScript, compiled to a native Go executable via [`gopurs`](https://github.com/0x000000000000000000001/gopurs), and designed from day one around the **TAST / `tcorefn`** typed intermediate representation (`typeTable`, `dataDecls`, `classDecls`, `foreignAnnotations`, and call-site `TypeApp`).

> **Status: Early experiment (Milestone 1).** This repository explores whether a self-hosted PureScript frontend written in PureScript can approach native DX/performance while taking on the bootstrapping fixed-point challenge.

## Architecture

- **Pure PureScript core** ([`src/Mu/Syntax/`](src/Mu/Syntax), [`src/Mu/Type/`](src/Mu/Type), [`src/Mu/Check/`](src/Mu/Check), [`src/Mu/CoreFn/`](src/Mu/CoreFn)) — no heavy runtime/FFI dependencies (`node-fs`, `node-process`, `argonaut`, `aff`, etc.) so the bootstrapping closure stays minimal.
- **Minimal host FFI shell** ([`Host.purs`](src/Mu/FFI/Host.purs), [`Host.go`](src/Mu/FFI/Host.go), [`Host.js`](src/Mu/FFI/Host.js)) — only `argv`, `readTextFile`, `writeTextFile`, `mkdirAll`, `printLine`, `printErrLine`, and `exitCode`.
- **Typed `tcorefn` output** — directly consumable by `purescript-backend-optimizer` and native AOT backends such as [`gopurs`](https://github.com/0x000000000000000000001/gopurs).

## Current Scope (Milestone 1)

- **Hand-written lexer, layout, and parser** ([`Lexer.purs`](src/Mu/Syntax/Lexer.purs), [`Parser.purs`](src/Mu/Syntax/Parser.purs)):
  `module`, `import`, `foreign import`, `data`, `type`, `forall`, `case ... of` (multi-scrutinee and nested patterns `_`, `x`, `x@p`, literals, constructors), `let ... in`, `where`, `if ... then ... else`, array literals `[...]`, records `{ a: e }` / `{ a :: T | r }`, field access `r.a`, and `--` / `{- -}` comments.
- **Hindley-Milner type inference & row polymorphism** ([`Types.purs`](src/Mu/Type/Types.purs), [`Unify.purs`](src/Mu/Type/Unify.purs), [`SCC.purs`](src/Mu/Check/SCC.purs), [`Check.purs`](src/Mu/Check.purs)):
  - Unification with occurs check, open/closed record row polymorphism, rigid `forall` checking (skolems), and local let-polymorphism.
  - Topological binding groups via Tarjan SCC (`Rec` / `NonRec`, mutual recursion, forward references).
  - Full `tcorefn` emission (`dataDecls`, `IsConstructor ProductType/SumType`, interned `typeTable`, and TAST v3 `TypeApp`).

## Build & Test

Requires the [typed PureScript compiler fork](https://github.com/0x000000000000000000001/purescript), Spago, Go, and a local checkout of [`gopurs`](https://github.com/0x000000000000000000001/gopurs) next to this repository.

```bash
make build   # Compile mu into the native Go binary ./bin/mu via typed purs + gopurs
make test    # Run end-to-end suite (mu -> tcorefn -> gopurs -> Go), purs oracle parity, and negative type tests
```
