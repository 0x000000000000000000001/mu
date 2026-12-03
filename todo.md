# `mu` — Roadmap & Todo

Objectif : faire de `mu` (frontend PureScript self-hosted en PureScript émettant `tcorefn`) un frontend capable de compiler l'écosystème PureScript réel (`altbak.pub`, puis `b8x`), de s'intégrer comme remplaçant drop-in de `purs` / `iris` via `spago` + `gopurs`, et d'être benchmarké honnêtement dans `altbak.pub` face à `purs` et `iris`.

> **Invariant permanent** : à chaque jalon, `make dev && bash scripts/test.sh && bash scripts/bootstrap.sh` doit rester 100 % vert (0 warning, 19/19 tests, point fixe $\mu(\mu) = \mu$ bit-à-bit).

---

## Acquis (Milestones 0 – 3)

- [x] **M0** : Scaffold `mu`, host shell minimal (`Mu.FFI.Host`), émission `tcorefn` v1/v2/v3 (`typeTable`, `dataDecls`, `classDecls`, `TypeApp`, `ConstrainedType`), E2E `mu → tcorefn → gopurs → Go`.
- [x] **M1** : Inférence Hindley-Milner complète, occurs check, row polymorphism, `forall` rigides, let-polymorphism, ADTs unboxés (`0 Rebox`), synonymes de types, `case` multi-scrutinées, SCC Tarjan.
- [x] **M2** : Compilation multi-modules + tri topologique d'imports, opérateurs & fixités (shunting-yard), `do`-notation, `ObjectUpdate`, `newtype`, gardes, classes de types + superclasses transitives + instances récursives/polymorphes, parité oracle vs `purs` typé.
- [x] **M3 — Point fixe self-hosted $\mu(\mu) = \mu$** :
  - Stdlib bootstrap minimale (`bootstrap/lib/`, 27 modules PureScript + 14 petits FFI Go stdlib).
  - Stage 1 (`bin/mu`) → `gopurs` → `bin/mu-stage2` (zéro `purs` Haskell) → Stage 2 (`bin/mu-stage2`).
  - **43/43 `corefn.json` identiques bit-à-bit** (`0` octet de diff), 19/19 tests PASS avec `bin/mu-stage2`.

---

## Baselines cibles (`altbak.pub/README.md`)

| Scénario | `purs` 0.15.15 | `purs` 0.15.16 TAST | `iris` (Rust) | `mu` (cible) |
| --- | ---: | ---: | ---: | --- |
| `altbak.pub` `App` (300 modules) — Cold | 2.52 s | 1.85 s | 0.16 s | à mesurer en M4/M5 |
| `altbak.pub` `AppAll` (414 modules) — Cold | 2.68 s | 2.00 s | 0.18 s | à mesurer en M4/M5 |
| `b8x` (2 711 modules) — Cold | 36.26 s | 29.20 s | 4.64 s | à mesurer en M6 |
| `b8x` — Inc 1-file (`Test.Main`) | 1.66 s | 1.28 s | 1.25 s | à mesurer en M6 |
| `b8x` — Inc shared (`Util.Json.String`) | 28.82 s | 23.38 s | 4.51 s | à mesurer en M6 |

---

## Milestone 4 — Couverture PureScript 0.15 réelle (`gopurs-prelude` → `altbak.pub` `App` & `AppAll`)

### M4.1 — Compiler 100 % de `gopurs-prelude` (50 modules) via `mu` → `tcorefn` → `gopurs`
- [x] **Lexer & Parser PureScript 0.15** :
  - [x] Littéraux `Number` (flottants `1.0`, exposants `1e-5`, hex `0xff`), chaînes multi-lignes `"""..."""`, échappements `\x...` / `\n` / etc., littéraux négatifs `Number`.
  - [x] Type `(->)` en préfixe, opérateurs de types (`infixr 4 type ... as ~>`), applications d'opérateurs de types (`a ~> b`), types de chaînes symboliques (`"foo"`), annotations de kinds (`(a :: k)`, `:: Type -> Type`), déclarations de kinds standalone (`data Foo :: ...`, `class Bar :: ...`, `type Baz :: ...`, `newtype Qux :: ...`).
  - [x] `data Void` (0 constructeurs), `class` sans membres (`class Semiring a <= CommutativeRing a`), `foreign import data Foo :: Kind`, `infix` / `infixl` / `infixr` avec qualifieurs et `type`.
  - [x] Clauses multiples pour fonctions top-level, locales (`let`/`where`), et méthodes d'instances (`f 0 = ...` / `f n = ...`), fonctions infixes par backticks (``a `f` b``).
  - [x] Sections anonymes (`(_ + 1)`, `_.foo`, `{ x: _ }`, `[ _ ]` — complété au fil de M4.2), `ado ... in ...`, `else instance`, `derive newtype instance`, `derive instance Eq1/Ord1/Functor`.
  - [x] Exports/imports : `type (~>)`, `data Foo(..)`, `class Bar`, aliases `import M as X`, `hiding (...)` complet, re-exports de types/classes/opérateurs.
  - [x] `forall` avec parenthèses/kinds (`forall (a :: Type) b.`), `forall @a.`.
- [x] **Typechecker & Primitives compilateur** :
  - [x] Prélude compilateur `Prim`, `Prim.Row`, `Prim.RowList`, `Prim.Symbol`, `Prim.Boolean`, `Prim.Ordering`, `Prim.Int`, `Prim.TypeError`, `Prim.Coerce`.
  - [x] Résolution des contraintes compilateur : `RowToList`, `Row.Cons`, `Row.Lacks`, `Row.Union`, `Row.Nub`, `Symbol.Cons`/`Append`/`Compare`, `Reflectable` (Symbol), `Coercible`, `Warn`.
  - [x] **Functional dependencies** (`class C a b | a -> b`) avec amélioration de contraintes (fundep improvement) lors de l'unification et de l'entailment (`solveRec`).
  - [x] **Instance chains** (`else instance`) et `derive newtype instance` + `derive instance Eq1/Ord1/Functor`.
  - [x] **Higher-rank types** (Rank-N) de base (`TForall` / `TConstrained` + `flattenTopScheme`).
- [x] **Validation M4.1** : 50/50 modules de `../gopurs/gopurs-prelude/src` compilés via `mu` → `tcorefn` → `gopurs` → `go build ./...` (0 erreur) + exécution E2E vérifiée + invariant `test.sh` & `bootstrap.sh` 100 % vert.

### M4.2 — Compiler `altbak.pub` `App` (300 modules, 14 benchmarks core) + `mu-purs-shim`
- [x] **CLI compatible `purs` (`mu-purs-shim`)** :
  - [x] Supporter `purs --version` (`0.15.16`), `purs compile <globs/files> -o <dir> [--codegen ...] [--json-errors]` (expansion globs `**/*.purs` via `Host.expandGlobs`).
  - [x] Créer `tools/mu-purs-shim` (même contrat que `iris-purs-shim` dans `altbak.pub/bin/native/driver.py`).
- [x] **Compiler les packages de `altbak.pub` `App` (301 modules)** :
  - [x] 301/301 modules compilés (`gopurs-*` + registry packages transitifs + `App` / `AppFFI` / `AppFFICheatcode` + 14 benchmarks core).
  - [x] Support `Partial` / `unsafePartial`, `ST` (`forall r. ST r a` — Rank-2), `checkExpr`/`checkLam` bidirectionnel, `RowToList` + `Eq1`/`Ord1` lifting, `derive instance Generic` / `Newtype` / `Eq1` / `Ord1` / `Functor`, sections anonymes (`_`), opérateurs de patterns (`/\`, `:`, `:|`), unicode (`∀`, `→`, `⇒`, `∷`, `≅`).
- [x] **Validation M4.2** : 301/301 modules compilés avec `mu` → `gopurs` → `go build`, binaire exécuté avec 14/14 résultats identiques (55.24 ms total exec) + invariant `test.sh` & `bootstrap.sh` 100 % vert.

### M4.3 — Compiler `altbak.pub` `AppAll` (414 modules, 106 tests)
- [x] Compiler les packages supplémentaires d'`AppAll` (`transformers`, `lists`, `argonaut-*`, `parsing`, etc.) : 415/415 modules compilés en 2.73 s single-threaded.
- [x] Vérifier `mu` → `gopurs` → `go build` et l'exactitude des résultats sur `AppAll` : **103/103 tests** identiques bit-à-bit au résultat de référence `altbak.pub` + invariant `test.sh` & `bootstrap.sh` 100 % vert.

---

## Milestone 5 — Performance, Parallélisme & Cache Incrémental

- [x] **Parallélisme par niveaux du DAG de modules** :
  - [x] Regrouper le graphe topologique de modules par niveaux indépendants (`groupIntoLevels` dans `Mu.Driver`).
  - [x] Exécuter lexing + parsing en parallèle sur tous les fichiers, puis typechecking + émission `corefn.json` + sérialisation externs en parallèle niveau par niveau (worker pool Go `parMap` + `readTextFilesPar` + `writeOutputsPar` dans `Mu.FFI.Host`).
- [x] **Cache incrémental sur disque (`output/.mu-cache/manifest.txt` + `externs.pack`)** :
  - [x] Codec compact O(N) dans `Mu.Module.Externs` (`*LineBuf` zero-copy) avec pack binaire append-only `externs.pack`, `stat` parallèle, chargement paresseux `.iface`/`.insts`, et **early cutoff** par empreinte `(ifaceHash, transInstHash)`.
  - [x] Validé sur `AppAll` (415 modules) : Cold **1.24 s** (vs `purs` 2.68 s / `purs` TAST 2.00 s), No-op Inc **0.08 s**, Inc 1-file **0.13 s**, Inc shared literal early-cutoff **0.12 s** (`[1 of 1]`), Inc shared signature cascade **0.14 s** (`[1 of 13]`), sortie Inc == Cold bit-à-bit.
- [x] **Optimisation du cœur `mu` (profilage empirique `pprof`)** :
  - [x] Élimination de `collectEnvMetas` O(globals) → `localEnv` + fast-path, O(N) `ToJson` via `strings.Join` + `EscapeJsonString` zero-alloc (3.56 GB → négligeable), `Lexer` sur codepoints UTF-8 unboxés, `GOGC=400` par défaut.
  - [x] Invariant `test.sh` (19/19) & `bootstrap.sh` (44/44 bit-à-bit $\mu(\mu) = \mu$) 100 % vert.

---

## Milestone 6 — Passage à l'échelle `b8x` (2 711 modules) & Colonne `mu` dans `altbak.pub`

- [ ] Compiler les 2 711 modules de `b8x` (`Test.Main`) via `mu` → `gopurs` → `go build` (Cold, Inc 1-file literal, Inc 1-file structural export, Inc shared `Util.Json.String`).
- [ ] Vérifier l'exécution de `b8x` compilé par `mu + gopurs`.
- [ ] Mesurer selon le protocole officiel `altbak.pub` (warmup + 5 runs, médianes) et proposer la colonne `mu` dans :
  - `altbak.pub/README.md` — tableau **Frontend (`purs` vs `iris` vs `mu`)**
  - `altbak.pub/README.md` — tableau **Focus on `b8x`** (`mu + gopurs` Release & `--dev`)
  - `altbak.pub/README.md` — tableau **Focus on `gopurs` & `googoo`** (`mu + gopurs` Release & `--dev`)
  - `altbak.pub/bin/gen-readme-charts.mjs` — mise à jour des graphiques SVG.
