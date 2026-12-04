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

| Scénario | `purs` 0.15.15 | `purs` 0.15.16 TAST | `iris` (Rust) | `mu` (mesuré) |
| --- | ---: | ---: | ---: | ---: |
| `altbak.pub` `App` (300 modules) — Cold | 2.52 s | 1.85 s | 0.16 s | **0.61 s** |
| `altbak.pub` `AppAll` (414 modules) — Cold | 2.68 s | 2.00 s | 0.18 s | **0.70 s** |
| `b8x` (2 711 modules) — Cold | 36.26 s | 29.20 s | 4.64 s | **16.90 s** |
| `b8x` — Inc 1-file (`Test.Main`) | 1.66 s | 1.28 s | 1.25 s | **0.70 s** |
| `b8x` — Inc shared (`Util.Json.String`) | 28.82 s | 23.38 s | 4.51 s | **0.52 s** |
| **Total** | **71.94 s** | **57.72 s** | **10.74 s** | **19.44 s** |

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

- [x] Compiler les 2 711 modules de `b8x` (`Test.Main`) via `mu` → `gopurs` → `go build` (Cold, Inc 1-file literal, Inc 1-file structural export, Inc shared `Util.Json.String`).
- [x] Vérifier l'exécution de `b8x` compilé par `mu + gopurs` (`287/287` tests PASS en `--dev`, parité 100 % avec `iris + gopurs` en Release, propagation binaire `Inc shared` vérifiée).
- [x] Mesurer selon le protocole officiel `altbak.pub` (1 warmup + 5 runs, médianes) et ajouter la colonne `mu` dans :
  - `altbak.pub/README.md` — tableau **Frontend (`purs` vs `iris` vs `mu`)** (`19.44 s`, `0.27x` vs `purs` 0.15, `0.34x` vs `purs` 0.16)
  - `altbak.pub/README.md` — tableau **Focus on `b8x`** (`mu + gopurs` Release `56.93 s` / `1.18x`, `--dev` `35.75 s` / `0.74x` vs `purs → JS`)
  - `altbak.pub/README.md` — tableau **Focus on `gopurs` & `googoo`** (`mu + gopurs` Release `7.98 s` / `--dev` `7.09 s`)
  - `altbak.pub/bin/gen-readme-charts.mjs` — graphiques SVG light & dark régénérés (`110` SVGs).

---

## Vision « post-fork `purs` » (Milestones 7 – 10)

> **Objectif stratégique** : abandonner totalement le fork Haskell `purs` TAST en faisant de **`gopurs = mu + pbo + gopurs`** une chaîne 100 % PureScript compilée en un unique binaire Go statique self-hosted, tout en conservant `mu` autonome et son export `tcorefn` JSON de première classe pour les autres backends.
>
> **Objectif performance explicite (mode CLI one-shot, `GOPURS_DAEMON=0`, zéro daemon caché)** : égaler `iris` et la chaîne `iris + gopurs` en **Cold** et en **Incrémental** sur les baselines officielles de `altbak.pub/README.md` (`App`, `AppAll`, et `b8x` 2 711 modules).

### Cibles chiffrées (`altbak.pub/README.md`, 1 warmup + 5 runs, médianes)

| Suite / Scénario | `mu` actuel (M6) | Référence `iris` (`altbak.pub`) | Cible post-M10 (`mu` / `gopurs` unifié) |
| --- | ---: | ---: | ---: |
| **Frontend** `App` (300 mod) — Cold | 0.61 s | 0.16 s | **≤ 0.16 s** |
| **Frontend** `AppAll` (414 mod) — Cold | 0.70 s | 0.18 s | **≤ 0.18 s** |
| **Frontend** `b8x` (2 711 mod) — Cold | 16.90 s | 4.64 s | **≤ 4.64 s** |
| **Frontend** `b8x` — Inc 1-file (`Test.Main`) | 0.70 s | 1.25 s | **≤ 0.50 s** *(déjà devant `iris`)* |
| **Frontend** `b8x` — Inc shared (`Util.Json.String`) | 0.52 s | 4.51 s | **≤ 0.50 s** *(déjà 8.6× devant `iris`)* |
| **Frontend Total** | **19.44 s** | **10.74 s** | **≤ 6.00 s** |
| **`b8x` E2E Release** (Cold / Inc lit / Inc str / Inc sh) | 42.86 / 2.76 / 1.36 / 9.95 (**56.93 s**) | 26.07 / 2.49 / 1.95 / 8.77 (**39.28 s**) | **≤ 39.28 s** (`≤ 0.81x` / JS) |
| **`b8x` E2E `--dev`** (Cold / Inc lit / Inc str / Inc sh) | 28.19 / 2.43 / 1.34 / 3.80 (**35.75 s**) | 14.07 / 2.32 / 1.84 / 6.29 (**24.53 s**) | **≤ 24.53 s** (`≤ 0.51x` / JS) |
| **`App` + `AppAll` E2E Release** (6 scénarios) | **7.98 s** | **6.25 s** | **≤ 6.25 s** |
| **`App` + `AppAll` E2E `--dev`** (6 scénarios) | **7.09 s** | **4.80 s** | **≤ 4.80 s** |

> **Levier d'optimisation ciblée** : des micro-benchmarks individuels pourront être ajoutés dans la section **WIP** de la 1re table `#### Go` de `altbak.pub/README.md` afin d'isoler et optimiser empiriquement les motifs critiques de `gopurs` (après intégration `mu` + `pbo`) face à `iris`.

---

## Milestone 7 — `mu` autonome (`tcorefn` JSON de première classe) + Librairie PureScript en mémoire

### M7.1 — Pérenniser la CLI autonome & l'export `tcorefn` JSON
- [x] Figer et documenter le contrat stable de `bin/mu`, `tools/mu-purs-shim` et de l'export `output/<Module>/corefn.json` (TAST complet v1/v2/v3 : `typeTable`, `dataDecls`, `classDecls`, `TypeApp`, `ConstrainedType`, `foreignAnnotations`, ordre des labels `Row`) pour tous les backends externes consommateurs de JSON (`purerl` / id3as Erlang, `phpurs`, `javapurs`, `purust`, `sharpurs`, etc.).
- [x] Ajouter une suite de tests de non-régression du format `tcorefn` JSON (couvrant ADT, type classes, `TypeApp`, records polymorphes, FFI, early-cutoff) pour garantir qu'aucune optimisation interne ne casse les backends JSON.

### M7.2 — Exposer `mu` comme librairie PureScript réutilisable (API en mémoire)
- [x] Séparer proprement l'entrypoint CLI (`src/Mu/Cli.purs` : parsing CLI, affichage terminal, code retour ; suppression de `src/Main.purs` pour éviter toute collision `Main`) du cœur librairie sous `src/Mu/Api.purs` :
  - [x] Type `CompileOptions` (sources/globs, répertoire cache/sortie, flag `emitCoreFnJson :: Boolean`, `quiet :: Boolean`, `expandGlobs :: Boolean`).
  - [x] API en mémoire `compileFiles` / `compileSourcesInMemory` retournant directement les `CFModule` (TAST complet), les `ModuleInterface`, les warnings et le jeu exact de modules recompilés vs réutilisés (early-cutoff), sans I/O `corefn.json` obligatoire.
  - [x] API streaming / par niveaux (`compileFilesStreaming`) permettant au consommateur (`pbo` / `gopurs`) de recevoir chaque module dès qu'il est typechecké.
- [x] Rendre le package `mu` importable directement via Spago (isolation propre des noms de packages FFI Go sous `package muhost` sans collision avec `gopurs` et `pbo`).
- [x] Vérifier l'invariant `make build && bash scripts/test.sh && bash scripts/bootstrap.sh` 100 % vert (22/22 tests, 47/47 bit-à-bit).

---

## Milestone 8 — Parité DX PureScript 0.15 (abandon du fork Haskell `purs` TAST)

### M8.1 — Parité complète des passes CoreFn & exécution `b8x` 287/287
- [x] Auditer et compléter `Mu.CoreFn.Optimize` par rapport à `Language.PureScript.CoreFn.Optimizer` : `optimizeDataFunctionApply`, `optimizeCommonSubexpressions` (CSE complet), `Mu.CoreFn.Usage` (`bindingUsage` / `variableUse` / `lastLocalUse`), normalisation des `newtype` et binders.
- [x] Aligner la parité d'exécution `b8x` à **287/287 tests PASS en `--dev` ET en Release** (résolu les 29 tests `Util.Debug.Stash.Stash.Test.Unsafe*` en mode Release via `hasEagerUnsafeEffect` dans `PureScript.Backend.Optimizer.Semantics.shouldInlineLet`, vérifié 287/287 PASS en 10.98 s sur la chaîne `mu + pbo + gopurs` Release).

### M8.2 — Vérification d'exhaustivité & redondance de pattern matching
- [x] Implémenter `Mu.Check.Exhaustivity` :
  - [x] Couverture exhaustive des `case` et clauses de fonctions multi-équations (constructeurs ADT, `Boolean`, `Int`, `Char`, `String`, `Array`, records, binders imbriqués, gardes + lowering multi-clauses avec pattern guards et `otherwise` dans `Mu.Syntax.Parser`).
  - [x] Détection des branches redondantes / inaccessibles (warning `RedundantPattern`).
  - [x] Intégration avec la contrainte `Partial` (`Partial =>` / `unsafePartial` / `unsafePartialBecause`). Validé sur `AppAll` (414/414) et `b8x` (2 710/2 710, 0 erreur).

### M8.3 — Diagnostics de qualité, warnings essentiels & `--json-errors` pour `spago`
- [x] Propager des spans source précis (`file`, `startLine`, `startCol`, `endLine`, `endCol`) et `Array Diagnostic` structurés dans `Diagnostic`, `Check`, `Unify`, `Entailment`, `Exhaustivity`, `Driver`, `Api` et `Cli`.
- [x] Pretty-printer de types dédié aux diagnostics (`Mu.Type.Types.showTy` / `showConstraint` : sucre `->`, `{ ... }`, `forall`, `Prim.Symbol`, parenthésage propre des arguments de contraintes et tableaux).
- [x] Implémenter les warnings essentiels alignés sur les codes `purs` (`Mu.Check.Warnings`) : `UnusedImport`, `UnusedExplicitImport`, `UnusedDctorExplicitImport`, `DuplicateImport`, `DuplicateSelectiveImport`, `ShadowedName`, `UnusedName`, `RedundantPattern`, `WildcardInferredType`, plus filtrage `--censor-codes` / `--strict`. Validé 0 warning sur `mu` et `AppAll` (414/414).
- [x] Émettre `--json-errors` strictement conforme au schéma JSON de `purs` (JSON pur sur stdout, progression sur stderr ; testé en intégration directe avec `spago build` via `tools/mu-purs-shim`).

### M8.4 — Stratégie IDE / LSP (zéro fork Haskell)
- [x] Valider le workflow éditeur sans fork : `purs` **upstream officiel** (`0.15.15`, `/opt/homebrew/bin/purs ide server`) pour `purs ide` / `purescript-language-server` dans l'IDE, et `mu` / `gopurs` pour toute la compilation AOT.
- [ ] *(Optionnel / phase ultérieure)* : concevoir un mode IDE/LSP léger directement dans `mu` réutilisant ses interfaces et types en mémoire.

---

## Milestone 9 — Binaire Go unique self-hosted : `gopurs` = `mu` + fork AOT `pbo` + `gopurs`

### M9.1 — Intégration PureScript unifiée dans `gopurs`
- [ ] Importer `mu` (librairie M7) et le fork AOT `purescript-backend-optimizer` (`backend-optimizer`) directement dans `gopurs/gopurs/spago.yaml`.
- [ ] Unifier les briques FFI Go partagées (worker pools, I/O parallèle, hashing, stat cache) entre `mu` et `gopurs`.

### M9.2 — Pont TAST direct en mémoire `mu → pbo → gopurs`
- [ ] Écrire le pont direct en mémoire `Mu.CoreFn.Types.CFModule` → AST TAST consommé par `pbo` et `gopurs` (zéro sérialisation `ToJson` et zéro parsing `corefn.json` sur le chemin chaud).
- [ ] Activer le pipelining DAG : alimenter `pbo` / préparation au fil de l'eau dès que chaque module et ses dépendances sont validés par `mu`.
- [ ] Conserver un flag explicite (`--emit-tcorefn` / `--codegen tcorefn`) pour continuer à écrire `output/<Module>/corefn.json` à la demande (interopérabilité et débogage).

### M9.3 — Bootstrap intégral self-hosted en Go (`gopurs` compile `gopurs`)
- [ ] Mettre en place le bootstrap complet : `gopurs` (`mu + pbo + gopurs`) compile son propre code source PureScript (plus `mu`, `pbo` et les librairies `gopurs-*`) en un binaire `gopurs-stage2`, puis vérifie le point fixe (`stage1 == stage2`), **avec zéro GHC/Haskell et zéro Node.js**.
- [ ] Valider l'absence de régression sur la suite complète de tests `gopurs` + les 50 librairies `gopurs-*` + `altbak.pub` + `b8x`.

### M9.4 — Distribution & DX simplifiées
- [ ] Livrer un **unique binaire Go statique** `gopurs` (quasi plus besoin de Nix ; seule la toolchain `go` reste requise côté utilisateur final).
- [ ] Étudier et implémenter la lecture directe de `spago.yaml` / `spago.lock` (découverte automatique des sources du workspace et des dépendances `.spago/p/*`) pour permettre un usage clé en main sans wrapper externe.

---

## Milestone 10 — Perf Cold & Incrémentale en CLI one-shot : objectif parité `iris` (zéro daemon caché)

### M10.1 — Profilage empirique & micro-benchmarks WIP (`altbak.pub`)
- [ ] Profiler `gopurs` unifié (`pprof` CPU + heap/allocs) sur `App`, `AppAll` et `b8x` (2 711 modules) pour quantifier chaque tranche (lex/parse, typecheck/unify, entailment, optimize, pont mémoire `mu → pbo`, PBO, emit Go, `go build`).
- [ ] Ajouter des tests individuels ciblés dans la section **WIP** de la 1re table `#### Go` de `altbak.pub/README.md` reproduisant les goulets localisés du compilateur `mu + pbo + gopurs` afin de mesurer et verrouiller chaque gain de codegen `gopurs` face à `iris`.

### M10.2 — Accélération Cold du cœur `mu` (`16.90 s` → `≤ 4.64 s` sur `b8x`)
- [ ] **Allocations & GC** : lexer/parser zéro-copie sur buffer brut, internement des identifiants/symboles en entiers (`Int`), tables d'unification et d'environnements locaux mutables (`ST` / slices / arènes par module plutôt que reconstructions de `Map` persistants).
- [ ] **Entailment & résolution de contraintes** : indexation des instances par `(className, headCtor)` + cache de résolutions par module, spécialisation des contraintes compilateur chaudes (`Row.Cons`, `Row.Union`, `RowToList`, `Symbol`).
- [ ] **Ordonnancement DAG dynamique** : remplacer la barrière rigide par niveaux (`groupIntoLevels`) par un scheduler *work-stealing* à compteurs atomiques d'indegree (élimine l'attente sur les gros modules traînards de `b8x`).
- [ ] **Optimisations codegen `gopurs` auto-appliquées** : tirer parti des améliorations `gopurs` validées sur les nouveaux micro-benchmarks WIP d'`altbak.pub` (unboxing, spécialisation, réduction des allocations) pour accélérer directement le binaire `gopurs`/`mu` self-hosted.

### M10.3 — Cache disque unifié & chargement strictement paresseux en one-shot (`GOPURS_DAEMON=0`)
- [ ] Fusionner `.mu-cache` et `.gopurs-cache` en un cache disque binaire indexé unique (`table d'offsets` / lectures ciblées sans re-parser les 2 711 entrées) : en mode one-shot pur (le process démarre, compile, quitte), ne charger que les modules modifiés et leurs dépendances directes.
- [ ] Réduire `Inc 1-file` (`Test.Main`) en bout-en-bout (`be` de `1.34 s` → `≤ 0.50 s`, `fe` de `0.68 s` → `≤ 0.35 s`) et `Inc shared` (`Util.Json.String`) côté backend/Go Release (`go` de `6.30 s` → `≤ 2.40 s`), tout en préservant l'early-cutoff `mu` (`fe ≤ 0.50 s`).

### M10.4 — Mode `--watch` explicite au premier plan (zéro daemon résident)
- [ ] Implémenter un mode `--watch` explicite tournant au premier plan (conserve les caches d'AST, interfaces, PBO et plans de packages en RAM tant que la commande est active, recompile sur modification de fichiers, et quitte proprement sur `Ctrl+C` — aucun daemon caché en arrière-plan).

### M10.5 — Validation finale & publication `altbak.pub`
- [ ] Exécuter la campagne complète selon le protocole officiel `altbak.pub` (`GOPURS_DAEMON=0`, 1 warmup + 5 runs, médianes) sur `App`, `AppAll` et `b8x` (2 711 modules, 287/287 tests Release + `--dev`) et confirmer la parité Cold + Incrémental avec `iris` / `iris + gopurs`.
- [ ] Mettre à jour `altbak.pub/README.md` (tableaux Frontend, `b8x`, `gopurs & googoo` + nouveaux benchmarks Go WIP si pertinents), régénérer les SVGs et archiver les JSON de preuve.
