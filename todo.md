# Plan Performance `gopurs --dev` & `mu` — Objectif zone `PS → JS, iris` (~9–12 s sur `b8x`)

## Baselines officielles de référence (`altbak.pub`, 2026-12-04, `1 warmup + 5 mesures`, `GOPURS_DAEMON=0`)

- **`b8x` (2 710 modules, `Test.Main`, 287/287 tests PASS)** :
  - `PS → IR, mu` : **7.04 s** (`5.75 + 0.47 + 0.46 + 0.36`)
  - `PS → JS, iris` : **9.80 s** (`2.72 + 2.39 + 2.33 + 2.35`)
  - **`PS → Go, gopurs --dev` (baseline actuelle)** : **21.78 s** (`15.35 + 2.05 + 0.81 + 3.57`)
    - Budget `fe` (`mu`) : **3.90 s** (`3.21 + 0.26 + 0.26 + 0.17`)
    - Budget `be` (`pbo + codegen`) : **8.36 s** (`5.64 + 1.20 + 0.42 + 1.09`)
    - Budget `go` (`go build -N -l`) : **9.51 s** (`6.50 + 0.58 + 0.13 + 2.30`)
  - `PS → Go, gopurs` (Release) : **38.37 s** (`29.37 + 2.47 + 1.09 + 5.44`)
  - `PS → JS, purs` : **48.21 s** (`25.92 + 1.13 + 1.14 + 20.02`)
- **`App + AppAll` (`gopurs` vs `googoo`)** :
  - `googoo` (Rust) : **4.73 s**
  - `gopurs --dev` : **4.75 s** (`G = 0.90×`)
  - `gopurs` (Release) : **5.87 s** (`G = 1.01×`)
- **Frontend standalone (`mu` vs `iris TAST fork`)** :
  - `PS → IR, mu` : **7.22 s** vs `PS → IR, iris TAST fork` : **10.74 s**

## Objectifs & garde-fous
- **Cible `b8x --dev` (4 scénarios, `GOPURS_DAEMON=0`)** : descendre de **21.78 s** vers **~9–12 s** (se rapprocher de `PS → JS, iris` `9.80 s`, tout en compilant un vrai binaire natif arm64 via `go build`).
- **Cible `App + AppAll` (`--dev`)** : passer nettement sous `googoo` (`4.73 s`).
- **Zéro régression** :
  - `b8x` **287/287 PASS** en Release et `--dev` (y compris build complet sans `--main` via `b -c`).
  - `gopurs` Release : aucun recul perf runtime ni compilation.
  - Bootstrap self-hosted 2 étapes `gopurs-native` (Stage 1 == Stage 2 bit-à-bit).
  - Invariant permanent `mu` (`make build && scripts/test.sh && scripts/bootstrap.sh`).

---

## P0 — Profilage empirique complet (`b8x --dev`)
- [x] Capturer la sortie `--profile` complète de `gopurs --dev` sur les 4 scénarios `b8x` (`Cold`, `Inc literal`, `Inc structural`, `Inc shared`) en workspace `/tmp` isolé.
  - **Cold `--dev`** : `mu 3.27 s` + `prepare 2.36 s` (`tree-shake 0.23 s`, `sourceMetadataParallel` sur 22 037 décls AVANT tree-shake!) + `optimize+emit 2.44 s` (`PBO 2.05 s`, `8.09 s` CPU) + tail (`proof 0.42 s`, `manifest 0.28 s` en double, `Go packages 0.24 s`, `cache publish 0.23 s`) = `8.76 s` + `go build 6.58–7.17 s` (`runtime+std 1.08 s`, `3rd-party 1.47 s`, `purescript/* + link 4.35 s`).
  - **Inc literal `--dev`** : `Go overlay fallback: module contains a Go directive` (`overlay_sections.go:85` rejette `//go:noinline`!) → ~750 ms perdus.
  - **Inc shared `--dev` (`Util.Json.String`)** : 4 `optimizer-reads` + 4 matérialisations séquentielles (`PBO 505 ms`) + overlay qui crée `p_5ae57c` et réécrit les consommateurs → 51 packages Go recompilés (`2.30 s`) vs édition in-place 27 packages (`1.63 s`), alors que seuls **4 packages** appellent réellement `Util.Json.String` (coincé dans `p_83209f` avec 16 autres modules à 25 importeurs !).
- [x] Mesurer la décomposition exacte de `go build -N -l` (`compile` vs `link` vs DWARF `-ldflags=-w` / `-s -w`, nombre de LOC / packages / génériques `[T]` / `Rebox` générés en `--dev`).
  - `147` packages, `292` fichiers Go, **`210 399` LOC** dont `88 164` `var_decl` (bourrés de `GRec_*` + IIFE d'unboxing record inline), `35 790` `func_Get`, `28 143` `func_other`, `9 645` `func_Rebox` (`1 547` fonctions `Rebox_*`), `197` décls génériques `[T]`.
- [x] Mesurer la décomposition exacte de `mu` Cold (`3.27 s`) et Inc (`0.26 s`) : doublon `pruneReachableModules` + re-lecture synchrone de 1 292 `.purs` pour `prev-sources.pack` dans `Compile.purs:158` ; profil CPU `pprof` prévu en P3.
- [x] Prioriser les chantiers par ROI réel mesuré en secondes gagnées (P1.1 overlay/in-place → P1.2 Prepare/sharedRecords → P1.3 PBO Dev → P1.4 Cold tail → P2 Go codegen/packages → P3 mu).

## P1 — Backend `--dev` ultra-léger & cache incrémental paresseux (`be` : `8.36 s` → cible `~2.0–3.0 s`)
- [x] Éliminer les passes et écritures de preuves/caches superflues sur le chemin `--dev` Cold :
  - `Prepare.purs` : skip `collectSharedUsageChunk` en `--dev` (`source metadata` **`2 209 ms` → `51 ms`**, `prepare + monomorphize` **`2 550 ms` → `345–401 ms`**).
  - `Driver.purs` + `Persistent.purs` : partage de `sourceInterfaces` (`build manifest encode` **`274 ms` → `5 ms`**) et recouvrement de `coldMetaFiber` avec `optimize + emit` (`0 ms` au tail).
- [x] Mode `--dev` PBO plus direct (`Semantics.purs` + `Convert.purs`) : marquage `$gopurs$devOpaque` des fonctions ordinaires + skip `lookupExtern` cross-module en `Dev` (`attemptMillis` Cold `8 089 ms` → `5 846 ms` ; `inc_shared` `optimizer-reads` **`4` → `0`**, `optimized` **`5` → `1`**, `0` matérialisation `mu` à la demande).
- [x] Chemin incrémental 1-fichier strictement paresseux :
  - `overlay_sections.go` + `c1c/partition.go` : autoriser `//go:noinline` (`inc_literal` **`2.05 s` → `1.42–1.50 s`**, `be` `1.20 s` → `0.58–0.64 s`).
  - `overlay.go` : modèle de coût exact `preferInPlaceSectionUpdate` (`inPlaceRecompiles < overlayRecompiles`) évitant la cascade 51 packages sur `inc_shared`.
  - `Modules.purs` : `cleanWorkers` + skip décodage `1.json`/`3.json` en `lazyContributions` (`inc_shared` `worker contributions decoded` **`349` → `4`**, `generation + writes` **`1 011 ms` → `199 ms`**, `inc_shared be` `1.14 s` → `0.97 s`).

## P2 — Compacité du Go `--dev` & accélération de `go build` (`go` : `9.51 s` → cible `~5.0–6.0 s`)
- [x] Réduire massivement le coût de `go tool compile` sur le Go généré en `--dev` :
  - Sentinelle `sharedRecords = Set.singleton "*"` (`Prepare.purs` + `SharedRecordLayout.purs`) + effacement des arguments de types génériques ADT vers `r.Value` (`GoTypes.purs`, `ConstructorLayout.purs`, `ListOps.purs`, `TypedExprs.purs`) : LOC **`210 399` → `121 122` (`-42%`)**, `GRec_*` **`0`**, `Rebox_*` **`1 547` → `0` (`-100%`)**, `Cold go build` **`6.50–7.91 s` → `5.68–5.87 s`**, `Cold optimize+emit` **`2.44 s` → `1.79 s`**, runtime 287/287 inchangé (`10.54 s`).
- [x] Optimiser la découpe en packages Go pour `inc_shared` (`tools/ffi-gen/packages.go`) : isolation des utilitaires partagés mid-fanout (`4..12` appelants, budget `<= 14`) sans fragmenter les feuilles/stdlib (`315` packages, `Util.Json.String` = 6 importeurs directs) → `inc_shared go build` **`2.30 s` → `0.66 s` (`-1.64 s`, 3.5× plus rapide !)**, total 4 scénarios **`21.78 s` → `~16.9–17.1 s` (`-4.8 s`)**.
- [x] Évaluer `-ldflags="-w"` (ou `-s -w`) en mode `--dev` dans `gopurs --build --dev` : mesuré `-0.11 s` par link (gardant les stack traces Go ; `-s -w` n'apporte aucun gain supplémentaire), intégré et documenté de manière 100 % transparente.

## P3 — Accélération `mu` Cold & Inc inspirée d'`iris` + pipelining (`fe` : `3.90 s` → `~2.6 s` ; `be` : `8.36 s` → `~4.2 s`)
- [x] Attaquer les hotspots réels identifiés par `pprof` dans `mu` (`Check`, `Unify`, `Entailment`, `Lexer`, `CSE`, `Pure`) :
  - **P3.1** : `StrInterner` (`MuHost` / `Mu.FFI.Host`) + hash-consing `tyCseKey`/`exprCseKey` dans `Mu.CoreFn.Optimize` (**`-8.85 GB`** d'allocations, `HandleProjectionReadFind` **`1 254 ms` → `343 ms`** 3.7× plus rapide), `cfTypeSizeMemo` dans `Mu.Type.Types` & `Mu.Check` (`-0.29 s` CPU), `Entailment` `tyCacheKey` + skip `byHead1`/`wildcard1` 1-arg + `ChunkBuf` (`flushPendingInsts` `130 ms` → `30 ms`).
  - **P3.2** : `ChunkBuf` pur 8-slot `BufTail` + `concatCL` équilibré dans `Mu.Pure` (**`-3.1 GB`** d'allocations Lexer), `derefMeta` + `substRigid` sharing-preserving dans `Mu.Type.Types` & `Mu.Check`, pré-filtrage 0-fundep dans `Mu.Type.Entailment` → `fe Cold` **`3.21 s` → `2.22 s`**, `fe Inc` **`0.26 s` → `0.14 s`**, `fe Inc shared` **`0.17 s` → `0.11 s`**.
- [x] Optimiser le driver `gopurs` / `build-cache` / `Builder.purs` et recouvrir les E/S Cold :
  - **P3.3** : `ReusePublished` + `stageUnchanged=false` + `stagedData` dans `tools/build-cache` (`Go exports` `126 → 27 ms`, `cache close` `84 → 12 ms`), `Set Int` `pairWaits` dans `Builder.purs`.
  - **P3.4** : `restoredByIndex` + `Set.findMin st.ready` O(log N) dans `Builder.purs` (`PBO producer Cold` `1 703 → 1 450 ms`, `inc_shared` `369 → 180–271 ms`).
  - **P3.5** : `ExpandGlobs` parallèle + fast-path `*.purs` (`MuHost.go` & `Mu/FFI/Host.go`), recouvrement asynchrone Cold de `ensureGoDependencies` (`-335 ms` quand `go.mod` absent) et `prev-sources.pack` (`-42 ms`).
- [x] Bilan pré-P4 mesuré (`b8x --dev`, 4 scénarios, `go build -N -l` inchangé, 287/287 PASS) : **`21.78 s` → `~13.9–14.2 s` (`-35%` à `-36%`)**, dont **3 scénarios incrémentaux cumulés `3.25 s` vs `7.07 s` pour `iris → JS` (`2.18×` plus rapide qu'`iris` !)**.

## P4 — Certification finale & mise à jour officielle `altbak.pub` + `gopurs`
- [x] Certifier le point fixe self-hosted 2 étapes `gopurs-native` (Stage 1 == Stage 2, **0 byte diff**, `bin/gopurs-native` installé).
- [x] Vérifier `b8x` autonome sans `--main` (2 710 modules, zéro `purs`/`iris`/`spago`/`node`) + `Test.Main` **287/287 PASS** (`--dev` & Release) + `b8x` unit tests **32/32 PASS** + `gopurs` Go & Node suites (`c1c`, `build-cache` race detector, `ffi-gen`, `test:profiles`, `test:launcher`, `driver-cache`, `driver-packages`, `manifest-prepared-cache`).
- [x] Vérifier l'invariant permanent `mu` (`make clean && make build && scripts/test.sh && scripts/bootstrap.sh`, **34/34 PASS**, **55/55 `corefn.json` identiques**, 0 byte diff).
- [x] Exécuter la campagne officielle `1 warmup + 5 mesures` (`GOPURS_DAEMON=0`) et mettre à jour `altbak.pub` (`README.md` + SVG + `docs/benchmark-results/2026-12-04-gopurs-dev-perf.json`) et `gopurs` (`tools/gen-readme-charts.mjs` + 14 SVG) :
  - **`b8x --dev` (4 scénarios, 287/287 PASS)** : **`21.78 s` → `14.64 s` (`-32.8%`, `0.30×` vs `purs → JS`)** — dont 3 incrémentaux cumulés **`3.40 s` vs `7.07 s` pour `iris → JS` (`2.08×` plus rapide qu'`iris` !)**.
  - **`b8x` Release (4 scénarios, 287/287 PASS)** : **`38.37 s` → `33.76 s` (`-12.0%`, `0.70×` vs `purs → JS`)**.
  - **`PS → IR, mu` (`b8x`, 4 scénarios)** : **`7.04 s` → `5.21 s` (`-26.0%`, `0.11×` vs `purs → JS`)**.
  - **Frontend standalone (`mu`, 5 scénarios)** : **`7.22 s` → `5.70 s` (`-21.1%`, `1.88×` plus rapide qu'`iris TAST fork` `10.74 s`, et désormais plus rapide qu'`iris TAST fork` même sur `b8x` Cold : `4.50 s` vs `4.64 s`)**.
  - **`App + AppAll` (`--dev` vs `googoo` `4.73 s`)** : **`4.75 s`** (`G = 0.88×` vs `0.90×`, `μ = 0.91×` vs `0.94×`, `Q₄ = 1.19×` vs `1.35×`).

---

# Phase 2 — Cap sous `10 s` sur `b8x --dev` (zone `iris → JS` `9.80 s`) & sous `4.3 s` sur `App + AppAll`

## P5 — Profilage post-P4 & accélération structurelle `mu` (`fe` : `2.83 s` → cible `~1.4–1.8 s` ; `mu` standalone `5.70 s` → `~3.5–4.0 s`)
- [x] **P5.0** : Capturer un profil CPU + allocations (`GOPURS_ALLOC_PROFILE=1` + `PPROF`) du binaire P4 certifié sur `b8x --dev` (Cold & Inc) et `mu` standalone Cold pour mesurer les vrais hotspots restants :
  - **Constat empirique (`/tmp/p5-cold.alloc.prof` = `22.61 GB`)** : `bindMeta` n'est que `272 MB` (`1.2%`) — les vrais monstres prouvés sont : (1) `Gopurs/Preparation.purs` `Array.slice` reboxing O(N²) de `CoreFn.Module` (**`1.58 GB`**), (2) `Gopurs/Driver/TreeShake.purs` `List DeclTarget` reboxing (**`1.02 GB`**, `307 ms`), (3) `Mu.Check` `qEnv`/`qCtors`/`qTypes` + `depIfaces` + `Warnings` indexés par `ModuleName` (`Array String`) → **`1.23 GB`** `UnboxStringArray` + **`1.04 GB`** `resolveImports` + **`1.03 GB`** `checkModuleWarnings`, (4) `tyToCoreFnMemoWithSize` / `NativePtrMemoApply` (**`1.78 GB`**, `NewNativePtrMemo` `198 MB`), (5) `go build -gcflags="all=-N -l"` = **`-0.84 s`** Cold (`5.73 s → 4.88 s`, 287/287 PASS en `11.56 s`).
- [x] **P5.1** : Optimisations à plus fort ROI prouvées par P5.0 :
  - `Gopurs/Preparation.purs` (boucle indexée sans `Array.slice`, **`-1.58 GB`**) + `Gopurs/Driver/TreeShake.purs` (`TargetList` monomorphe, **`-1.02 GB`**, `tree-shake` `329 → 55 ms` `5.9×`, `prepare+monomorphize` `460 → 167 ms` `2.7×`).
  - `Mu.Check` / `Mu.Syntax.Desugar` / `Mu.Type.Entailment` / `Mu.Check.Warnings` / `Mu.Check.Exhaustivity` / `Mu.Driver` : `QMap` 2 niveaux (`Map String (Map String a)`), `Map String` à la place de `Map (Array String)`, `tyToCoreFnMemoWithSize` éta-réduit (**`-839 MB`** flat), `NewNativePtrMemo` lazy, `checkModuleWarnings` borné aux modules importés, `scanModuleHeader` avant pruning `--main`.
- [x] **P5.2** : Gains validés (`b8x --dev` Cold allocs `31.86 → 22.66 GB` **`-28.9%`**, `mu` standalone `b8x` Cold **`4.50 → 3.49 s`** `1.33×` plus rapide qu'`iris TAST fork`, `mu` 34/34 PASS).

## P6 — Backend `--dev` ultra-léger : PBO minimal & cache incrémental sans surcoût (`be` : `4.42 s` → cible `~1.2–1.8 s`)
- [x] **P6.1** : Profilage CPU + allocs PBO & cache (`Semantics.purs` `TypeSubstitution.substituteMaybe` **`917 MB`** gaspillés avant `isIdentityImplementation`/`classAccessorField` ; `Wire.purs` `encodeArrayWith` **`3.97 GB`** ; `inc_shared` décodage `0.json` de 105 lecteurs).
- [x] **P6.2** :
  - `Semantics.purs` : garde `shouldInstantiateForSpine` + déplacement de `isIdentityImplementation`/`classAccessorField` avant `instantiateNeutral` (**`-917 MB`**, sémantique 100 % identique Release & Dev).
  - `Wire.purs` : fast-paths `n = 0/1/2` + `Effect.forE` dans `encodeArrayWith` (**`-54%`** d'allocations).
  - `Cache/Modules.purs` + `Driver/Build.purs` : `devFilteredImplementations` (`-85%` taille `1.json`), `recordOptimizedExports` + `unchangedPboExports` + `lookupHeaderForce` + `stubbedDynamic` + ordre topologique des stubs dynamiques (`inc_shared` `awaitMillis` **`99 → 17 ms`**, `PBO producer` `172 → 88 ms`).
- [x] **P6.3** : Coût fixe réduit sur `App + AppAll --dev` (`4.75 s` → **`3.74 s`** avec P7.2, **`1.26×` plus rapide que `googoo` `4.73 s`** !).

## P7 — Accélération `go build` en `--dev` & parallélisation des dépendances Go (`go` : `7.32 s` → cible `~4.0–5.5 s`)
- [x] **P7.1** : Mesures empiriques `-gcflags="all=-N -l"` vs `gopurs/output/...=-N -l` (`App` `-0.27 s`, `AppAll` `-0.34 s`, `b8x` `-0.77 s`, runtime `Test.Main` 287/287 PASS en `11.6 s` vs `10.6 s`) et `-ldflags="-w"` (`-0.11 s` par link, stack traces préservées).
- [x] **P7.2** : Commande unifiée one-shot `gopurs --build [-o <path>]` (`Config.purs`, `MuHost.{purs,go,js}`, `Driver.purs`) : `StartGoDepsPrewarm` (std runtime + imports `.go` de `ffiDir`/`src`/`test` + modules externes `go.mod` des packages `spago.yaml`, couverture 100 % prouvée sur `b8x` : 0 package manqué sur 175 ; zéro déchet stdlib sur `App`/`AppAll` ; `-p=6` / `-p=4`), recouvrement de `go build` avec `cache close` + `ffi digests` + `coldMetaFiber`. Mesure sonde : `b8x --dev` Cold **`11.24 → 7.47–7.78 s`**, total 4 scénarios **`14.64 → ~10.4–10.7 s`**, `App + AppAll --dev` **`4.75 → 3.74 s`** (vs `googoo` `4.73 s`).

## P8 — Certification finale complète & publication `altbak.pub` + `gopurs`
- [x] Certifier le point fixe self-hosted 2 étapes `gopurs-native` (Stage 1 == Stage 2, **0 byte diff**, `bin/gopurs-native` installé) + `bin/gopurs.js` reconstruit sous `purs 0.15.16` (0 erreur, `spago.lock` intact).
- [x] Vérifier l'invariant permanent `mu` (`make clean && make build && scripts/test.sh && scripts/bootstrap.sh`, **34/34 PASS**, **55/55 `corefn.json` identiques**, 0 byte diff, Stage 2 **34/34 PASS** ; `mu/bin/mu` reconstruit avec le nouveau `gopurs-native`, 34/34 PASS).
- [x] Vérifier `b8x` autonome sans `--main` (2 710 modules, `corefn.json=0`, `--dev` `15.30 s` & Release `88.15 s`) + `Test.Main` **287/287 PASS** (`--dev` & Release sous `PATH` strict sans `purs`/`iris`/`spago`/`node`) + `b8x` unit tests **32/32 PASS** + suites Go (`c1c`, `build-cache -race`, `ffi-gen`) & Node (`test:profiles` 12/12, `test:launcher` 9/9, `cli.test.mjs` 33/33, `driver-cache`, `driver-packages`, `manifest-prepared-cache`).
- [x] Campagne officielle `1 warmup + 5 mesures` (`GOPURS_DAEMON=0`, `GOCACHE` vide à chaque Cold) et mise à jour `altbak.pub` (`README.md` + SVG + `docs/benchmark-results/2026-12-04-gopurs-dev-perf-p2.json`) + `gopurs` (`tools/gen-readme-charts.mjs` + 14 SVG + `README.md`, `npm run docs:check` PASS) :
  - **`b8x --dev` (4 scénarios, 287/287 PASS)** : **`21.78 s` → `14.64 s` (P4) → `10.64 s` (P8 : `-51.2%` vs départ, `-27.4%` vs P4, `0.22×` vs `purs → JS`, `Q₄ = 0.94×` plus rapide que `purs → JS` sur les 4 scénarios, à `0.84 s` d'`iris → JS` `9.80 s`, dont 3 incrémentaux cumulés `2.92 s` vs `7.07 s` soit `2.42×` plus rapide qu'`iris` !)**.
  - **`b8x` Release (4 scénarios, 287/287 PASS)** : **`38.37 s` → `33.76 s` (P4) → `28.55 s` (P8 : `-25.6%` vs départ, `-15.4%` vs P4, `0.59×` vs `purs → JS`, Cold `23.33 s` < `purs → JS` `25.92 s`)**.
  - **`PS → IR, mu` (`b8x`, 4 scénarios)** : **`7.04 s` → `5.21 s` (P4) → `4.14 s` (P8 : `-41.2%`, `0.09×` vs `purs → JS`)**.
  - **Frontend standalone (`mu`, 5 scénarios)** : **`7.22 s` → `5.70 s` (P4) → `4.50 s` (P8 : `-37.7%`, `2.39×` plus rapide qu'`iris TAST fork` `10.74 s`, et `b8x` Cold `3.50 s` vs `4.64 s` soit `1.33×` plus rapide !)**.
  - **`App + AppAll` (`--dev` vs Rust `googoo` `4.73 s`)** : **`4.75 s` → `3.78 s` (`0.80×`, `1.25×` plus rapide que `googoo`, `Q₄ = 0.95×` — plus rapide que `googoo` sur les 6/6 scénarios !)** ; Release **`6.14 s` → `4.78 s`** (`1.01×`, à parité avec `googoo` même en Release !).
