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
- [ ] Éliminer les passes et écritures de preuves/caches superflues sur le chemin `--dev` Cold (`Prepare` / `PBO` / `Proofs` / `ModuleCache` / `BuildManifest`).
- [ ] Évaluer et implémenter un mode `--dev` plus direct (`mu TAST → Go` avec PBO minimal / zéro spécialisation lourde) tout en préservant l'exactitude 287/287 sur `b8x` et 106/106 sur `altbak.pub`.
- [ ] Rendre le chemin incrémental 1-fichier (`inc_literal` `1.20 s`, `inc_shared` `1.09 s`) strictement paresseux (éviter de charger/valider l'ensemble des 2 710 modules quand 1 seul module a changé).

## P2 — Compacité du Go `--dev` & accélération de `go build` (`go` : `9.51 s` → cible `~5.0–6.0 s`)
- [ ] Mesurer et réduire le coût de `go tool compile` sur le Go généré en `--dev` (réduction LOC, limitation des constructeurs génériques Go `[T, U]` / `Rebox` / wrappers spécialisés en `--dev`).
- [ ] Évaluer `-ldflags="-w"` (ou `-s -w`) en mode `--dev` dans les runners (`b8x/bin/_go-run`, `b8x/bin/build`, benchmarks `--dev`) si le gain linker est significatif sans dégrader les stack traces Go.
- [ ] Optimiser la découpe en packages Go pour `inc_shared` (`Util.Json.String` : `2.30 s` de `go build`) afin de limiter la cascade de recompilation Go.
- [ ] Explorer le recouvrement (pipelining) `gopurs` ↔ `go build` / pré-chauffage `GOCACHE` des couches basses en Cold si rentable.

## P3 — Accélération `mu` Cold & Inc inspirée d'`iris` + pipelining (`fe` : `3.90 s` → cible `~1.8–2.2 s`)
- [ ] Attaquer les hotspots réels identifiés par `pprof` dans `mu` (`Check`, `Unify`, `Entailment`, `Parser`, `CSE`, `muModuleToCoreFn`) : interning / réduction allocations `Map`/`Set` / structures plates inspirées d'`iris`.
- [ ] Supprimer ou recouvrir la barrière `mu → gopurs` (pipelining par niveaux du DAG quand rentable) et réduire l'overhead Cold d'écriture de `.mu-cache` (`writeColdCache` asynchrone).
- [ ] Accélérer `mu` Inc (`0.26 s` → `< 0.12 s`) : stat/index binaire compact sans re-parsing inutile.

## P4 — Certification finale & mise à jour officielle `altbak.pub` + `gopurs`
- [ ] Certifier le point fixe self-hosted 2 étapes `gopurs-native` (Stage 1 == Stage 2, 0 byte diff).
- [ ] Vérifier `b8x` `b -c` autonome + `Test.Main` **287/287 PASS** (Release & `--dev`) + `b8x` unit tests **32/32 PASS**.
- [ ] Vérifier l'invariant permanent `mu` (`make clean && make build && scripts/test.sh && scripts/bootstrap.sh`, 34/34 PASS, 55/55 `corefn.json` identiques).
- [ ] Exécuter la campagne officielle `1 warmup + 5 mesures` (`GOPURS_DAEMON=0`) et mettre à jour `altbak.pub` (`README.md` + 110 SVG) et `gopurs` (`README.md` + 14 SVG) + archives JSON.
