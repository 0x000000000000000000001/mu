# `mu` Frontend Fix Report (`blitz-fix/mu`)

- **Worktree:** `/Users/0x1/Documents/htdocs/blitz-24h/fix-mu`
- **Branch:** `blitz-fix/mu` (branched from `mu` `HEAD` `a7e0bc5`)
- **Oracle:** Official `/opt/homebrew/bin/purs` `0.15.15` (CoreFn + Node v24.8.0 JS runtime)
- **Hosts verified:** Native Rust (`mu-rust` via `scripts/build-rust.sh --dev`), Native Go (`mu-go` via `gopurs --dev`), PureScript JS (`mu-js` via `purs compile` + Node), and self-hosted Stage-2 Go (`mu-stage2`)
- **Sibling FFI patches required:** None (`patches/` empty; all 4 issues live cleanly inside `mu`)

---

## Executive Summary

All four P1 `mu` frontend bugs were empirically reproduced against official `purs 0.15.15`, fixed generally with multi-type and IEEE-754 edge-case coverage, verified across JS, Go, and Rust hosts (plus end-to-end runtime parity via `fix-mu -> purjs --from-corefn` in both `--dev` and `--release`), and locked down with permanent regression tests in `scripts/test.sh` (Sections 5, 22, 23, 24, 25).

| # | Bug / Ref | Commit | Status | Summary |
|---:|---|---|---|---|
| 1 | `RC-S3` (`Prim.Row.Nub` / `Prim.Row.Union` / `Record.merge` overlapping labels) | `7f93222`, `e7e749e` | FIXED | Solve `Prim.Row.Nub` on partially/fully constrained target rows, flatten nested `TRow` tails, enforce left-biased `Prim.Row.Union` soundness in both `improvePrimConstraint` and `validatePrimMagic`, and validate both `Nub` and `Union` in `solveRec`. |
| 2 | `purs-toml` 1.1 (backtick infix precedence) | `040c906` | FIXED | Bind backtick infix strictly tighter than all symbolic operators (left-associative), parse symbolic operator chains inside backticks, and resolve parenthesized operators inside backticks. |
| 3 | `pbo-confluence` 2.3 (`-0.0` sign bit in `tcorefn` JSON & warnings) | `9173f9f` | FIXED + VERIFIED | Confirmed `ToJson` / `Host.Default.ToJson` / `Optimize` already preserve `-0.0` at `a7e0bc5` (stale Dec 6 prebuilt `htdocs/mu/bin/mu` predated `8f54367`), fixed remaining `-0.0` sign-bit loss in `Mu.Check.Warnings` (`UnusedExplicitImport` on `negate`), added finiteness guard in `Mu.Pure.parseNumber`, and verified bit-exact `-0.0` across JS, Go, Rust, and pure `ToJson`. |
| 4 | `purs-toml` 1.5 (`.mu-cache` source-set invalidation & `pruneFilter` scope handling) | `82d93d8`, `e7e749e` | FIXED | Track canonical `sources-scope.txt` hash alongside untouched `prune-scope.txt`, avoid writing `prune-scope.txt` when `pf.select` returns empty (missing target root), require source-set or exact-manifest match for `samePruneScope`, distinguish `Just { scopeKey: "", select }` from `Nothing`, and deduplicate input paths. |

---

## Detailed Bug-by-Bug Analysis

### 1. `[P1]` `Prim.Row.Nub` / `Record.merge` With Overlapping Labels (`RC-S3`)

- **Commits:** `7f93222` (`fix(entailment): solve Prim.Row.Nub on constrained rows and validate Nub`), `e7e749e` (`fix(entailment,driver): harden Prim.Row.Union soundness and empty-scopeKey pruneFilter`)
- **File modified:** `src/Mu/Type/Entailment.purs`
- **Before (empirical repro on `findings/purjs/compile-error-444ab399/Main.purs` and adversarial soundness probes):**
  - Official `purs 0.15.15`: compiles `RC-S3` cleanly and prints `999,-7,hi`.
  - Baseline `mu-go` & `mu-js`: failed `RC-S3` with `error [NoInstanceFound]: type error: no type class instance found for Data.Show.Show ?t7`.
  - Baseline `mu` also silently accepted invalid `Record.merge` / `Prim.Row.Nub` programs that `purs 0.15.15` rejects.
  - Post-`7f93222` adversarial audit additionally caught two `Prim.Row.Union` type-soundness bugs (both causing runtime String-as-Int confusion):
    1. `validatePrimMagic` fell through to `_ -> true` for `Prim.Row.Union`, allowing zero-meta overlapping `disjointUnion { x: "NOT_AN_INT" } { x: 1 } :: { x :: Int }`, `disjointUnion { x: 1 } { x: 2 } :: { x :: Int }`, and `unionRec { x: "NOT_AN_INT" } { x: 1 } :: { x :: Int }` to pass.
    2. `improvePrimConstraint` still had `Tuple (TRigid _) (Tuple (TRow fs2 Nothing) ...)` arms that prepended right-hand labels in front of an open rigid left row, accepting both `bad :: forall r1 r2. Nub (x :: Int | r1) r2 => Record r1 -> Record r2; bad r = merge r { x: 1 }` and `idRight :: forall r. Nub r r => Record r -> Record r; idRight r = merge r {}` (both rejected by `purs 0.15.15`), and backwards `right union -> left` subtraction allowed mismatched open tails (`Union ?l (x :: Int) (x :: Int | r)`).
- **Root cause:**
  1. In `improvePrimConstraint` (`src/Mu/Type/Entailment.purs`), the `[ "Prim", "Row", "Nub" ]` arm only matched `Tuple o (TMeta _)`. When `let merged = Record.merge { x: 999, extra: "hi" } rSmall` was followed by field projections (`merged.x`, `merged.y`, `merged.extra`), those projections unified `nubbed` with an open row `TRow [("x", ?t7), ("y", ?t8), ("extra", ?t9)] (Just ?t10)` before constraint improvement ran. Because `nubbed` was a `TRow` rather than a bare `TMeta`, `Nub` fell through to `_ -> Right (Tuple false st)` and left `?t7..t10` permanently unsolved.
  2. When `orig` had an unsolved `TMeta` tail, the old arm could prematurely unify `nubbed` before the tail resolved. Conversely, when `orig` had a nested `TRow` tail, it was not flattened before deduplicating.
  3. In `solveRec`, an early `if isPrimMagicConstraint wanted.classFqn` return bypassed `validatePrimMagic` (leaving the check in `tryRecordBuiltin` unreachable), and `validatePrimMagic` did not validate `Prim.Row.Nub` or `Prim.Row.Union`.
  4. In `Prim.Row.Union` improvement, open-left `TRigid` arms reversed left-to-right duplicate label priority and broke soundness when combined with `Nub`, and `subtractAndUnifyFields` / `subtractAndUnifyFieldsRight` silently ignored missing labels and allowed open-tail `u` with closed `r`.
- **Fix:**
  - Added `flattenRow :: Ty -> Ty` to normalize nested `TRow` tails and updated `tyEqWild` to flatten nested `TRow` tails consistently.
  - Updated `improvePrimConstraint` for `Prim.Row.Nub`: whenever `flattenRow origRaw` is a closed row `TRow fs Nothing`, compute `deduped = TRow (dedupFields fs) Nothing` (left-biased deduplication preserving the first occurrence of each label) and unify `nubbed` with `deduped` regardless of whether `nubbed` is a `TMeta`, an open projected `TRow`, or a closed `TRow`. Open `TMeta`/`TRigid` tails wait for resolution or improve via `improveFromGivens` (since `Prim.Row.Nub` has fundep `[0] -> [1]` in `classMap`).
  - Hardened `improvePrimConstraint` for `Prim.Row.Union` (`e7e749e`):
    - Removed the unsound `Tuple (TRigid _) (Tuple (TRow fs2 Nothing) ...)` arms completely; `left right -> union` applies strictly when `flattenRow lArg` is a closed row `TRow fs1 Nothing` (including empty `()`).
    - Replaced lenient subtraction with `subtractAndUnifyFieldsStrict` (for `left union -> right`, rejecting missing labels on non-meta tails) and `subtractAndUnifyFieldsRightStrict` (for `right union -> left`, guarded by `rowTailsMatch` so `l` is only inferred as a closed row when `r` and `u` share matching tails, and never overriding a rigid/open `l` before `improveFromGivens`).
  - Restored `validatePrimMagic givens wanted` at the `isPrimMagicConstraint` branch in `solveRec` and added both `Prim.Row.Nub` and `Prim.Row.Union` (`validateRowUnion`) validation in `validatePrimMagic`:
    - `Prim.Row.Nub`: closed rows must satisfy `tyEqRow (TRow (dedupFields fs) Nothing) nubbed`; ungiven open rows are rejected unless `TAny`.
    - `Prim.Row.Union`: closed-left rows `TRow fs1 Nothing` must satisfy `tyEqRow (flattenRow (TRow fs1 (Just r))) u` (preserving left-to-right duplicate-label multiplicity and order); open-left rows with a concrete prefix `TRow fsL (Just tlL)` peel `fsL` strictly from the front of `u` via `subtractFieldsLeftExact` and require the reduced constraint to match a given; all other ungiven open/rigid/meta-left rows are rejected unless `TAny`.
- **Generated `tcorefn` & runtime verification:**
  - Inspected `Main/corefn.json` for `m1..m6`:
    - `m1`: `{x :: Int, y :: Int, extra :: String}`
    - `m2`: `{x :: String, flag :: Boolean, num :: Number}` (left-biased heterogeneous overlap)
    - `m3`: `{x :: String, y :: Int, z :: Number}` (3-way chained overlap)
    - `m4`: `{n :: Number, i :: Int, s :: String, b :: Boolean, r :: {k :: Int}, a :: Main.Tag, w :: String, extra :: Int}` (7-type overlap including `-0.0`, nested `Record`, ADT, unwrapped `newtype`)
    - `m5`: `{x :: Int, y :: Int}` (polymorphic `Nub (x :: Int | r1) r3`)
    - `m6`: `{x :: String, a :: Int, b :: Boolean}` (polymorphic `Union r1 r2 r3 => Nub r3 r4`)
  - 82/82 compile-time accept/reject parity cases (62-case Union/Nub oracle matrix + 20 extra adversarial probes across `mu-js` and 41/41 on native `mu-rust`) matched official `purs 0.15.15` with zero soundness mismatches.
  - All 383 stdlib modules in `purjs/.spago/p/` (including `record`, `prelude`, `profunctor-lenses`, `argonaut`, `language-cst-parser`) compiled cleanly on native `mu-rust` with zero regressions.
  - End-to-end runtime parity via `fix-mu -> purjs --from-corefn` (`--dev` and `--release`) matched `/opt/homebrew/bin/purs` 0.15.15 byte-for-byte across multi-type `Record.merge` (`Int`, `Number` with `NaN`/`-0.0`/`+0.0`/`+/-Inf`/non-associative `(0.1 + 0.2) + 0.3`, `String`, `Boolean`, nested `Record`, ADT, `newtype`, aliasing `merge r r`, escaping closure, triple overlap), `Record.disjointUnion`, backtick `parseHex4`, and `-0.0`.

---

### 2. `[P1]` Backtick Infix Operator Precedence (`purs-toml` 1.1)

- **Commit:** `040c906` (`fix(syntax): bind backtick infix tighter than all symbolic operators`)
- **Files modified:** `src/Mu/Syntax/Desugar.purs`, `src/Mu/Syntax/Parser.purs`
- **Before (empirical repro from `purs-toml` 1.1):**
  - Input: `infixl 10 g as .|.` and `test a b = a \`f\` 4 .|. b`
  - Official `purs 0.15.15`: `(\a -> (\b -> ((g ((f a) 4)) b)))` (`(a \`f\` 4) .|. b`)
  - Baseline `mu-go` & `mu-js`: `(\a -> (\b -> ((f a) ((g 4) b))))` (`a \`f\` (4 .|. b)`), corrupting TOML JSON `\u003C` (`0x003C = 60`) into `0x3000`.
- **Root cause:**
  1. In `src/Mu/Syntax/Desugar.purs` (`resolveOpChain`), backtick infix segments were assigned hardcoded `prec: 9`, matching Haskell's default rather than PureScript 0.15's CST grammar (`ExprInfix` sits at a higher precedence layer than `ExprOp`, binding strictly tighter than every symbolic operator including `infixl 10` / `infixr 10` / `infix 10` / `infixl 100`).
  2. In `src/Mu/Syntax/Parser.purs` (`pOpChain`), the expression inside backticks was parsed with `pApp 1` instead of a symbolic operator chain without nested backticks (`expr3`), rejecting valid PureScript 0.15 expressions such as ``a `f <<< inc` b .|. 1``.
  3. Parenthesized symbolic operators inside backticks (such as ``a `(+)` b``) were placed in `seg.op` without going through `lookupOp` in `resolveOpChain`.
- **Fix:**
  - In `Desugar.purs` (`resolveOpChain` / `popHigher`), compare `isBacktick` before numeric `prec`:
    - `top.isBacktick && not inc.isBacktick`: pop `top` (backtick binds tighter than every symbolic operator).
    - `not top.isBacktick && inc.isBacktick`: shift `inc` (incoming backtick binds tighter than any stacked symbolic operator).
    - `top.isBacktick && inc.isBacktick`: pop `top` (chained backticks are strictly left-associative).
    - Resolve symbolic operator names via `lookupOp` when `seg.isBacktick && seg.backtickExpr == Nothing && not (isNonOpStart seg.op)`.
  - In `Parser.purs`, factored `pOpChainWith :: Boolean -> Int -> P SurfaceExpr` (keeping `pOpChain minCol st0 = pOpChainWith true minCol st0` eta-expanded for strict recursive bindings) and parsed backtick interiors with `pOpChainWith false 1 st1`.
- **Generated `tcorefn` & runtime verification:**
  - 24/24 backtick precedence cases (`infixl 10`, `infixr 10`, `infix 10`, `infixl 100`, chained backticks, unary minus `-a \`f\` b` and `a \`f\` -b`, mixed `+`/`*`/`==`/`&&`/`<>`/`$`, qualified functions, applied expressions, lambdas, `f <<< inc` inside backticks, `(+)` inside backticks, wildcard sections, `if`/lambda RHS, and `purs-toml`'s `parseHex4`) produced alpha-equivalent CoreFn ASTs bit-for-bit identical to `/opt/homebrew/bin/purs` 0.15.15 across `mu-js`, `mu-go`, and `mu-rust`.
  - End-to-end runtime verification confirmed `parseHex4 0 0 3 12 == 60`, `parseHex4 0 0 3 14 == 62`, and `btChain == 12,-7,7,15`, matching `purs 0.15.15` JS byte-for-byte.

---

### 3. `[P1]` IEEE-754 `-0.0` Sign Bit Preservation (`pbo-confluence` 2.3)

- **Commit:** `9173f9f` (`fix(warnings,pure): preserve -0.0 sign bit in negate usage and parseNumber finiteness`)
- **Files modified:** `src/Mu/Check/Warnings.purs`, `src/Mu/Pure.purs`
- **Empirical audit & before/after:**
  1. **Stale binary vs `HEAD`:** Empirically confirmed that the Dec 6 prebuilt `/Users/0x1/Documents/htdocs/mu/bin/mu` emitted `"literalType":"NumberLiteral","value":0.0` for `nz = -0.0`, whereas `a7e0bc5` already includes commit `8f54367` (`formatJsonNumber` checking `n == 0.0 && (1.0 / n) < 0.0`, CSE key differentiation in `Mu.CoreFn.Optimize`, and `(0.0 - 1.0) * scaled` in `Mu.Pure.parseNumber`).
  2. **Remaining `-0.0` bug in `Mu.Check.Warnings` (reproduced empirically):**
     - Input: `module WarnOnly where` + `import Data.Ring (negate)` + `nz = -0.0`.
     - Official `purs 0.15.15`: 0 warnings (since `-0.0` uses `negate`).
     - Baseline `mu` (`a7e0bc5`): emitted spurious `UnusedExplicitImport` warning for `negate` because `Warnings.purs:611` checked `if x < 0.0` (which evaluates to `false` for `-0.0`!).
     - Fix: changed `Warnings.purs:611` to `if x < 0.0 || (x == 0.0 && (1.0 / x) < 0.0)`.
  3. **Finiteness parity in `Mu.Pure.parseNumber`:**
     - `Host.{js,go,rs}` `parseNumberImpl` all reject overflowing floats (returning `Nothing` on `"-1.0e400"`), whereas `Mu.Pure.parseNumber` returned `Just (-Infinity)` (which is invalid JSON).
     - Fix: added IEEE-754 finiteness check `if scaled - scaled /= 0.0 then Nothing` in `Mu.Pure.parseNumber` while preserving `(0.0 - 1.0) * scaled` for `-0.0`.
- **Generated `tcorefn` & cross-host verification:**
  - Verified raw `"literalType":"NumberLiteral","value":-0.0` across bare `-0.0`, `(-0.0)`, records, arrays, constructors, scientific literals (`-0.0e0`, `-0.0e-5`, `-0.0e+5`), `1.0 + -0.0`, pattern binders, and `negate 0.0` on **all three hosts (`mu-js`, `mu-go`, `mu-rust`)** AND pure `Mu.Driver.compileModules` (`Mu.CoreFn.ToJson`) AND `Mu.Host.Default.ToJson` bit-for-bit parity (Section 5 & Section 24).
  - Verified runtime execution of `negZeroTag (-0.0)`, `negZeroTag 0.0`, `negZeroTag (-0.0e0)`, and `negZeroTag (negate 0.0)` outputs `-0.0,0.0,-0.0,-0.0`, matching `purs 0.15.15` JS byte-for-byte.

---

### 4. `[P1]` `.mu-cache` Source-Set Invalidation Across Root Switches (`purs-toml` 1.5)

- **Commits:** `82d93d8` (`fix(driver): invalidate .mu-cache prune scope on source-set changes`), `e7e749e` (`fix(entailment,driver): harden Prim.Row.Union soundness and empty-scopeKey pruneFilter`)
- **File modified:** `src/Mu/Driver.purs`
- **Before (empirical repro via `Mu.Api.compileFilesWithHost`):**
  - Scenario A (missing target recovery): Run 1 compiled `[src/Lib.purs, src/Main.purs]` with `pruneFilter.scopeKey = "Test.Main"` (no `test/` files); `pf.select` returned empty, yet `mu` still wrote `prune-scope.txt = "Test.Main"`. Run 2 added `test/Test/Main.purs` with `scopeKey = "Test.Main"`: `mu` saw `samePruneScope == true` and `manifestPaths ⊆ inputPathSet`, exited immediately with `compiled = []`, `cached = ["Lib", "Main"]`, and never discovered `Test.Main`.
  - Scenario B (same `scopeKey` with added source root): Run 1 compiled `[src/Lib.purs, src/Main.purs]` with `scopeKey = "Main"`; Run 2 added `test/Test/Main.purs` with `scopeKey = "Main"`: `samePruneScope` bypassed `pf.select` completely (`selectCalls = 0`) and returned stale entries.
  - Scenario C (empty `scopeKey` `Just` filter after `Nothing`): Run 1 compiled `[A.purs, B.purs]` with `pruneFilter = Nothing`; Run 2 compiled `[A.purs, B.purs]` with `pruneFilter = Just { scopeKey: "", select: \_ -> pure (Set.singleton "A") }`: `runFullScan`'s fast no-op exit conflated `desiredScopeKey == ""` with `Nothing`, returning unpruned `["A", "B"]` with `selectCalls = 0`.
- **Root cause:**
  1. `samePruneScope` checked only `scopeRes.value == pf.scopeKey` and `manifestPaths ⊆ inputPathSet` (`allPresent`), ignoring newly added source files/roots and allowing empty `pf.scopeKey == ""` to match empty `prune-scope.txt`.
  2. `writeScopeIfNeeded` wrote `desiredScopeKey` into `prune-scope.txt` unconditionally, even when `pf.select` returned `Set.empty` (target module absent, unpruned fallback).
  3. In `runFullScan`, when header scanning fell back (`collectEither scannedRes == Left _`), `needPrune` was still computed as `false`, skipping post-parse pruning, and the fast no-op exit checked `desiredScopeKey == ""` instead of matching `opts.pruneFilter` (`Nothing` vs `Just pf`).
  4. Duplicate paths in input lists could skew `cleanNodes.len == Map.size manifestByPath`.
- **Fix:**
  - Deduplicated input `paths` at entry (`dedupStrings`) while preserving order.
  - Persisted a canonical sorted SHA-256 fingerprint of the input path set in `<cacheDir>/sources-scope.txt` while keeping `<cacheDir>/prune-scope.txt` strictly unchanged as the bare `scopeKey` string (preserving 100% compatibility with downstream `purjs`/`gopurs`/`purust` `tryFastSpagoScope` readers).
  - Tracked `pruneApplied :: Boolean` through both pre-pruning and `runWithNodes`: when `pf.select` returns `Set.empty`, `effectiveScopeKey` is `""` so `prune-scope.txt` is never poisoned with an unfound target.
  - Tightened `samePruneScope` to require `pf.scopeKey /= "" && scopeRes.ok && scopeRes.value == pf.scopeKey && allManifestPresent && (sourcesScopeMatches || inputPathsMatchManifest)`:
    - Full-source warm repeats match `sourcesScopeMatches` (0 `select` calls, stats only `manifestPaths`).
    - Downstream `spago-fast-v1.json` fast-scope warm repeats (which pass the exact manifest subset) match `inputPathsMatchManifest` and preserve `sources-scope.txt` so alternating full/fast warm builds never thrash.
    - Adding, removing, or changing module roots invalidates `samePruneScope` cleanly, falls through to `runFullScan`, reuses all unchanged cached modules from `externs.pack`, and compiles only the delta.
    - Anonymous `Just { scopeKey: "", select }` filters never take `samePruneScope` or the `runFullScan` fast no-op exit (`fastExitScopeOk` explicitly distinguishes `Nothing` from `Just pf` and requires `pf.scopeKey /= ""`), so `pf.select` always runs.
  - Note: used `Array.length paths` (already deduplicated) rather than `Set.size` so `Mu.Driver` remains 100% compatible with minimal `bootstrap/lib/Data/Set.purs` for self-hosting.
- **Verification:**
  - All 8 original + 7 empty-`scopeKey` `Mu.Api` `.mu-cache` scenarios (including `Nothing` -> `Just { scopeKey: "" }`, repeated `Just { scopeKey: "" }` with different selectors and exact manifest matches, named `scopeKey` -> empty `scopeKey` clearing `prune-scope.txt`, and back to `Nothing`) passed 15/15.
  - Added native Go `Mu.Api` `pruneFilter` (including `Just { scopeKey: "", select }`) regression inside Section 5 and CLI source-root switching regression in Section 25 of `scripts/test.sh`.

---

## Test Suite & Verification Matrix

| Suite / Check | Host / Target | Result |
|---|---|---|
| Full `scripts/test.sh` (Sections 1 to 25) | `mu-rust` (`/tmp/fix-mu-harden/mu-rust`) | **81 / 81 PASS (0 failures, 29s)** |
| `Prim.Row.Union` / `Nub` adversarial parity matrix (62 + 22 cases) | `mu-js` & `mu-rust` vs `/opt/homebrew/bin/purs` 0.15.15 | **41 / 41 EXACT MATCH on `mu-rust`; 82 / 82 semantic parity on `mu-js`** |
| End-to-end runtime parity (`RC-S3` + multi-type `Record.merge` + `disjointUnion` + `parseHex4` + `-0.0`) | `mu-rust -> purjs --from-corefn` (`--dev` & `--release`) vs `/opt/homebrew/bin/purs` 0.15.15 | **EXACT byte-for-byte stdout match** |
| Backtick precedence CoreFn AST parity matrix (24 cases) | `mu-go`, `mu-js`, `mu-rust` vs `purs 0.15.15` | **24 / 24 PASS** |
| `.mu-cache` `pruneFilter` + source-root + empty-`scopeKey` matrix (15 scenarios) | `Mu.Api` (`mu-js`) + native Go (`Section 5`) + CLI (`Section 25`) | **15 / 15 PASS** |
| Full PureScript stdlib regression sweep (`purjs/.spago/p/`) | `mu-rust` | **383 / 383 modules compiled cleanly** |

---

## Remaining Items & Merge Notes

- **Downstream binary rebuilds (outside this worktree):**
  - The prebuilt standalone binary `/Users/0x1/Documents/htdocs/mu/bin/mu` (dated Dec 6) and the embedded-`mu` binaries in downstream backends (`purjs`, `gopurs`, `purust`, `phpurs`, `pypurs`) need to be rebuilt after merging `blitz-fix/mu` into `mu`'s `main` branch so they pick up both commit `8f54367` (`-0.0` serialization) and the 4 commits on `blitz-fix/mu`.
  - Note on `gopurs` release builds of `mu`: building `mu` via `gopurs` in release mode currently hits a pre-existing `gopurs` Go codegen unused-temp error (`declared and not used: __t91`), unrelated to `mu`; `Makefile` builds `mu` via `scripts/build-rust.sh` (`purust`) and `gopurs --dev` builds cleanly.
- **Exact merge instructions:**
  - Branch `blitz-fix/mu` is a clean fast-forward on top of `a7e0bc5` with 7 atomic commits:
    1. `7f93222` `fix(entailment): solve Prim.Row.Nub on constrained rows and validate Nub`
    2. `040c906` `fix(syntax): bind backtick infix tighter than all symbolic operators`
    3. `9173f9f` `fix(warnings,pure): preserve -0.0 sign bit in negate usage and parseNumber finiteness`
    4. `82d93d8` `fix(driver): invalidate .mu-cache prune scope on source-set changes`
    5. `f29f59f` `docs: add FIX_REPORT.md for blitz-fix/mu`
    6. `e7e749e` `fix(entailment,driver): harden Prim.Row.Union soundness and empty-scopeKey pruneFilter`
    7. Final `FIX_REPORT.md` update documenting hardening fixes and re-verification
  - No sibling FFI patches are needed. No files outside `/Users/0x1/Documents/htdocs/blitz-24h/fix-mu` were modified.
