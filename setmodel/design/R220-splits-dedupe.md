# Run 220: deferred splits (S4, S5, S6) and duplicate removal (S7)

Base 357b8b919 (run 219 docs). Plan: `R215-three-layer-plan.md` (Revision 1), boundary note `R216-core-boundary.md`.
Archives: `design/r220/*.txt`. File map: `design/r220/file-map.txt`.

## Outcome per task

| Task | Outcome | Commit |
|---|---|---|
| S6 generic Nested parts to Mutual | landed | 35cdb271c |
| S4 observation API out of Core | landed | 239e8488d |
| S5 split of `Mutual/ModelGlobal.v` | skipped (blocker below) | none |
| S7 dedupe ModelGlobal / ModelGenericBlocks | skipped (blocker below) | none |

Order: S6 came first because it is a pure re-rooting of the Include chain (it only moves text upward, from Nested to Mutual), and S4 then needed the final chain shape to decide where its mixin is included. S5 and S7 were analysed last, on top of both.

### S6 (35cdb271c)
- New `Mutual/ModelRealizedEnv.v` (functor `ModelRealizedEnv`, Include `ModelBlocks`). It holds the record `realized_env_model` plus `ordinary_realized_environment`, `realized_indices`, `realized_sound_in_fix_par`, `realized_sound_in_fix`, `realized_sound_in_par`, `realized_sound_in`, `realized_consistency` and `realized_empty_inductive` (from `Nested/ModelRealizedEnvironment.v`). It also holds `block_step`, `const_step_ok` and `block_step_ok` (from `Nested/ModelNestedGenv.v`).
- `Nested/ModelGenericBlocks.v` moved to `Mutual/ModelGenericBlocks.v` with `git mv`. Its Require/Include changed from `ModelNestedGenv` to `ModelRealizedEnv`.
- New `Mutual/ModelGenvRename.v`:
  - Top level: `ind_occ_ok` family.
  - Submodule `GRen`: `genv_rename` .. `interp_rename_off`, taken from `Nested/ModelGenericBlockRealization.v`.
  - `GR` there does `Include GRen.` and the file does `Require Export ModelGenvRename`, so every `GR.*` name and every top-level name is unchanged for clients.
- Chain is now ModelBlocks <- ModelRealizedEnv <- ModelGenericBlocks <- ModelGenvRename <- ModelNestedChecking <- ... <- ModelRealizedEnvironment <- ModelNestedGenv <- ModelNestedStep <- ModelGenericBlockRealization. The main chain has +2 Include layers; perf below shows no cost.
- Proof edits: none. Text check (`movecheck-S6.txt`): 4 lines removed and 47 added, all Require/Import/Module/End/Include/comment plumbing.

### S4 (239e8488d)
- `Core/NestedUnaryObservations.v` moved to `Nested/` with `git mv`, content unchanged.
- The observation API moved out of `Core/ModelInductive.v` (756 -> 477 lines):
  - From `Section Ind`: constructor_observation*, unary_observation*, first_sort_projection_bound.
  - constructor_observation(_index)_agree.
  - unary_observation_case .. unary_projection_factorization.
- It now lives in the new `Nested/ModelObservations.v`:
  - `Module Type ModelInductiveT`.
  - Mixin functor `ModelObservations (Z) (I : ModelInductiveT Z)`. The section text is re-wrapped in `Section Obs. Context (g : genv).`
  - Plain instance `ModelInductiveObservations`.
- The mixin is included right after the base Include in the three hosts that use the API: `ModelNestedPaths` (after ModelW), `ModelNestedTypedReduction` (after ModelRelBlock) and `ModelNestedMutualRealization` (after ModelNestedChecking). None of the three Include roots is an ancestor of another, so no host includes the mixin twice.
- `modeled_constructor_observation_small` and `modeled_constructor_observation_lookup_small` moved from `Mutual/ModelGlobal.v` to `Nested/ModelNestedTypedReduction.v`. Their only users are on that root.
- Require-path updates:
  - `Nested/ModelNestedObservationMonotonicity.v`: 2 qualified paths.
  - `tests/Nested/NestedGenericMaterialCapturesTests.v`: Require line 5, Import line 379, and instance line 382, which became `ModelObservations.ModelInductiveObservations Z`.
- Proof edits (all in the moved text, `design/r220/S4-proof-edits.txt`): 16 lines (18 occurrences). Each inserts the section variable ` g` after `tset`/`penv`/`ctor_fits`/`is_ctor_val`/`ind_sem`/`branch_sem`/`ind_sem_intro`/`ind_sem_elim`. In `Section Ind` these took `g` implicitly from the section; in `Section Obs` they are already-closed constants. The elaborated statements are unchanged, as PA10 shows.
- Text check (`movecheck-S4.txt`): besides those lines, everything is plumbing.

### S5: skipped
- `ModelGlobal`'s generic part after the guard (`Section Rec`, `env_model_cons`, `block_ok_of` support) uses the concrete structural-guard instance directly: `kernel_fix_checks_ok`, `fix_blocks_of_checks`, `sound_in`, `sound_in_par`, `neq_negb`.
- So the contiguous cut from R216 (env model / guard instance / rest / positivity tail) would put the "generic" rest above `Mutual/Instance/`. It would not separate generic from concrete, and it would add 2 more Include layers to the main chain.
- Options:
  - (a) Do the cosmetic contiguous split anyway: 3 files, no proof change, +2 layers.
  - (b) Abstract `Section Rec`/`env_model_cons` over the `ind_fix_interp`/`sound_in_fix` record from run 218 (3d). This needs proof edits, and the internal statements gain a record argument.
  - (c) Fold it into S7 (b) below.

### S7: skipped
- `G.env_model_cons` (Mutual/ModelGenericBlocks) concludes `realized_env_model`, which is strictly weaker than `env_model`: `rm_sub` and `rm_rec` carry an extra `satisfies v (global_ext_constraints (Σ, φ))` premise that `em_sub`/`em_rec` lack. Only the direction env_model -> realized exists (`ordinary_realized_environment`). So ModelGlobal's `env_model_cons`, `block_ok`, `Section Rec` and `arities_rec_sound*` cannot be obtained as instances of the `G.*` versions without changing the statements.
- `ModelGenericBlocks` also sits above `ModelGlobal` in the chain and uses its first part (`block_base`, `ind_of`, `const_of`, `gV`).
- About 55 of its 68 named items are twins (`block_ok*`, `decl_ok`, `env_model_cons`, `gAr*`, `gV_agree_rest*`, `genv_agree_*`, `arities_rec_sound*`, `rel_*`, about 35 `ro_*`). Generalising one development to cover both would touch roughly 2000 proof lines. That is over the 600-line limit, and it changes public internal statements.
- Options:
  - (a) Generalise the generic record over premise strength, e.g. a constraint predicate parameter that is `fun _ => True` for env_model, and derive both.
  - (b) Prove the `env_model` field versions from the realized ones at `genv_of` by strengthening the realized premises at the call site, i.e. show `em_sub` holds under the extra satisfies-premise only when it is dischargeable. That needs a new lemma and is likely not possible in general.
  - (c) Split ModelGlobal (S5 b) so the generic part precedes both, then re-prove ModelGlobal's lemmas as corollaries.
  - (d) Accept the twins.

## Layer-dependency checks (final tree)
- `coredep.py` (`design/r218/coredep.py.txt`): `core files checked: 19  with Mutual/Nested deps: 0` (`coredep.out.txt`).
- `mutualdep.py` (new, `mutualdep.py.txt`): no `Mutual/` file outside `Instance/` transitively Requires a `Nested/` file. 17 of 20 still Require `Mutual/Instance/` files (unchanged in kind from base, where it was 14 of 17).
  - The roots are direct Requires: ModelBlocks -> SupportedSpec; ModelFibreSmall -> GuardInst; ModelRecursive -> GuardInst, SupportedPositivity; ModelGenericBlocks -> SupportedPositivity, SupportedSpec; ModelGlobal -> SupportedSpec; ModelRelBlock -> SupportedPositivity.
  - Everything above ModelRecursive inherits these. Not forced: removing them is exactly the S5/S7 parameterisation.
  - Output in `mutualdep.out.txt`.

## Line counts (files / lines)

| Layer | base 357b8b919 | after S6 | after S4 (final) |
|---|---|---|---|
| root theories | 7 / 1827 | 7 / 1827 | 7 / 1827 |
| Core | 20 / 12836 | 20 / 12836 | 19 / 12493 |
| Mutual (outside Instance) | 17 / 16633 | 20 / 19442 | 20 / 19408 |
| Mutual/Instance | 4 / 397 | 4 / 397 | 4 / 397 |
| Nested | 327 / 163116 | 326 / 160360 | 328 / 160786 |
| tests/Nested | 46 / 17884 | 46 / 17884 | 46 / 17884 |

## Verification
- Every commit passed (`verify.txt`): make -j8 0, `make -f Makefile.rocq -q real-all` 0, make tests 0, coverage prints only the `RelevanceSketch.v` line, PA10 byte-identical to `design/r185/PA10.out.txt` (no new reference needed), `Print Assumptions consistency_no_inductives` byte-identical to `design/r219/PA-no-inductives.out.txt` (`PA-no-inductives.out.txt` here; no new corollary this run), coredep 0.
- Protected files untouched: `Nested/ModelNestedEnv.v`, `tests/Nested/ModelNestedEnvTests.v`, `Nested/NestedEnvConsistency.v`.
- tests-long, tests-extracted and the design/r185 and r205 drivers needed no change: they Require only unchanged short names.
- No tools/ edits.
- Stale outputs deleted: `Nested/ModelGenericBlocks.*` and `Core/NestedUnaryObservations.*`.
- Final long tests: exit 0 (`rm -f tests-long/*.vo; make -j8 long-test-typing long-test-cs`, 2015.8 s wall, load 0.77 -> 1.14).

## Perf (`perf.txt`; 3 interleaved rounds; seconds)

| Tag | ModelSound | ModelNestedEnv | ModelNestedEnvTests | load |
|---|---|---|---|---|
| r219 final (mean) | 12.61 | 21.15 | 107.00 | 0.72-1.11 |
| base 357b8b919 (round 1 only) | 12.75 | 20.91 | 106.71 | 0.29-0.66 |
| S6 (mean) | 11.80 | 19.73 | 102.47 | 0.77-1.17 |
| S4 (mean) | 11.76 | 19.71 | 102.22 | 0.98-1.14 |

- S4 vs S6: -0.3% / -0.1% / -0.2%.
- Against base the numbers are 4-8% faster. That is machine drift: S6 did not touch anything `ModelSound.v` depends on, yet it is 7% faster than base.
- Base rounds 2-3 are invalid because files moved during the run. The interleaving is per tag, not base vs new.
- Default build: an incremental `make -j8` took 610.8 s after S6 and 708.2 s after S4 (load about 0.7-1.3). The run 216 full build was 823.6 s. No full rebuild was done because `make clean` is forbidden.
