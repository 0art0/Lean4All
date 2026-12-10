# Run 221: one generic model record (S7a) and a guard-generic block development (S5b)

Base 99f1d78ce (setmodel-m6). The owner approved this on 2026-12-09: S5 option (b), S7 option (a), with internal statements free to change and public theorems fixed.
Prototype verdict: `design/r221/prototype.txt` (GO). Archives: `design/r221/*.txt`.

## Result

- S7a (commit b5d9ebe15): `env_model` and `realized_env_model` are now instances of one record, `genv_model Sp Σ g`, which is parametrised by the premise `Sp` of its two constraint-sensitive fields. There is a single block development (`GM`, `GMRel`, `GMB`). The old development in `ModelGlobal`/`ModelRelBlock`/`ModelBlocks` (on `genv_of`) and the old one in `ModelGenericBlocks.G` (on an arbitrary `g`) are both derived from it. No proof twins remain for the shared lemmas.
- S5b (commit 982c617c9): the generic soundness lemmas and the block development no longer call the structural guard. They take a guard-soundness interface `guard_sound`. The structural guard is one instance (`structural_guard_sound`), and only the concrete client-facing lemmas pass it.
- Order: S7a first, then S5b. After S7a there is only one development to thread `GS` through, which halves the S5b edit. Before S7a, S5b would have had to edit both twins.
- No public statement changed. No new hypothesis on any public theorem. The three protected files are untouched; they did not even need Require changes. PA10 and PA(consistency_no_inductives) are byte-identical after each commit.

## The generic record (Mutual/ModelGlobal.v)

```
Record genv_model {cf : checker_flags} (Sp : global_env -> universes_decl -> valuation -> Prop)
    (Σ : global_env) (g : genv) : Type := {
  gm_ok : genv_ok g;
  gm_wfm ... gm_var        (the fields of the old realized_env_model, same order)
  gm_sub : forall φ ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl -> Sp Σ φ v -> x ∈ g.(g_ind) ind u v args -> Box (...);
  gm_rec : forall φ kn mdecl u v P, declared_minductive Σ kn mdecl -> Sp Σ φ v -> ... }.
```
Instances:
- `realized_env_model Σ g := genv_model (fun Σ φ v => satisfies v (global_ext_constraints (Σ, φ))) Σ g`. This is now a Definition, and `rm_*` are Definitions with the old statements.
- `env_model` **stays its own record**, with fields unchanged. Protected `Nested/ModelNestedEnv.v` (line 1292) builds an `env_model` with `constructor; try reflexivity; intros *; ...`, so an extra `gm_ok` field would break it. It is linked to the generic record by two maps:
  - `env_gm Σ : env_model Σ -> genv_model (fun _ _ _ => True) Σ (genv_of Σ.(declarations))` (supplies `genv_of_ok`);
  - `gm_env Σ :` the inverse.
- `gm_weaken Sp Sp' (h : forall Σ φ v, Sp' Σ φ v -> Sp Σ φ v) Σ g : genv_model Sp Σ g -> genv_model Sp' Σ g`.
- `ordinary_realized_environment Σ m := gm_weaken _ _ (fun _ _ _ _ => I) Σ _ (env_gm Σ m)`. Its statement is unchanged; its proof is now one line.

## Guard interface (S5b, Mutual/ModelGlobal.v)

```
Record guard_sound {cf : checker_flags} : Type := {
  gs_fix : forall (Σ : global_env_ext) (g : genv), fix_blocks Σ g;
  gs_cofix : forall (Σ : global_env_ext) Γ mfix, cofix_guard Σ Γ mfix -> False }.
Definition structural_guard_sound {cf} : guard_sound :=
  {| gs_fix := fun Σ g => fix_blocks_of_checks Σ g (kernel_fix_checks_ok Σ.1);
     gs_cofix := fun Σ Γ mfix h => PCUICGuardCorrectProofs.structural_cofix_guard_false _ _ _ h |}.
```

## Generic soundness (Section GenericSound)
Context: `{cf} (Sp) (hS : forall Σ φ v, satisfies v (global_ext_constraints (Σ, φ)) -> Sp Σ φ v) (GS : guard_sound)`.
- `gm_indices Σ g φ Σ0 : genv_model Sp Σ g -> wf Σ0 -> Σ0.(universes) = Σ.(universes) -> forall ind mdecl idecl u v args x, ... -> satisfies v ... -> x ∈ g.(g_ind) ind u v args -> ...` (old `em_indices`/`realized_indices` body). It does not use GS.
- `gm_const_interp`, `gm_decl_facts`, `gm_ind_fix_interp Σ g φ Σ0` (the run-218 records at `g`. ri_fix comes from `gs_fix GS`, ri_cofix from `gs_cofix GS`).
- `gm_sound_in_par Σ g φ Σ0 : genv_model Sp Σ g -> wf Σ0 -> Σ0.(universes) = Σ.(universes) -> sound_par (Σ, φ) g` (via `model_sound_rec`).
- `gm_sound_in Σ g φ Σ0 :` same premises, giving `(typing -> Pty) × (conv -> Pcm)`.
- Concrete instances, with unchanged statements: `sound_in`, `sound_in_par` (`Sp := fun _ _ _ => True`, `env_gm`, `structural_guard_sound`); `realized_indices`, `realized_sound_in`, `realized_sound_in_par` (`hS := fun _ _ _ h => h`).

## Generic block development
- `Module GM` (end of ModelGlobal). Context: `{g : genv} (Sp) (hS) (hSu : forall univs d rest retro φ v, Sp (mk_global_env univs (d :: rest) retro) φ v -> Sp (mk_global_env univs rest retro) φ v) (GS : forall cf, @guard_sound cf)`. It holds `block_ok Σr g kn mdecl` (record, fields bo_*), `decl_ok`, `gV_agree_rest`, `block_projs_ok`, Section Rec (`rec_hpar`, `rec_npars`, `rec_ind_eq`, `rel_ind_bound`, `rec_sub`, `rec_ind`, `rec_noctors`), and `env_model_cons`:
  ```
  Theorem env_model_cons {cf} univs retro kn d rest (Σ0 : global_env) :
    wf Σ0 -> Σ0.(universes) = univs -> fresh_global kn rest ->
    genv_model Sp (mk_global_env univs rest retro) g ->
    decl_ok (mk_global_env univs rest retro) g kn d ->
    genv_model Sp (mk_global_env univs ((kn, d) :: rest) retro) (step_of g kn d).
  ```
  Then `block_ok_arities`, `gV_agree_rest'`, `gAr`, `gAr_source`, `arities_rec_sound_source_par`, `arities_rec_sound_source` and `arities_rec_sound`.
- `Module GMRel` (end of ModelRelBlock), same Context: the 31 `ro_*` lemmas, plus `rel_small_le`, `rel_small` and `rel_field_prop`.
- `Module GMB` (ModelBlocks), same Context: `ind_closed_typed`, `arities_ind_empty_g` and `block_ok_of`.
- Step functions moved to the top level of ModelGlobal (before `genv_of_ok`, which is now proved by them): `block_step`, `const_step_ok` and `block_step_ok` (from ModelRealizedEnv); `step_of`, `step_ok`, `block_step_rec`, `step_fresh` and `step_head` (from `G`); `step_agree_fresh`, `step_agree_other` and `interp_step_fresh` (were `G.genv_agree_fresh`, `G.genv_agree_other` and `G.interp_genv_fresh`).

## Old lemmas that became instances (statements unchanged)
- ModelGlobal (at `g := genv_of rest`, `Sp := fun _ _ _ => True`, `GS := @structural_guard_sound`; models passed through `env_gm`/`gm_env`):
  - `block_ok` (now a Definition `GM.block_ok Σr (genv_of Σr.(declarations))`) and `bo_udecl` … `bo_var` (14 Definitions);
  - `decl_ok` (Definition), `gV_agree_rest`, `env_model_cons`, `block_ok_arities`, `gV_agree_rest'`;
  - `arities_rec_sound_source_par`, `arities_rec_sound_source`, `arities_rec_sound`;
  - `genv_of_ok`, `genv_of_rec`, `genv_of_fresh`, `genv_of_head`, `genv_agree_fresh`, `genv_agree_other`, `interp_genv_fresh`.
  - `gAr`/`gAr_source` keep their original Definitions, because clients use `cbn [gAr ...]`. `genv_agree_weaken` stays as it was, and the GM copy was removed.
- ModelRelBlock: `ro_hpos` and `ro_hX` (the two `ro_*` used outside, by Nested/ModelNestedLawfulSlices).
- ModelBlocks: `block_ok_of`.
- ModelGenericBlocks `G` (`Sp := satisfies`, `hS`/`hSu` the identity):
  - `G.block_ok`, `G.decl_ok` and `G.gAr` (Abbreviations of the GM ones);
  - `G.env_model_cons`, `G.block_ok_arities`, `G.arities_rec_sound`, `G.ind_closed_typed`, `G.block_ok_of` (restated; same argument structure, `{g}` first);
  - `G.realized_cons_decl`, `G.realized_cons_const`, `G.realized_cons_block` (unchanged text).
- ModelRealizedEnv: `realized_env_model` (Definition), `rm_*` (28 Definitions), `ordinary_realized_environment`, `realized_indices`, `realized_sound_in_par`, `realized_sound_in`.

## Changed internal statements
- `realized_env_model`, `block_ok`, `G.block_ok`, `decl_ok` and `G.decl_ok` changed kind: they are Definitions/Abbreviations instead of Records/Fixpoint-bodies. Their unfolded types are the same. `rm_*`/`bo_*` are Definitions, not projections, with the same statements.
- Elaborated `G.*` statements now mention `step_of`/`block_step` from the ModelGlobal functor level instead of `G.step_of` (same body). `G.step_of`, `G.step_ok`, `G.block_step_rec`, `G.step_fresh` and `G.step_head` are now top-level `step_of`, ... (no outside users).
- Removed as unused (no use outside the three dedup'd files): `em_indices`, `concrete_const_interp`, `concrete_decl_facts`, `concrete_ind_fix_interp`, `sound_in_fix_par`, `sound_in_fix`, `sound_in_checked`, `realized_sound_in_fix_par`, `realized_sound_in_fix`, `arities_ind_empty` (ModelBlocks; twin of `arities_ind_empty_g`). Also removed: the concrete copies of `block_projs_ok`, the `rec_*` of Section Rec, and the 31 `ro_*` and 3 `rel_*` of ModelRelBlock's Section RelOk (except `ro_hpos`/`ro_hX`). Their generic versions are `GM.*`/`GMRel.*`. The `G.*` internal names other than the 11 listed above are also gone; outside code used only 7 of them.
- New: `genv_model`, `env_gm`, `gm_env`, `gm_weaken`, `guard_sound`, `structural_guard_sound`, `gm_*` soundness lemmas, `step_agree_fresh`, `step_agree_other`, `interp_step_fresh`, modules `GM`, `GMRel`, `GMB`.

## Line counts

Per file, base 99f1d78ce compared with final 982c617c9 (`git diff --numstat`):

| file | before | after | added | removed |
|---|---|---|---|---|
| Mutual/ModelGlobal.v | 2327 | 2818 | 1108 | 617 |
| Mutual/ModelRealizedEnv.v | 366 | 123 | 44 | 287 |
| Mutual/ModelRelBlock.v | 2452 | 2503 | 85 | 34 |
| Mutual/ModelBlocks.v | 860 | 917 | 175 | 118 |
| Mutual/ModelGenericBlocks.v | 2202 | 146 | 12 | 2068 |
| **total** | 8207 | 6507 | 1424 | 3124 |

The net change is -1700 lines. Most of the "added" lines in ModelGlobal are the G text moved into `GM`. In the prototype, about 580 lines were not verbatim in any original file.
- S7a commit: +1459 / -3109, including the 53-line prototype.txt.
- S5b commit: +79 / -76.

Per layer (files / lines; run 220 figures in parentheses):
- Core 19 / 12493 (19 / 12493)
- Mutual outside Instance 20 / 17708 (20 / 19408)
- Mutual/Instance 4 / 397 (4 / 397)
- Nested 328 / 160786 (unchanged)
- tests/Nested 46 / 17884 (unchanged)
- root 7 / 1827 (unchanged)

No file outside the five above changed, and no file moved, so there is no file-map.

## Layer checks

- `design/r218/coredep.py.txt`: `core files checked: 19  with Mutual/Nested deps: 0` (`design/r221/coredep.out.txt`).
- `design/r220/mutualdep.py.txt`: `mutual files checked: 20  with Instance/Nested deps: 17` (`design/r221/mutualdep.out.txt`). Same as run 220: no Mutual -> Nested, and 17 files reach GuardInst, SupportedPositivity and SupportedSpec.
- Direct Instance Requires, base -> final:
  - `ModelBlocks` gained `SupportedPositivity`. The generic `GMB.block_ok_of` text from G uses positivity lemmas; it was reachable before through the Include chain.
  - ModelGenericBlocks dropped its `PCUICStructuralGuard`/`PCUICFixShapeInst` Requires, and ModelRealizedEnv dropped `PCUICFixShape`/`PCUICStructuralGuard`. These are PCUIC files, not Instance files.
- What blocks each remaining offender (not forced):
  1. `Mutual/Instance/GuardInst.v` (global `Existing Instances` of the structural guard checker) is Required by `ModelRecursive`, near the bottom of the Include chain, and by `ModelFibreSmall`. Every file above ModelRecursive in the chain (ModelW, ModelRel, ModelFix, ModelFixOk, ModelAbsTyped, ModelFixSol, ModelFixType, ModelGlobal, ModelRelBlock, ModelAxioms, ModelBlocks, ModelRealizedEnv, ModelGenericBlocks, ModelGenvRename, ModelNestedGuardedW) therefore inherits it. In these files the typing judgement `Σ ;;; Γ |- t : T` is elaborated at the global instance. Removing it means making the whole chain `{gc}`-generic (the run-218 Core treatment), which reaches all 20 Mutual files and their Nested clients.
  2. `SupportedSpec` (`supported_decl`, `plain_decl`, `rel_block`, …) appears in the statement of `decl_ok`/`block_ok_of` and of the concrete env induction. It enters through root `ConsistencySpec` (which Exports it). Removing it means parametrising GM's `decl_ok` over a "supported" predicate, plus a ConsistencySpec split.
  3. `SupportedPositivity` (`plain_positivity`, `pos_shape_of_positive`) is used by ModelRecursive, ModelRelBlock and ModelBlocks proofs. It is the same kind of problem as 2.
- S5b removes the guard from the generic development (`GM`, `GMRel`, `GMB`, `GenericSound` take `GS`), but it does not change the file-level count, because of 1.
- `structural_guard_sound` stays in ModelGlobal and not in `Mutual/Instance/`. `fix_blocks` is a semantic statement inside the `ModelGlobal` functor, so an Instance file would need to be a functor in the Include chain. That would not reduce the count either. This is a deviation from the brief.

## Verification

`design/r221/verify.txt` holds both commits. For each:
- `make -j8` 0, `make -f Makefile.rocq -q real-all` 0, `make -j8 tests` 0;
- coverage prints only `unregistered source: tools/benchmarks/cslib-compact-full/RelevanceSketch.v`;
- PA10 is byte-identical to `design/r185/PA10.out.txt`, so no new reference was needed;
- PA of `consistency_no_inductives` is identical to `design/r219/PA-no-inductives.out.txt`; the copy is in `design/r221/PA-no-inductives.out.txt` (stdlib primitives and the `IZFU` interface only);
- coredep 0.

There were no Admitted/admit/Axiom/Parameter/fuel. The protected files (`Nested/ModelNestedEnv.v`, `tests/Nested/ModelNestedEnvTests.v`, `Nested/NestedEnvConsistency.v`) are byte-identical, and so are all other clients. tests-long, tests-extracted and the design r185/r205 drivers needed no change, because no name they use moved.

Final tree long tests: exit 0 (`rm -f tests-long/*.vo; make -j8 long-test-typing long-test-cs`, 2013.2 s wall, load 0.82 -> 1.02); see `design/r221/long-tests.txt`.

## Perf

`design/r221/perf.txt` has 3 interleaved rounds, base snapshot (99f1d78ce) against the worktree. Means in seconds:

| file | base | S7a | base | S5b (final) |
|---|---|---|---|---|
| Core/ModelSound.v | 11.82 | 11.82 | 11.72 | 11.72 (0.0%) |
| Mutual/ModelGlobal.v | 7.48 | 7.30 | 7.05 | 7.23 (+2.6%) |
| Nested/ModelNestedEnv.v | 19.61 | 19.73 | 19.56 | 19.61 (+0.3%) |
| tests/Nested/ModelNestedEnvTests.v | 101.91 | 102.13 | 102.25 | 102.16 (-0.1%) |

Mean load was 2.27 for S7a and 1.06 for S5b. Split parts (prototype, load 2.2-2.6):
- ModelRelBlock +0.3%
- ModelBlocks +1%
- ModelRealizedEnv -8.5%
- ModelGenericBlocks 7.4 -> 3.4 s
- sum of the 5 chain files 30.6 -> 26.5 s

ModelGlobal is within 3%. It now also compiles the generic block development that was in ModelGenericBlocks, and the chain as a whole got faster.

Default build wall: the S7a incremental worktree `make -j8` took 623 s at load 1.9-3.0, rebuilding everything from ModelGlobal up, including Nested. There is no clean base full-build wall: a `make clean` is not allowed, and a duplicate full build at this load would not be comparable.


## Not done, deviations, open questions
- The Mutual -> Instance count is still 17/20; see Layer checks for what blocks each remaining offender. Bringing it to 0 is a `{gc}`-generic rewrite of the whole Mutual Include chain plus a "supported" predicate parameter for `decl_ok`. It is not a local change.
- `structural_guard_sound` lives in ModelGlobal, not `Mutual/Instance/` (deviation; reason under Layer checks).
- `GM.arities_rec_sound*` keep their `fix_blocks` hypothesis as in the original. Only their cofix step uses `GS`.
- `env_model` was kept as a separate record, linked by `env_gm`/`gm_env`, because of the protected file. The brief's sketch had `env_model` as an instance of the generic record by definition.
- Open: making `env_model` a Definition would need one edit in protected `ModelNestedEnv.v` (`constructor` -> `apply Build_env_model`), which is not allowed under this brief.
