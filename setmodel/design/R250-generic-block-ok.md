# R250: one generic `block_ok_of` for plain and nested blocks

Run 250, 2026-12-12. Base cad246fe6 (run 249). Branch setmodel-m6.
Tags: [m] measured, [i] inferred, [g] guess.

## Summary

`GMB.block_ok_of` (theories/Mutual/ModelBlocks.v) now accepts either a plain block or a relevant
block described by semantic data. The hypothesis that was `plain_decl` is now `shape_decl`. A plain
block gets it from `GMB.shape_of_plain`. A nested block gets it from the `ModelNestedMono`/
`ModelNestedGen` results (`nested_ctor_mono`/`qnested_ctor_mono`, `nested_lfp_small`/
`qnested_lfp_small`) plus two computed checks. The plain chain was generalised in place: there is no
second copy of `rel_small`/`ro_sndL`/`rel_field_prop`. As a test, `rose` (nested through `list`) is
proved `GM.block_ok` by `GMB.block_ok_of`.

## The idea

The realized chain needed `plain_positivity` (through `rec_args_strong`) for four things only:

1. `ctor_mono` (bo_pos, and `fib_lfp_irr` in bo_var);
2. the fixed point's smallness (`ro_hX`, and through it `ro_sndL`, `rel_small_le`, `rel_field_prop`);
3. reading the constructor telescopes alike in `gV g0 R` and `GM.gAr g R` (`tagreeA`), plus the
   matching transfer of `tsat` and of the conclusion indices (`postel_sub2`) in hsingle/bo_cidx;
4. `bo_recarg`.

For (3), it is enough that kn never occurs as a constant, constructor, case or projection, whatever
the shape of its `tInd` occurrences: `gV g0 R` and `gAr R` differ only on kn's constructors and
branches. The block's `g_ind` agrees everywhere (ro_hag'). That is the computable check
`ctor_kfree` (wfm2 with Pi = true and P = `kfree_name kn`). (1) and (2) are what the nested classes
already prove semantically. (4) is computed: for a field concluding in a container, `bo_recarg` is
vacuous.

## What landed

Commits (author tabareau, no trailer):
- 8bb86b214 (T0 prototype landed as T1+T2): ModelRelBlock.v, ModelBlocks.v, ModelGenericBlocks.v (+256/-73).
- 60bb1ff7d (T3): ModelBlockN.v, ModelNestedGen.v, ModelNestedMono.v, tests/Mutual/ModelBlockNTests.v.
- T4: this note, the handoff block. README counts are unchanged (no file added or removed).

T0: the prototype (out of tree, scratchpad) was about 430 changed lines over 7 files. It needed no public statement or PA change, no protected file edit and no top-level theories/Nested edit. Perf is in the Verification section. Verdict: GO.

### ModelRelBlock.v (GMRel, Section RelOk)

- New (top level, before `GMRel`):
  - `tagreeA_sym`;
  - `kfree_name kn := fun c => negb (kn == c)`;
  - `tkfree kn k T` (each declaration's body or type satisfies `wfm2 (fun _ _ => true) (kfree_name kn)` at its depth);
  - `tkfree_app_inv`;
  - `ctor_kfree kn mdecl i cdecl := tkfree kn 0 (ptel mdecl ++ ctel cdecl) && wfm2 (fun _ _ => true) (kfree_name kn) #|ptel mdecl ++ ctel cdecl| (cstr_concl kn mdecl i cdecl)`;
  - `tagreeA_kfree : genv_agree2 (fun _ _ => true) (kfree_name kn) g1 g2 -> tkfree kn k T -> tagreeA g1 v g2 v T`;
  - `ctor_kfree_transfer`: the `postel_sub2` conclusion (tsat transfer and conclusion-index equality) from `ctor_kfree`.
- `Context (hpp : plain_positivity kn mdecl)` now lives in a nested `Section Plain`. It covers `ro_hpos` .. `ro_hX`, the moved `ro_hag'`, and a new
  `ro_agree R i idecl k cdecl v : nth.. -> nth.. -> tagreeA (gV g0 kn mdecl R) v (GM.gAr g kn mdecl R) v (ctel cdecl)`
  (the `tagreeA_rec` step that `rel_small_le`/`rel_field_prop` used to do inline).
- After `End Plain`, two section hypotheses replace `hpp` for the remaining lemmas:
  - `hX`: the statement of `ro_hX`;
  - `hagF`: the statement of `ro_agree` for every R.
  `ro_hX_le`, `ro_sndL`, `rel_small_le`, `rel_small` and `rel_field_prop` now take `hX` (and `hagF`) instead of `hud hrel hpp` (statements below).
- The top-level `ro_hpos` and `ro_hX` (genv_of, used by Nested) are unchanged.

### ModelBlocks.v

- New top-level `recarg_ok kn mdecl : Prop` (the body of `bo_recarg`, verbatim).
- New in `GMB`:

```coq
Definition nested_shape {cf : checker_flags} univs retro kn mdecl (rest : global_declarations) : Prop :=
  rel_block kn mdecl /\
  Box (ctor_mono (block_base g kn mdecl) kn mdecl) /\
  Box (forall u v j idecl args,
    consistent_instance_ext (Σa, mdecl.(ind_universes)) mdecl.(ind_universes) u ->
    satisfies v (global_ext_constraints (Σa, mdecl.(ind_universes))) ->
    nth_error mdecl.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
    pars_fit (GM.gAr g kn mdecl (block_lfp (block_base g kn mdecl) kn mdecl)) mdecl
      (subst_instance_valuation u v) args ->
    fib (bbnd mdecl (subst_instance_valuation u v))
      (block_lfp (block_base g kn mdecl) kn mdecl (subst_instance_valuation u v)) j args ∈
      𝕍 (lvl (subst_instance_valuation u v) idecl.(ind_sort))) /\
  (forall i idecl k cdecl, nth_error mdecl.(ind_bodies) i = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> ctor_kfree kn mdecl i cdecl) /\
  recarg_ok kn mdecl.
(* Σa abbreviates mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro *)
Definition shape_decl {cf : checker_flags} univs retro kn mdecl rest : Prop :=
  (plain_positivity kn mdecl \/ nested_shape univs retro kn mdecl rest) /\ sprop_elim_proofs mdecl.
Lemma shape_of_plain {cf : checker_flags} univs retro kn mdecl rest :
  plain_decl kn mdecl -> shape_decl univs retro kn mdecl rest.
```

- `GMB.block_ok_of`: `plain_decl kn mdecl ->` became `shape_decl univs retro kn mdecl rest ->`.
  - The proof's `hpos` assert became one `hfacts` assert: ctor_mono; hX and hagF under `rel_block`; the tsat/index transfer; and recarg.
  - The plain branch reuses the old proofs verbatim, and the nested branch uses `tagreeA_kfree`/`ctor_kfree_transfer`.
  - The rest of the proof only changed where a fact is fetched.
- The top-level `block_ok_of` (genv_of), `G.block_ok_of` (ModelGenericBlocks) and `comparison_positivity_sound` keep their statements. Each proof now passes `GMB.shape_of_plain …` (one line).

### Nested chain (off the hot path)

- `ModelBlockN` now includes `ModelBlocks` instead of `ModelGlobal`, so the nested classes and the tests can call `GMB.block_ok_of`.
  - `ModelNestedGen`'s `QT` was renamed `QNT` to avoid a clash with ModelRelBlock's `QT`. Its lemmas `QT_*` keep their names.
  - The hot chain does not include ModelBlockN (only the two Mutual tests include ModelNestedGen) [m: grep].
- `ModelNestedMono.NB_small` and `nested_lfp_small` gained an `args` argument: the proof never used `[]`. The old callers pass `[]`.

### T3: rose through the generic lemma

`tests/Mutual/ModelBlockNTests.v`:
- `rose_kfree` (vm_compute);
- `rose_recarg : recarg_ok rose_kn rose_mdecl`;
- `rose_shape : GMB.nested_shape (g:=rose_g) r_univs Retroknowledge.empty rose_kn rose_mdecl [(list_kn, InductiveDecl list_mdecl)]`, built from `rose_hmono` and `nested_lfp_small … v 0 args`;
- `rose_block_ok_generic : wf rose_Σr -> on_inductive (lift_typing typing) (rose_Σr, Monomorphic_ctx) rose_kn rose_mdecl -> GM.block_ok rose_Σr rose_g rose_kn rose_mdecl`.

The unconditional `rose_block_ok`/`list_block_ok`/`list_rose_env_model` stay (deviation). `GMB.block_ok_of` needs `wf` of the rest and an `on_inductive` derivation of the block. The tests have neither for `list`/`rose`: no `on_inductive` derivation exists in the tree for any genuinely nested block, and `PositivityShape` has no instance. So the hand proofs are not instances of the generic lemma until such derivations exist.

## Changed existing statements (before -> after)

The statement script (vs cad246fe6) reports, after T3: 7 files edited, 10 changed, 2 missing. All are internal to theories/Mutual.

- `GMB.block_ok_of` (ModelBlocks): hypothesis `plain_decl kn mdecl ->` became `shape_decl univs retro kn mdecl rest ->`. Nothing else changed. The second, top-level `block_ok_of` reported on the same line is unchanged.
- `ModelNestedGen.QT` was renamed `QNT` (reported "missing"). `QT_small`, `QT_closed`, `QT_eq`, `QT_vagree`, `QT_wa`, `QB_h1` and `QB_h2` are reported changed only because their statements mention `QT`, which became `QNT`.
- `ModelNestedMono.NB_small w j` became `NB_small w j args`, and `nested_lfp_small w j` (at `[]`) became `nested_lfp_small w j args`.
- `ModelBlockN`: `Include ModelGlobal.ModelGlobal Z C` became `Include ModelBlocks.ModelBlocks Z C` (reported "missing"). ModelBlocks includes ModelGlobal, so this is a superset.
- Section-context changes in `GMRel.RelOk` that the script does not see (it only compares declaration text). The arguments of these lemmas changed:
  - `ro_hX_le`: before `… wfr hfresh IH hud hoi hrel hma hpp R hRl …`, after `… wfr hfresh IH hoi hX R hRl …`;
  - `ro_sndL`: before `… wfr hfresh IH hud hoi hrel hma hpp`, after `… wfr hfresh IH hma hX`;
  - `rel_small_le`, `rel_small`, `rel_field_prop`: before `… hud hoi hrel hma hpp …`, after `… hoi hma hX hagF …`. Their conclusions are unchanged.
  - `hX` has the type of `ro_hX`'s conclusion, quantified over `u v j idecl args`. `hagF : forall R i idecl k cdecl v, nth_error mdecl.(ind_bodies) i = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl -> tagreeA (gV g0 kn mdecl R) v (GM.gAr g kn mdecl R) v (ctel cdecl)`.
  - `GMRel.ro_hpos`, `GMRel.ro_hX` and the top-level `ro_hpos`/`ro_hX` are unchanged. Their only caller was ModelBlocks [m: grep].
- Unchanged statements: top-level `block_ok_of`, `G.block_ok_of`, `comparison_positivity_sound`, `positivity_sound`, `env_model_wf_pos`, all public theorems, `model_sound_rec`, `consistency_no_inductives`.

## Not done / remaining gap

- `positivity_sound`, `comparison_positivity_sound` and `env_model_wf_pos` keep `plain_decl`.
  - An env-level nested version needs, per block, `nested_shape` at the model `g` of its rest, so the env predicate would be model-dependent.
  - It is not blocked by `red_sem`/`hnest`, but the hX field is stated over `g`, which `only_supported` cannot mention. [g] 150-300 lines with a new env predicate; a decision is needed on whether `only_supported` may take a semantic component.
- A bridge `qnested_shape` from the QN section data (ModelNestedGen) to `nested_shape` was not written. The rose test does this by hand in about 10 lines; for a family `container_inv_gen` the same pattern applies, and ModelRelBlock/ModelBlocks need no edit [i].
- To accept `typing` via the direct route:
  - (a) `typing`'s `ctor_kfree` holds [g: its fields mention no constructor/case of `typing`; `option_default` in `lift_typing` is a `tCase` on `option`, not on `typing`];
  - (b) `ctor_mono` and smallness for `typing` need the family `container_inv_gen` for O2, O4, O6-O10 (R249; [g] 800-1,200 lines);
  - (c) `recarg_ok` is computable;
  - (d) `typing` is not `rel_block`-shaped if any later argument depends on a recursive one [g: in `type_App`/`type_Case`, the indices mention earlier term arguments, not typing derivations, so `rec_args_ok` should hold];
  - (e) an `on_inductive` derivation for the nested block (from the checker, as in ModelNestedCompilationTests) and `env_model` of the rest.

## Verification

[m] after each commit (T1+T2 at 18:17, load 0.8-1.9; T3 at 18:35, load 1.1-1.8):
- `make -j8` 0, `make -f Makefile.rocq -q real-all` 0, `make -j8 tests` 0.
- `check-build-coverage.py` lists no setmodel file (only the base-level pipeline/LN*, RecentIntern* entries).
- PA10 and PANI identical to design/r185 and design/r219.
- coredep 18/0, mutualdep 32/0, pipelinedep 75/218/0.
- Root Consistency Check+PA identical (1878 lines).

Perf [m] (o=120, user-time median, interleaved base/new; prototype tree = landed tree):
- 3 rounds, load 1.05-2.91:
  - ModelGlobal +0.9%, ModelNestedEnv +0.5%, ModelNestedEnvTests -0.3%, NestedEnvConsistency +0.6%;
  - KbxNp -0.3%, BornSelf +0.4%, BornFold -0.3%, BornFoldK +0.2%, BornEnv -1.5%;
  - ModelGenericBlocks +0.8%, ModelBlockN +1.5%, ModelNestedGen +0.6%, ModelBlockGTests +3.3%;
  - ModelBlockNTests +4.0% (new content: rose_block_ok_generic).
- The first prototype had ModelBlocks at +3.3%. After two dead `hagS` asserts were removed and `ro_hag'` reused, a 5-round re-time (load 0.65-1.27) gave ModelBlocks 5.17 -> 5.22 s (+1.0%) and ModelRelBlock 6.38 -> 6.35 s (-0.5%).
- Native: not rerun. The extraction closure is unchanged [i]: only Mutual proofs and tests changed, and no checker boolean or extracted definition changed.

Long tests [m] (once, after T3): `rm -f tests-long/*.vo; make -j8 long-test-typing long-test-cs` exit 0 (about 32 min, 18:38-19:11).
