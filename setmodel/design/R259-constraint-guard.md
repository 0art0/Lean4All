# Run 259: the constraint guard on block positivity

Status: T0 GO, T1 landed (d444d7a2f), T2 partly landed (the level checks, not
their use in the container checkers), T3 counts unchanged, T4 not attempted.
Tags: [m] measured, [i] inferred, [g] guess.

## Design chosen: (d), a guard family inside `block_lfp`

None of the candidates (a) `genv_of univs decls`, (b) φ as a genv field or
(c) φ supplied where `env_model` has Σ was needed.  `genv_of`, `step_of`,
`block_step`, `ind_of` and `env_model` keep their text, and the protected files
(ModelNestedEnv.v, NestedEnvConsistency.v, ModelNestedEnvTests.v) are unchanged [m].

- `gclosed G` (ModelRecursive): `G : valuation -> Prop` is closed under
  `vagree` and under `subst_instance_valuation u` for every `u`.
- `vfam_le_on G`, `ctor_mono_below_on G B`: the old orderings restricted to
  `G w`.
- `Inductive ctor_mono_on G : SProp := ctor_mono_on_intro B : gclosed G ->
  vfam_inv B -> vfam_le_on G (blockΨ B) B -> ctor_mono_below_on G B -> ctor_mono_on G`.
- `Inductive lfp_wit w : SProp := lfp_wit_intro G : G w -> ctor_mono_on G -> lfp_wit w`.
- `block_lfp w j args x := lfp_wit w ∧ forall G, gclosed G -> G w -> forall R,
  vfam_inv R -> vfam_le_on G (blockΨ R) R -> ctor_mono_below_on G R -> R w j args x`.
- `mono_sat φ w := forall w', (forall s, valuation_mono w' s = valuation_mono w s) -> satisfies w' φ`
  (ModelGlobal).  It is gclosed because `subst_instance_valuation` keeps the
  mono part, and it follows from `wf` (`mono_sat_of_wf`) because the global
  constraints mention only monomorphic levels (`on_global_univs`).
- `GM.block_ok.bo_pos : ctor_mono_on (block_base g kn mdecl) kn mdecl (mono_sat (global_constraints Σr))`.

Why a witness: env_model's `gm_sub`/`gm_noctors`/`gm_rec` use the unfold law
of the fixed point at EVERY valuation (trivial `Sp`), with no constraint
hypothesis.  With the witness the fixed point is empty where the block is not
positive, so unfold (`block_lfp_unfold_any`, `fib_lfp_params_any`) holds
unconditionally.  The closure law holds on G (`block_lfp_closed_on`), and
`fib_lfp_on` needs `G w`; that is the only place a constraint premise appears
(`rec_ind_eq`, supplied from `wf0`/`hv` at its use site) [m].

Locality: `ctor_mono -> ctor_mono_on G` (`ctor_mono_on_of`) and the uses of
`blockΨ` at one valuation need "interp at w depends only on the genv at w".
The tests-only `interp_genv2_at_box` needs `wfm2`; the new
`Mutual/ModelEqAt.v` (`genv_eq_at`, `interp_eq_at(_box)`, `tagree_eq_at`,
`ind_agree_eq_at`) proves it without `wfm` [m].

Plain blocks: every old producer gives `ctor_mono` (all valuations) and
is wrapped with `ctor_mono_on_of _ _ _ _ (mono_sat_closed _)` [m].

## Cost

- One consequence: two R246 guard tests (ModelNestedUniverseGuardTests:
  `actual_nested_lfp_keeps_inhabited_node`,
  `actual_nested_global_keeps_inhabited_node`) now take an `lfp_wit` premise.
  The block there is non-monotone at every valuation, so the new `block_lfp`
  is empty and the unconditional statements are false [m].  This is the
  point of the guard: the lfp of a non-positive block is no longer a
  "least pre-fixed point among bounded families", it is empty.
- `extracted_recursive_lfp` (Pipeline ExtractedFixedPoint) restates the old
  body of `block_lfp`; its body changes to the new shape, and the theorem
  `extracted_recursive_fixed_point` keeps its text.
- Perf (3 interleaved rounds, o=120, load 3.4-8.8; design/r259/perf-T0.txt):
  every target is within 3% except ModelRecursive.  Moving the on-G laws to
  the new `Mutual/ModelLfpOn.v` (between ModelRecursive and ModelW) brings
  ModelRecursive to 4.95 s vs 4.86 s median (+1.9%, 5 rounds,
  perf-ModelRecursive-5rounds.txt) [m].

## T2: level checks through the constraints

`Mutual/ModelSatLvl.v` (functor over ModelContOk, outside the Include chain):
`cstr_dom`, `edomb`, `leqcb`, `lvl_eqcb`, `lvl_leqcb`, with
`lvl_eqcb_spec φ s s0 : lvl_eqcb φ s s0 -> (forall v, satisfies v φ -> lvl v s = lvl v s0) /\ Sort.is_propositional s = Sort.is_propositional s0`,
`lvl_leqcb_spec φ s s0 : lvl_leqcb φ s s0 -> forall v, satisfies v φ -> lvl v s <= lvl v s0`,
`lvl_eqcb_of_eqb`, `lvl_eqb_sym`, `lvl_leqcb_of_eqcb` [m].

NOT wired into `cont_okb`/`reg_okb`/`famc_okb`/`genc_okb`/`contb_atP`/`block_okb`.
What that needs [i]:
1. `cont_ok` fields `co_cc`/`co_small` guarded by `G (sub u v)` (the
   container's level equalities hold only there).
2. ModelNestedGen Section QN: `hacc`/`hfs` guarded by `G w`; `QT_small`,
   `QB_closed`, `QB_below` on G; `qnested_ctor_mono` concluding
   `ctor_mono_on G` (6 test callers in ModelFamTests/ModelBlockGTests pass
   `G := fun _ => True`).
3. ModelNestedAuto field soundness (`ce_oku_small`, `cfb_*`, `cont_*`,
   `block_hacc`, `block_hfs`) under `G w`, and `block_ctor_mono` as
   `ctor_mono_on (mono_sat φ)`.
4. ModelBlocks `nested_shape`: `Box (ctor_mono_on … (mono_sat (global_constraints …)))`
   (it then feeds the new `bo_pos` directly).
5. ModelContAuto registration of multi-level containers with `lvl_leqcb`
   (`σ ≤ n ≤ ℓ` under the guard, R258).
T1 made all five possible: `bo_pos` only asks for positivity on `mono_sat`.
The work was not done in this run (budget), so the measured counts are the
run-258 ones.
