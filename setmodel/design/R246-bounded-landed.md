# R246: bounded families landed; same-level rose bound

Run 246 (2026-12-12), base cfc86a52b. The first attempt (246a) stopped in T1 because three
Pipeline files outside R245's list broke. The coordinator then approved Option 1 (fix the
Pipeline consumers through a general lemma, with at most ~15 Pipeline statement changes).
Run 246b carried it out. Claims are marked [m] measured, [i] inferred, [g] guess.

## T1: R245 redesign (commit 1083aa50d)

The ModelRecursive restatement is exactly R245 §3: `ctor_mono_below`, `ctor_mono` as the SProp
Inductive `ctor_mono_intro B (vfam_inv B) (blockΨ B ⊑ B) (ctor_mono_below B)`, `ctor_mono_all`,
`ctor_mono_of_all`, `block_lfp` with the extra `ctor_mono_below R` premise, and the R245 new
lemmas (`ctor_mono_below_down`, `ctor_mono_below_of_all`, `vfam_full`, `tel_mono_below`,
`ctor_mono_below_of_tel`, `blockΨ_mono_below`, `blockΨ_mono_all`, `block_lfp_below`,
`block_lfp_least_le`). ModelBlockN gains `nest_bridge_below` and `ctor_mono_below_of_postel_n`.

One general lemma was added to connect the bounded and unbounded fixed points. It replaces the
twin that the addendum forbids:

    (* ModelRecursive, Section Block, under hmono : ctor_mono *)
    Lemma block_lfp_least_mono
        (hΨ : forall R S, vfam_inv R -> vfam_inv S -> vfam_le R S -> vfam_le (blockΨ R) (blockΨ S))
        R : vfam_inv R -> vfam_le (blockΨ R) R -> vfam_le block_lfp R.

In words: with a bound, and with blockΨ monotone on invariant families, the bounded `block_lfp`
is below every closed invariant family. So it equals the old unbounded lfp. For plain blocks
the bound comes from `ctor_mono_of_postel` (via `ro_hpos`).

### Changed existing statements (before -> after)

Mutual (semantic Check comparison against base [m]):
- `ctor_mono`: before, a Definition with the all-families statement. After, the Inductive above
  (the old body is now `ctor_mono_all`).
- `block_lfp` (body): gains `-> ctor_mono_below R`.
- `block_lfp_least R`: gains `ctor_mono_below g0 kn mdecl R ->`.
- `blockΨ_mono R R'`: gains `vfam_le R' (block_lfp g0 kn mdecl) ->`.
- `ctor_mono_of_tel`: concluded `ctor_mono`, now concludes `ctor_mono_all`.
- `block_lfp_at` and `block_lfp_T` (Section `At` of ModelBlockLfp): gain the Section premise
  `hpm : ctor_mono_below g0 kn mdecl (fun w => lfp_fam (Ψ w))`. `block_is_lfp_of_step` gains the
  same premise at `block_base g kn mdecl`.
- Text unchanged, meaning changed (R245): `GM.bo_pos`, `block_lfp_closed/unfold`, `fib_lfp*`,
  `Rirr_closed`, `block_lfp_irr`, `fib_lfp_irr`, `block_wf_ind`, `Rgood_closed`, `lfp_in_closed`,
  `ctor_mono_of_postel(_n)`, `rec_block_params`.

Nested/Pipeline (7 statements [m], via a repl Check comparison of every name in these files):
- `ModelNestedInvariantFixedPoint.I.invariant_block_lfp`: gains `ctor_mono g kn md` (Section
  Context `bounded`).
- `ModelNestedExtractedFixedPoint.extracted_recursive_lfp` (Definition body): gains
  `-> ctor_mono_below g0 kn md R` (it mirrors `block_lfp`). `extracted_recursive_fixed_point`
  keeps its text.
- `extracted_predicate_fixed_point g0 good` and `extracted_predicate_global_lookup g0 good`: gain
  `(bounded : ctor_mono g0 kn md)` and `(monotone : forall R S, vfam_inv R -> vfam_inv S ->
  vfam_le R S -> vfam_le (blockΨ g0 kn md R) (blockΨ g0 kn md S))` (at `block_base g0 kn md`
  for the lookup).
- `ModelNestedLawfulSlices`: `completed_uniform_slice_exact`, `completed_uniform_slice_at_prefix`,
  `completed_uniform_predicate_slice_exact` and `completed_uniform_specialization_exact` gain
  `ctor_mono source_base kn md` (Section Context `bounded`). `supported_uniform_specialization_exact`
  is unchanged, because it discharges the premise with the new `supported_container_bounded`.
  `nonrecursive_block_fixed_point` is unchanged; it uses the new `nonrecursive_ctor_mono_all`.

Tests (tests/Nested, none of them protected):
- `ModelNestedSourceTests.rose_global_extracted` and `list_global_extracted`: gain the
  `bounded`/`monotone` premises. For rose, `monotone` is presumably false (R244), so the rose
  lemma is vacuous [i].
- `ModelNestedUniverseGuardTests.actual_nested_lfp_loses_inhabited_node w`: before, it was about
  `block_lfp …`. After, it is `guard_unbounded_lfp w 0 [] guard_inhabited_node -> FalseS`, where
  `guard_unbounded_lfp` is the old unbounded lfp. The old statement is false under the new
  `block_lfp`: `guard_excluding` is not mono-below, and the bounded lfp keeps the node.
  `actual_nested_global_loses_inhabited_node` is removed (it is false now). It is replaced by
  `actual_nested_lfp_keeps_inhabited_node` and `actual_nested_global_keeps_inhabited_node`, which
  need no EM.
- `ModelNestedCompilationTests.repaired_and_old_differ`: its second conjunct now reads
  `Old.guard_unbounded_lfp …`.

No change to: any top-level theories/Nested file, protected files, root theories, tests-long,
or the extraction roots.

## T2: same-level rose (commit 05d6742e3, tests/Mutual/ModelBlockNTests.v, Section RoseSL)

The bound is the accessible least tuple of the rose's own tuple operator, built per valuation `w`
at level `nc w`:

    rs_P w X  := fib (bbnd mdecl (wa w)) (AC.famT X) 0 []
    rs_L w X  := g0.(g_ind) ind_list ul w [rs_P w X]
    rs_Φ w X _ := repl (AC.dpairs (interp_sort w s) (fun A => A ⨯ rs_L w X)) (node of the triple)
    rs_T w    := AC.mu (nc w) (rs_Φ w)            rs_B w _ _ x := x ∈ rs_T w (AC.fcode 0 [])

Proved [m]:
- Accessibility `rs_acc` (from `ci` via `AC.lfpP_acc` and `AC.acc_comp`, `rs_L_acc`).
- `rs_maps`.
- Small fibres `rs_T_small` (from `AC.mu_small_C`).
- Closure of the tuple `rs_T_closed`.
- `rs_B_inv : vfam_inv rs_B`.
- `rs_B_closed : vfam_le (blockΨ g0 kn mdecl rs_B) rs_B`.
- `rs_B_small : rose_small mdecl nc rs_B`.
- Generic helper `rs_mu_ext` (mu is extensional in Φ).

Final theorem:

    Theorem rose_ctor_mono_same (hconcl : cstr_concl kn mdecl 0 cdecl = rose_self kn mdecl) :
      ctor_mono g0 kn mdecl.

`Print Assumptions` shows only the IZFU module parameters and the primitive types [m].
`ctor_mono_below rs_B` comes from `rose_ctor_mono_below` (R245). `rs_wa_mono_ul` and
`rs_wa_mono_wa` discharge `hwa_ul`/`hwa_wa` for a monomorphic block and container instance (`[]`).

Premises that remain (Section hypotheses):
- `ci : forall v, container_inv (nc v) g0 ind_list ul v`: the container's interpretation is an
  accessible nested least tuple. This is NOT discharged for a real list block. It needs list's
  `fib bbnd (block_lfp …)` to equal `AC.Nest Θ_list` (the list instance of `lfp_factors`/`hag`;
  for a plain block, `block_lfp_least_mono` plus `AC.Lp_ind` should give both inclusions [g]).
- `hU : forall w, interp_sort w s ∈ 𝕍 (nc w)`: the field sort is below the container level.
  This holds whenever the rose is well-typed at level nc [i].
- `hg0 : genv_ok g0`.
- `hnc : vagree w w' -> nc w = nc w'`.
- `hwa_nc : nc (wa w) = nc w`, `hwa_s : interp_sort (wa w) s = interp_sort w s`.
- `hwa_ul`, `hwa_wa`: discharged for monomorphic instances.
- Shape: `hbodies`, `hctors`, `hparams : ind_params = []`, `hnpars : ind_npars = 0`,
  `htel : ctel cdecl = rose_ctor_tel …`, `hsortp` (rose not propositional), `hl`.

Not used: `lfp_factors` and `hag` are not needed for `ctor_mono`. The bound is the tuple itself,
not `block_lfp`.

## T3: not attempted

T2 does not fully close, because `ci` for a real list is open. Per the brief, the remaining
`block_ok` fields and the list+rose `env_model` were not attempted.

## Next
1. `container_inv` for a modelled plain container (list). Θ_list, JMaps/JAcc, and the equality
   `fib bbnd (block_lfp list) ≡ AC.Nest Θ_list` for small parameters.
2. Then the rose `block_ok` fields and the `env_model` (T3), with `red_sem` bypassed for the test.
