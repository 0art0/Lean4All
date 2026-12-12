# R244: a nested block in the environment model — obstruction found

Run 244 (base f91fc5eca) was asked to finish run 243 T4: an `env_model` of an
environment holding `list` and `rose` (rose through list), with no
nested-to-mutual encoding and no undischarged premise. **It cannot be done
under the current block interpretation.** The positivity field `GM.bo_pos`
(`ctor_mono`) and its bridge premise `nest_bridge` quantify over ALL
families `R ⊑ R'`. For a container that checks its parameter level, they are
false. This run proves that obstruction and stops T1–T3. Changing the
quantification is a design change in `ModelRecursive`/`ModelGlobal` (the
hot chain), so the user has to decide. No public theorem, protected file or
existing statement changed.

## 1. The obstruction (T1)

At the full family `R1 := fun _ _ _ _ => TrueS`, the fibre of a
non-propositional body `j` is the whole bound
`bbnd w j = 𝕍 (lvl w (ind_sort idecl))`.

A container in the model has values only at parameters of its own level `m`:
- `list : Type@{l} -> Type@{l}` is modelled as a recursive block;
- every element of its fibres satisfies the parameter telescope
  (`ModelBlockN.rec_block_params`, i.e. `fib_lfp_params`);
- so `list P` is empty unless `P ∈ 𝕍 m`.

For the real `rose A : Type@{l}`, `lvl w s ≥ m` holds at every valuation.
Then:
- `𝕍 (lvl w s) ∉ 𝕍 m` (Russell's paradox; IZFU has no foundation axiom);
- `list (fibre at R1) = ∅`;
- but `list (fibre at R0 = ∅) ∋ nil`.

So `interp (gV R) w γ (list rose)` is not monotone in `R`. The two
obstructions R243 reported (gfam vs gV instance/valuation, and fixed `n` vs
`w`-dependent level) are real, but they are not the cause: no restatement of
`apos`/`opT` can rescue `nest_bridge`, because its conclusion is already
false.

The same argument applies to `ctor_mono` itself for the rose constructor.
Its last field is `ts : list (rose A)`, and `ctor_fits` at `R1` needs
`ts ∈ list(𝕍 (lvl w s)) = ∅`. This is **inferred**, not formalised. The
formal statement is about `nest_bridge`, the premise `rose_ctor_mono`
consumes.

Formal content:
- `ModelBlockN.v` (outside the hot chain, appended):
  - `univ_sub_le a b : b <= a -> 𝕍 b ⊂ 𝕍 a`
  - `univ_not_in_le a b X : b <= a -> 𝕍 a ⊂ X -> X ∈ 𝕍 b -> FalseS`
  - `checked_container_not_mono g0 ind u w idx m P0 P1 y (hpar : ∀ P z, z ∈ g_ind g0 ind u w (P :: idx) -> P ∈ 𝕍 m) (hy : y ∈ g_ind g0 ind u w (P0 :: idx)) (hbig : P1 ∈ 𝕍 m -> FalseS) : g_ind … (P0 :: idx) ⊂ g_ind … (P1 :: idx) -> FalseS`
  - `rec_block_params g kn mdecl ind u w args y idecl hg hnpars hpar hmono : block_noocc kn mdecl = false -> inductive_mind ind = kn -> nth_error (ind_bodies mdecl) (inductive_ind ind) = Some idecl -> y ∈ g_ind (block_step g kn mdecl) ind u w args -> tsat (gV (block_base g kn mdecl) kn mdecl (block_lfp …)) (subst_instance_valuation u w) (ptel mdecl) junk (firstn (ind_npars mdecl) args)`.
    This says a modelled recursive block checks its parameters, which is what gives `hpar` for a modelled `list`.
- `tests/Mutual/ModelBlockNTests.v`:
  - `rose_nest_bridge_false w m y hbodies hsort hlvl hpar hnil : nest_bridge n g0 kn mdecl -> FalseS`.
  - It takes the Section premises (`ci : ∀ v, container_inv …`, …).
  - It also takes:
    - `hsort : is_propositional (ind_sort idecl) = false`;
    - `hlvl : m <= lvl (subst_instance_valuation (abstract_ind_instance mdecl) w) (ind_sort idecl)`;
    - `hpar` (the container checks level `m`);
    - `hnil` (the container is inhabited at an empty parameter).

## 2. Status of T2–T4

- **T2** (other `block_ok` fields, `block_ok_of` for "plain or nested-accessible") and
  **T3** (`positivity_sound` variant, `env_model` of list+rose): NOT started.
  Both need `bo_pos` for rose, which is unsatisfiable under the current
  `ctor_mono` (§1). Note also that `bo_small` for a nested block cannot reuse
  the `ModelRelBlock` walk (rel_small*, kinds/kPaths), which is tree-specific.
  It would have to come from `AC.mu_small_C`/`lfpP_acc` through
  `ModelBlockLfp.block_is_lfp_of_step`, whose premises `lfp_factors`/`hag` are
  open.
- **`container_inv` for a modelled plain block:** NOT done. It is an
  equality `g_ind ind u v (P :: idx) ≡ AC.Nest n Θ (fun _ => P) (code idx)`
  for `P ∈ 𝕍 n`. For a block in the model this is
  `block_is_lfp_of_step` (`lfp_factors`, `hag`) at one parameter, plus the
  level fact that `n` is the container's own level.
- **T4 `red_sem`:** cannot be discharged generically.
  - The relation is the abstract class `PositivityReduction`. Only the instance
    `pcuic_positivity_reduction` (PCUICPositivityReduction.v: beta, zeta, delta,
    iota, proj, fix/cofix unfolding, head congruences, all UNTYPED) is
    concrete.
  - The model's soundness of conversion (`Core/ModelSound.v`,
    `typing_convSpec0_ind`) is typed. Untyped beta is not sound in the set model,
    since `interp (tApp (tLambda A b) a)` applies a graph over `interp A`, and
    `a ∉ interp A` breaks it.
  - Missing Core lemma: `interp_positivity_step : genv_ok g -> (g models the
    constants of Σ) -> positivity_step Σ Γ t u -> (t typed, or its head redex
    typed, in Σ/Γ) -> ∀ v γ, interp g v γ u ≡ interp g v γ t`, at genvs
    `gfam g0 kn bnd F` that are not models of `Σ` at `kn`. Equivalently, typed
    positivity reduction plus typed conversion soundness at such genvs.
  - The PCUIC doc of the relation says it drops the instance agreements that
    make reducts typable, so subject reduction for `positivity_step` does not
    hold as is.
  - Estimate: 1,500–3,000 lines (beta/zeta/delta/proj routine given
    typing; iota against the block's `g_branch`; fix/cofix unfolding needs
    the guard-based fixpoint interpretation of ModelFix* to commute with
    unfolding at non-model genvs).
- **T4 `hnest`:** needs `nest_sem` at every `cpa_nested` derivation. This is
  the semantic counterpart of the abstract-marker check
  (`comparison_abstract_nested_constructor` +
  `comparison_positive_container` over the instantiated container
  constructors). It needs (i) `container_inv` for every modelled container
  (above), (ii) soundness of instantiating the marker by the actual
  parameters (substitution into the container constructors, 300–600
  lines), and (iii) `red_sem` for the `cpc_reduction` steps.

## 3. What a fix needs (decision for the user)

`ctor_mono` must only quantify over families that keep fibres small, e.g.:
- (a) **bounded families**: `ctor_mono` over `R ⊑ R' ⊑ B` with `B w j` a small
  bound (for example `blockΨ`-closure, or the accessible least tuple
  `AC.T`). `block_lfp` becomes the intersection of post-fixpoints `⊑ B`, and
  Knaster–Tarski needs `blockΨ R ⊑ B` for `R ⊑ B`. This changes
  `block_lfp`, `blockΨ_mono`, `block_lfp_closed`/`unfold`, `fib_lfp*` and
  `GM.bo_pos` (ModelRecursive, ModelGlobal; hot chain, perf must be
  re-measured). Estimate: 800–1,500 lines of adaptation.
- (b) **smaller bound**: replace `bbnd w j = 𝕍 (lvl w s)` by a bound that is
  itself in the container's level. This is not possible in general, since the
  block's universe is the natural bound.
- (c) **constraint-respecting valuations only**: also needed, because at
  valuations not satisfying the block's universe constraints the container
  level can be below the block's (`container_inv`/`AccR` at fixed `n`). The
  `Sp`/`satisfies` predicate already guards `bo_small`; `ctor_mono` would
  need the same guard.

With (a)+(c), `nest_bridge` restricted to bounded families becomes the
R243 agreement `interp (gV R) w γ T ≡ interp (gfam g0 kn (bbnd w') (R w')) w γ T`
(abstract-instance occurrences), plus `AccR_mono` at
`n := container level`. This is provable from the existing `apos` once `apos`
quantifies over the level (or `n` is fixed to the container level ≥ block
level under the constraints).

## 4. Before NestedEnvConsistency / `typing` on the direct route
Everything in R243 §3, plus (first) the redesign of §3 above. For `typing`
specifically:
- mutual: per block, covered by `postel_n` in principle;
- indices: `rose_ctor_mono` is index-free, not covered;
- nesting through `All_local_env`/`All`/`prod`/`sigT`/`list`: each container
  needs `container_inv` (B1). Parameters instantiated by the block itself
  (`All (typing Σ Γ) …`) need it at the block-applied instance;
- nesting under Π (e.g. `∀ x, list (T x)`): `acc_pi` exists in Core, but there is
  no `apos` case for a nested occurrence under a product beyond
  `acc_prod_noocc`.
