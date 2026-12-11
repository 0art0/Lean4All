# R243: nested blocks through the existing block record

Run 243 (base 2207a1f24) carries out the three-part change of
`R242-nested-block.md` §4 (approved 2026-12-12). Positivity in the block
record is now SEMANTIC, so `GM.env_model_cons` structurally accepts a nested
block as soon as its `block_ok` is built. No public theorem and no protected
file changed.

## 1. What landed

### T1: the `Block` section of `ModelRecursive.v` takes semantic monotonicity
- New `Definition ctor_mono g0 kn mdecl : SProp` states that constructors grow
  with the family: for all `R R' w j idecl pv iv k bs`,
  `vfam_le R R' -> nth_error ind_bodies j = Some idecl -> #|pv| = ind_npars ->
  tsat (gV R) w (ptel mdecl) junk pv -> ctor_fits (gV R) w … -> ctor_fits (gV R') w …`.
  This is the statement of the old `ctor_fits_vmono`, and that lemma was the
  only user of `hpos`.
- New `Definition tel_mono g0 kn mdecl : SProp` is the telescope form, i.e.
  the conclusion of `postel_sub2` at `gV R ⊆ gV R'`. Its bridge is
  `Lemma ctor_mono_of_tel : tel_mono -> ctor_mono`.
- `ctor_fits_vmono` keeps its exact statement. It now sits in Section
  `PosMono`, with the old `hpos` as the section hypothesis.
- New `Lemma ctor_mono_of_postel g0 kn mdecl hnpars hpos : ctor_mono g0 kn mdecl`.
- The section hypothesis `hpos` (`postel …`) is replaced by
  `hmono : ctor_mono g0 kn mdecl`, in the same position.

### T2: the positivity field of `GM.block_ok` is semantic
- Before: `bo_pos : ∀ j idecl k cdecl, … -> postel kn mdecl j (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl j cdecl)`
- After:  `bo_pos : ctor_mono (block_base g kn mdecl) kn mdecl`
- `block_ok_of` (plain blocks) still works. It uses
  `ctor_mono_of_postel _ kn mdecl (eq_sym (onNpars hoi)) hpos`.
- `block_ok_arities` now gets the field vacuously, because the arities
  declaration has no constructors.
- The semantic form was chosen over `postel_n` for three reasons. It needs no
  move of `postel_n` below `GM.block_ok`. It keeps the accessibility functors
  out of the hot Include chain. It is the smallest diff.
- Removed twins: the record `block_ok_n` and `block_ok_n_of_plain` in
  `ModelBlockN.v`, and the test `plain_is_n`. They were field-for-field copies.

### T3: syntactic uses, classified
Each use either switches to the semantic hypothesis or stays plain:
- **Switched to `hmono`** (they only feed `Block`-section lemmas):
  - `ModelFix.v` Section `BlockWf` (`block_wf_ind`);
  - `ModelRelBlock.v` Section `LfpBound` (`Rgood_closed`, `lfp_in_closed`);
  - `ModelGlobal.v` Section `Rec` (`rec_ind_eq`, `rec_sub`, `rec_ind`, `rec_noctors`), which uses `bo_pos` directly.
- **Kept plain** (syntactic by nature, and only reached under `plain_decl`):
  - `postel_args`, `rec_args_of_positive` and `ro_hpos` (`ModelRelBlock.v`). These do argument-shape analysis for the realized chain `GMRel`. At the one place where they meet the `Block` section, the call is wrapped with `ctor_mono_of_postel`.
  - `recarg_pos_shape`, and the `postel_sub2` transfers gS→gA inside `block_ok_of` (`ModelBlocks.v`). These transfer satisfaction across an agreement off `kn`, which is not monotonicity.
  - `ModelNestedLawfulSlices.v` `supported_container_monotone`, which gets `ctor_mono_of_postel … (ro_hpos …)`.
- The nested IH (`rec_ih_nested`) is not needed for any of these uses.
- The realized chain `GMRel` keeps requiring plain blocks. Making it nested-aware is not needed for T4.

### T4 (partial): semantic positivity of a nested block
In `ModelBlockN.v` (outside the hot chain):
- `Lemma postel_n_sub2`: `postel_sub2` for `postel_n`, under a hypothesis
  `hnest : ∀ T, (∀ bnd, (∀ j, bnd j ∈ 𝕍 n) -> apos n g0 kn bnd T) -> ∀ γ, interp g1 v γ T ⊂ interp g2 v γ T`.
- `Definition nest_bridge n g0 kn mdecl : SProp :=
  ∀ R R' w, vfam_le R R' -> ∀ T, (∀ bnd, (∀ j, bnd j ∈ 𝕍 n) -> apos n g0 kn bnd T) ->
  ∀ γ, interp (gV g0 kn mdecl R) w γ T ⊂ interp (gV g0 kn mdecl R') w γ T`.
- `Lemma ctor_mono_of_postel_n n g0 kn mdecl (hnpars) (hb : nest_bridge n g0 kn mdecl)
  (hpos : ∀ j idecl k cdecl, … -> postel_n kn mdecl j n g0 (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl j cdecl)) :
  ctor_mono g0 kn mdecl`.

In `tests/Mutual/ModelBlockNTests.v`, `rose_ctor_mono s cdecl hbodies hctors htel
hconcl hnpars hb : ctor_mono g0 kn mdecl` is the `bo_pos` field of `rose`
(nested through `list`, no nested-to-mutual encoding). It is built from
`rose_postel_n` and `nest_bridge`.

Status of the premises:

| premise | status |
|---|---|
| `bo_pos` for a nested block | generic, modulo `nest_bridge` |
| `nest_bridge` | **open**. Two obstructions: (i) `apos`/`opT` interpret over `gfam g0 kn bnd` (independent of instance and valuation), while `gV` reads the family at `subst_instance_valuation u v`; (ii) `apos` is at a fixed level `n`, while `bbnd w` uses the `w`-dependent level of the sort. What is needed is an agreement `interp (gV R) w γ T ≡ interp (gfam g0 kn (bbnd w') (R w')) w γ T` for block-occurrences at the abstract instance, plus a tuple encoding of `R w'` with `TSp n` for `n` above `lvl w sort`. |
| `lfp_factors`, `hag` of `block_is_lfp_of_step`; Ψ from `acc_tagsum`/`acc_sigma` | open; NOT needed for `env_model_cons` (only for fixpoints/recursors on the direct route) |
| `lfp_decodes` | open; not needed for `env_model_cons` |
| `container_inv` for a modelled `list` | open (Context premise in the test) |
| `red_sem`, `hnest` of `acc_of_cpa` | open; the test builds `postel_n` directly (`acc_nested1`), not via `acc_of_cpa` |
| other `block_ok` fields of a nested block (`bo_small`, `bo_cidx`, `bo_irr`, …) | open. `block_ok_of` derives them using `plain_decl` in `rel_small_le`/`ro_hX`/`rel_small`, `rel_field_prop`, `recarg_pos_shape`, `ro_sndL` and the gS→gA `postel_sub2` transfers. Each needs a nested version. `bo_recarg` is vacuous for nested fields. |

NOT done: a generic `positivity_sound` for "plain or nested-accessible"
blocks, and an `env_model` of an environment with `list` and `rose`. Both
need the open rows above, and the existing `positivity_sound` /
`comparison_positivity_sound` / `env_model_wf_pos` are unchanged.

## 2. Changed internal statements (before → after)
A semantic `Check` comparison against base (564 names of edited Mutual files)
found 12 changed and 0 missing:
- `blockΨ_mono`, `block_lfp_closed`, `block_lfp_unfold`, `fib_lfp`, `fib_lfp_params`,
  `Rirr_closed`, `block_lfp_irr`, `fib_lfp_irr` (ModelRecursive);
- `block_wf_ind` (ModelFix);
- `Rgood_closed`, `lfp_in_closed` (ModelRelBlock).

In all of these, the hypothesis
`(∀ j idecl k cdecl, nth_error … -> nth_error … -> postel kn mdecl j (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl j cdecl))`
became `ctor_mono g0 kn mdecl`, in the same position.

In addition, `GM.bo_pos` (and the alias `bo_pos`) changed as in T2.

Removed: `block_ok_n`, `block_ok_n_of_plain`, test `plain_is_n`.

## 3. What remains
1. **Nested acceptance from PCUIC `wf_ext`.** To generalise `env_model_wf` beyond
   `only_supported`/plain, one needs to:
   - discharge `nest_bridge` generically (the two obstructions above);
   - derive `postel_n` from `comparison_positive_constructor` via `postel_n_of_cpc`, which needs `red_sem` and B2 `nest_sem`;
   - re-prove the plain-only fields of `block_ok_of` for nested telescopes;
   - weaken `plain_decl` in `env_model_wf_pos` to "plain or nested-accessible". Recursive nested fields are already `supported_decl` via `rel_block`.
2. **Public theorems of `NestedEnvConsistency.v` on the direct route.** These need (1) for every
   nested environment the encoding currently handles, and the realized chain
   (`GMRel`, `ro_hpos`) made nested-aware, or the direct route made to bypass it.
3. **The `typing` inductive.**
   - Nesting through `list`: `postel_n` covers it, modulo `nest_bridge` and `container_inv`.
   - Through `All`, `prod`, `sigT`: the same `apos` closure (`acc_sigma`, `acc_prod`) applies, but there are no instances or tests.
   - Mutual with nesting: `postel_n`/`ctor_mono` are per block, so it is covered in principle.
   - Parameters instantiated with the block itself (`All (typing Σ Γ) …`): `container_inv` must hold at the block-applied instance. Not covered.
   - Indices: `ctor_mono` handles indices (via `ctor_fits`), but `rose_ctor_mono` is index-free. Not covered.
