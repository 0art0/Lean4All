# Run 237: the joint recursor on the model side (G2, G1, group backward theorem) and what the checker still needs

Tags: [M] measured, [I] inferred from source, [G] guessed/estimated.

All model content of this run is in the new file
`theories/Nested/Pipeline/ModelNestedBornGroupBwd.v` (functor
`ModelNestedBornGroupBwd`, which Includes `ModelNestedBornJoint`). No existing
statement changed [M, scripted comparison against f919f1533]. No checker
definition and no gate/cert boolean changed [M, the only changed files are the new file,
`_RocqProject.in` and docs].

## What landed

- **G2 (original-node bridge).**
  - `born_orig_cstep`, `born_orig_step`, `born_orig_iblock`, and the group corollary `born_group_orig_step`.
  - What it says: membership in `g_ind (mkInd kn b) u v (Bs ++ Is)` of an original node (b < nb) gives one `iblock_operator` step at the original's own copy data. The copy data is `copies = seq 0 nb`, `m = 0`, `cs = []`, `selc = selt = xpredT`.
  - The sub-points of that step satisfy `orig_mem`, i.e. membership in the original node again.
  - The bridge is generic in the group. It goes through the alias (part 1 of `born_group_field`), `timg_elim_sep`, one unfolding of the lfp, a one-step operator transport `tstep` (gt → g), and `bkey_joint_step`.
  - Hypotheses taken at the use site:
    - `caps0` (originals have no captures);
    - `tstep`;
    - `hfrec`;
    - `corr`, the original block's own `bblocks_corr` at g;
    - `tintro`.
- **G1 (cross-step agreement).**
  - `gkey_names`, `gkey_args`, `group_kcont_agree`, `group_real_T`.
  - The maps are ρ (key map; `None` = the key's container is the group's original type), π (target-body map), β (C parameters) and σ (G-key arguments).
  - `gkey_names` is purely syntactic: names, instances, and copy tables up to π.
  - `gkey_args` is semantic: `KfT k cs ≡ bgr_Kf G v uG (β k cs) k' (σ k cs)` plus `bgr_adm`.
  - Conclusions:
    - `kcont_T k cs b Is ≡ kcont_G (ρ k) (σ k cs) b Is` at `Bs := β k cs`;
    - `tau_img gt_G … (β k cs) (π k j) (σ k cs ++ Is) ≡ kcont_T k cs b Is`.
  - π was added in a follow-up commit (63e82f639). Typing key 25's copy points to `target.25`, while convSpec0 key 2's copy points to `target.2` (r235 pairs.txt). So the first version's `copiesT k = bgr_copies G k'` was the wrong shape.
- **Four-case link.**
  - `blink_group` and `blink_rg := blink_r ∨ blink_group`.
  - `blink_group` is the group arm: both keys are in the group S, the target is a copy of an S key, and there is no rank condition.
  - `born_blocks_corr_rg`.
  - Lemmas:
    - `blink_r_rg` and `born_blocks_corr_r_rg` (old ⇒ new);
    - `bblocks_corr_frec_mono` (+ fields/ctors), needed for the old ⇒ new lemma;
    - `group_real_S`, `blink_rg_r` and `born_blocks_corr_rg_r` (new ⇒ old, given the S realization).
- **Group backward theorem.**
  - `born_copy_bwd_rg` and `born_copy_realization_rg` (over `born_blocks_corr_rg`, given `group_real_S`).
  - `tau_rel_sim` and `tau_img_sim`: a generic τ-to-τ simulation induction under an index relation Θ.
  - `group_real_S_of_G`: discharges `group_real_S` from G via G1, given `names`, `args`, `sel` and `himg`.

### Deviation: route of the group backward theorem
The brief prescribed `group_joint_rec` with `bkey_bwd_step_jlinks` as the per-key step. That route needs an index-level, three-way field correspondence between:
- a container field of T's S key,
- the C target field of G's step,
- the T target field.

The run-236 record stores no per-key `bblocks_corr` for G. G's correspondence is proved at G's snapshot `gt_C` and is frozen there. The set equalities `kcont_T ≡ timg_C` do not fix node indices, and in particular do not fix them for the original-type key (19).

Instead, the theorem reduces to the unchanged `born_copy_bwd_r`:
- A group link is turned into a τ-image link (`blink_r` arm 2) once the group's realization `group_real_S` is known.
- `group_real_S` comes from G (`group_real_S_of_G`) through G1 and a τ-image agreement `himg` between T's τ and G's τ.
- `himg` is the content of `tau_img_sim` under a step-simulation hypothesis.

The honest status:
- **The cycle is moved into `himg`/`tau_sim_step`. It is not closed** [I].
- `group_joint_rec` and `bkey_bwd_step_jlinks` are not used.

### Decision: per-key `bblocks_corr` / `frec_img` stay outside the record
They are hypotheses at the use site (`corr` in `born_orig_*`, `born_blocks_corr_rg` in the theorem). Reasons:
- Adding fields to `born_group` changes an existing statement, namely the record type and its constructor.
- The fold theorems that build `born_groups` (`born_step_modelg`) would then have to produce them. That is a change to a run-236 statement.
- G's own correspondence is about `gt_C`, while the use site needs it at T's g. Storing it would not remove the transport.

## The remaining model obligation (main open item) [I]
`gkey_args` and `himg` are not independent of each other. On the measured pair, T's key arguments mention T's own targets: T26 arg0 = `target.24[…]`, arg1 = `target.26[…]`, versus CS4's `target.1`/`target.3` [M, r235 pairs.txt]. So `KfT k cs ≡ bgr_Kf …` holds only if `timg_T (π-related) ≡ timg_G`, which is `himg` itself.

Closing it needs ONE simulation induction over T's τ, run jointly with the container inclusion. Concretely:
1. Prove `tau_sim_step` for Θ := {(π k j, σ k cs ++ Is) ↔ (j, cs ++ Is)}, by unfolding T's τ operator.
2. Each field is then of one of two kinds:
   - a field that is a syntactic instance (β, σ, a variable permutation) of G's field, discharged by an interp-instantiation lemma;
   - a field that is a target reference, discharged by the induction hypothesis (`sim_target`).
3. Run the same induction in the converse direction (`tau_img_sim` with roles swapped) for ≡.

Size estimate [G]: 600–1,200 lines. The interp-under-instantiation lemma for β/σ with a permuted capture telescope (8 vs 7 variables: one convSpec0 variable is the parameter instantiated by a λ) is the bulk of it.

## Checker-side changes still needed for {19,26,25,24} (not implemented; none approved)
1. **Syntactic resolver for ρ/π/β/σ** (new file next to `NestedMvpBornRank.v`).
   - For each T key, find the earlier step and the key k' whose head and arity match (r235: 23→0, 24→1, 25→2, 26→4, 19→original).
   - Check that each argument is either an instance of G's argument (a variable permutation plus parameter instantiation) or a target reference that maps under π.
   - Emit Θ.
   - Boolean affected: a NEW boolean, conjoined into cert 21 (`born_keys_okb` via `born_lokt`'s fallback). It would justify `names`, `args` (up to the simulation), `sel`, and the Θ instance data of the simulation step.
   - Estimate: 300–600 lines plus the soundness lemma (the simulation of the section above) [G].
2. **The rank check must accept a group link.**
   - Cert 21: `born_lokt` (ModelNestedBornDen.v:1083) gets a third disjunct, "both keys in S and the resolver accepted". `born_lokt_sound` then proves `blink_rg` instead of `blink_r`. That is a statement change of `born_lokt_sound`, or a new `born_lokt_g_sound` plus a new cert boolean.
   - Gate 33: `mvp_brank_okb` (NestedMvpBornRank.v:126), used only as the last conjunct of `mvp_kkbx_born_xokb` (ModelNestedKKBornFoldIx.v:330). It has no theorem consumer (R233). Exempt links inside one SCC that the resolver accepts. This is a boolean change of gate 33.
   - Estimate: 50–150 lines [G].
   - Downstream: `born_fam_realization_kb` would consume `born_copy_realization_rg` instead of `_r`. That is a statement change in BornDen/BornCorrR, so it needs a new parallel theorem.
3. **The 19→26 key-resolution miss** (R233: bixn finds a `prod[conv_ctx_inst…]` key that `born_bky_k` does not match).
   - Not root-caused.
   - It must be fixed in `born_bky_k` (or by the resolver of item 1) before cert 21 can accept 19→26 even with a group link. This is a change to cert 21.
   - Estimate: 50–150 lines [G].
4. **Native driver.** Items 1–3 change booleans in the extraction closure. The r231 build and the gate/cert counts {7,12,15,25} / {} must be re-measured.

## Not done
- No Rocq instantiation of ρ/π/β/σ for the measured step. It was judged not cheap: the key arguments are only available as dumps, and producing the Rocq terms needs the driver.
- A paper check against r235 pairs.txt gives these shapes:
  - heads and arities match;
  - instance arguments differ by a capture permutation and the convSpec0 parameter instantiation, which is the shape of β/σ;
  - target references differ by π.
- So `gkey_names` is the right shape. `gkey_args` is the right shape only together with the simulation above [I].
