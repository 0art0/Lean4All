# Run 234: joint recursor through the born fold — go/no-go prototype on the real records

Base 5e7ef0e00. **Bounded prototype only.** No theory, test or tool file was changed, and nothing was registered.

Archives in `design/r234/`:
- `R234JointRec.v.txt` (341 lines): one module `R234JointRec (Z:IZFU)(C:ChoiceOp Z)` that includes the real `ModelNestedBornRealBwd` chain. It states everything over the real `tau_operator`/`tau_rel`/`tau_img`, `iblock_fields`/`iblock_operator`/`iblock_original`, `TauCopy.bblocks_corr` and `tau_ind`.
- `build.sh.txt`: compiles it out of tree in about 6.7 s at load 4.4–6. It greps and finds no Admitted, admit, Axiom or Parameter.

Tags: [M] compiled, [I] inferred from the source, [G] guess.

## Verdict: CONDITIONAL GO (not a clean GO)

- **(a), the crux, is proved [M] in general form on the real records.** For any born step, the group made of the step's target block (original bodies plus every key copy) has a joint recursor in container form (`group_joint_rec`). Its inputs are:
  - the step's own per-key `bblocks_corr`, which is already in `born_blocks_corr_r`;
  - the copies' realization at that step, which is the new invariant field;
  - `timg_intro`, which is real and exists under the model context.

  The recursor is non-circular when it is used at a *later* step, because it rests on the lfp `tau_rel` of the earlier step's block, and that step's realization is already established. This is the case R233 left "not checked". R233 Q-A's circularity concerned the realization of the *same* step.
- **It does not yet cover the measured cycle.** The cycle {19,26,25,24} lives in a later step T. There it has to be *read off* convSpec0's own born-step group, instantiated at `Bs := Kf19 cs`. Two located gaps sit between `group_joint_rec` and T's backward proof: G1 (cross-step key resolution) and G2 (the original-node bridge), described under "Located gaps". Neither gap is a semantic obstruction: no monotonicity, universe or size issue appeared. Because mt0's parameters are plain sets, Φ is expressible at `Bs := Kf19 cs` even though `Kf19 cs` is computed through T's target. Both gaps are proof and checker work of a kind the tree already does (field correspondences, key resolvers).
- **Unchecked precondition G0.** convSpec0's own born step must itself pass the per-key backward proof (cert 21) so that its realization exists. The notes record that a born step of convSpec0 exists, but this run did not check that it is cert-21 clean (R233: key15, the first-level convSpec0 copy in T, fails; that failure is a T-step key, not convSpec0's own step).
- **The semantic route R206 is not needed for (a).** The obstacle that remains is plumbing plus G1/G2, not the missing ∈-foundation. R232's `perkey_bwd_refutes_pair` is avoided because the new field brings in an lfp (an earlier step's `tau_rel`), which is a fact *about the containers*, as R233 §3 asked.

## T1. The real statement

Group = the target block `mt0` of one born step (`kn0` = convSpec0, translated top `tg0`, snapshot genv `gt0`, capture map `caps0`). Its nodes are:
- the original bodies `j < nb`. These are aliased: `g'.g_ind (mkInd kn0 j) = tau_ind gt0 tg0 mt0 caps0 j`, already exported by `born_step_model` as `born_alias`;
- the key copies `(k, cs, b)` with `nth_error (copies k) b = Some j`, whose container is `iblock_original g (kc k) b (uc k) v (Kf k cs) Is`. In the measured cycle these are the `prod` copies that convSpec0's nested fields compile to.

Joint operator Φ on the real records:
- at an original node, one real `tau_operator` step;
- at a copy node, `joint_cstep`: a real constructor decomposition of the key's container (`iblock_fields … Pc …`, `cindices`, `⟨tag k; enc values'⟩`). Recursive fields read Pc, and every *born-linked* fixed field (container `ik_fixed`, target `ik_rec j`) additionally carries `jlinks`: `∃ Is, frec j Is X ∧ Qn j Is a'`, meaning the IH at the linked node. `joint_cstep_iblock` [M] projects it to the plain `iblock_operator`.

`joint_rec` for the group (container form, [M] `group_joint_rec`):
```
(∀ k cs b j Is y, adm k cs → copies k b = j →
   joint_cstep g (kc k) (cmd k) (selc k) kt mt selt v (uc k) (m k) (Kf k cs) frec
     (gPc P k cs) (gQn P Po) b j Is y → P k cs b Is y) →
(∀ p, tau_operator g kt mt selt caps ut v Bs (λ p, trel p ∧ node_read P Po p) p → Po p.1 p.2.1 p.2.2.2) →
∀ k cs b j Is y, adm k cs → copies k b = j → y ∈ kcont k cs b Is → P k cs b Is y
```

What the fold invariant must additionally carry: **a new component per born mib, outside `realized_env_model`.**
```
born_group_field kn gt tg mt caps nb K kc uc copies Kf adm g :=
  (∀ j u v a, j < nb → g.g_ind (mkInd kn j) u v a ≡ tau_ind gt tg mt caps j u v a)          (* = born_alias, now kept *)
∧ (∀ ut v Bs k cs b j Is, adm k cs → copies k b = j →
     tau_img gt tg mt xpredT caps ut v Bs j (cs ++ Is) ≡ kcont g v K kc uc Kf k cs b Is)   (* NEW: copies' realization *)
```
- It is packaged existentially as a Type-level ∑ over the step's key data `(K, kc, cmd, selc, uc, copies, m, Kf, adm)`, together with:
  - `shc`;
  - `caps_copies`;
  - `adm_length`;
  - the per-key `bblocks_corr` at link `frec`, plus `frec_img` (`frec j I X → timg j I ⊆ X`, which every `blink_r` arm satisfies [I]).
- [I] The realization quantifier must also carry the step's side conditions (`Bs_length`, `Bs_fit`, `satisfies v`, `consistent_instance_ext ut`), because `born_copy_realization_r` is proved only under them. In the prototype the quantifier is unconditional, which is a simplification.
- Fold invariant: `∑ g, realized_env_model Σ g × born_groups Σ g`. Here `born_groups` is a list or table of such fields, one per born mib still in Σ.

## T2. Prototype results

Proved [M], all in `R234JointRec.v.txt`:
1. `timg_elim_sep`: membership in `tau_img` yields a `tau_rel` point. It uses only separation (`ZFincomp`), with no model hypotheses.
2. `tau_joint_rec`: the joint recursor of a whole translated block (all bodies), from `nested_lfp_ind` + `tau_operator_mono`.
3. `born_alias_joint_rec`: the same for the born mib itself, through the **already exported** `born_alias` equation, at every parameter list.
4. `key_joint_rec`: the key-indexed (container) form, given `copies_realized` (container ⊆ τ-image).
5. `bfields_transport_joint` / `bkey_joint_step`: the simulation on the real records.
   - A real τ step of a copy body, whose arguments satisfy `Pt`, becomes the key's container decomposition. Recursive fields satisfy an arbitrary `Pc`, and born-linked fixed fields carry `Qn` at the linked node.
   - This is `bfields_transport_fwd`/`bkey_fwd_step` (ModelNestedBornReal.v), generalised and with the final `cm_iblock_closed` dropped. The proof is the same script plus the link conjunct.
6. `group_joint_rec`: (a) in general form, from items 4 and 5, given `real_eq` (copies' realization, the new field), `tintro` (= `timg_intro`), `frec_img` and the per-key `bblocks_corr`.
7. `born_group_field_transport`: (b). The field is transported along `genv_agree P g1 g2` whenever P holds on the born name and on every container name. `tau_rel`/`tau_img` live in the frozen snapshot `gt`, so `born_top_restr` (which drops `tg`) does not touch the field.

Stated only, or [I]:
- (a) establishment: at the born step, `real_eq` is exactly `born_copy_realization_r` / `born_fam_realization` (ModelNestedBornCorrR.v:345) for that step. The work is to export it, with the K data, from `mvp_kkbx_born_core` → `born_step_model` (Nested/Pipeline/ModelNestedBornEnv.v:325) instead of discarding it [I]. This is plumbing, ~200–400 lines [G].
- (b) other steps: the needed `genv_agree` on old names after `env_model_cons_ind` / born steps is [I]. It was not located in this run, and the transport lemma takes it as a hypothesis.
- (c) group backward proof at step T, as a statement:
  ```
  born_group_field … g (convSpec0's step) → G1 resolution → (per-key T steps as in bkey_bwd_step_R) →
  ∀ SCC key k of T, cs, b, Is, y ∈ kcont_T k cs b Is → y ∈ timg_T (copies_T k b) (cs ++ Is)
  ```
  Proof path: instantiate `group_joint_rec` / `born_alias_joint_rec` for mt0 at `Bs := Kf19 cs`. Take `P`/`Po` := "y ∈ T-copy of every SCC key resolving to this node". The closure obligations are then T's per-key backward steps, fed with the IH from `jlinks`.
  - **Interface gap [M by inspection]:** `bkey_bwd_step_R`'s field invariant `R q tc tt a'` does not see the interpreted indices, but `jlinks` provides `∃ Is, frec j Is X ∧ Qn j Is a'`. A variant of `bkey_bwd_step_R` taking `jlinks` (or an environment-aware R) is needed.

## Located gaps

- **G0** (precondition, unchecked): convSpec0's own born step is cert-21 clean, so that its `born_copy_realization_r` holds.
- **G1, cross-step key resolution.** The T-step SCC keys {26,25,24} must be identified with mt0's `prod` copy nodes at `Bs := Kf19 cs`. That is, `Kf_T k' cs'` ≡ mt0's `Kf0 k0 cs0` evaluated at `Bs` (interp/substitution agreement for the same translated field `prod.0[conv_ctx_inst.0[…], prod.0[…]]`).
  - This needs a syntactic resolver (R233: link 19→26 has no bky resolution) and a semantic lemma.
  - It replaces the rank arm for group links: `blink_r` gains a 4th arm, "group link", in place of gate 33's rank.
  - Estimate ~400–900 lines [G].
- **G2, original-node bridge.** Key19's container is convSpec0 itself, an *original* node of mt0. So the T-step step at key19 must consume an mt0 `tau_operator` step on convSpec0's original constructor, not a container decomposition. That needs the τ ↔ original field correspondence for original bodies (the TauCorr layer, `tau_field_interp` etc.) generalised to carry the IH, exactly as part 5 did for copies. Estimate ~300–600 lines [G].
- **G3**: the `bkey_bwd_step_R` interface variant from T2 (c), ~150–300 lines [G].

## T3. Files that change on landing

- New: `Nested/Pipeline/ModelNestedBornJoint.v` (the parts of this prototype, ~350 lines), plus G2 and G3.
- `Nested/Pipeline/ModelNestedBornEnv.v` (`born_step_model` returns the field), `ModelNestedKKBornFoldIx.v` (`born_alias` → `born_group_field` + key data; `mvp_kkbx_born_core`), `ModelNestedBornCorrR.v` (export `born_fam_realization` with K data).
- `Nested/Pipeline/ModelNestedBornFold.v` and `ModelNestedBornFoldK.v` (fold invariant `∑ g, realized_env_model Σ g × born_groups`, preservation at cons/born/restr steps).
- `ModelNestedBornRealBwd.v` (`blink_r` 4th arm, group backward proof), with consumers `ModelNestedBornCorrR.v` (`blink_r` at :187, :328, :434) and `ModelNestedBornDen.v` (comment-level use at ~:1081), `NestedMvpBornRank.v` / KKBornFoldIx gate 33 (group links exempt from rank), and the G1 resolver (new checker file next to `NestedMvpBornRank.v`).
- **Protected `Nested/ModelNestedEnv.v`: no change [I].** It does not import or mention the born fold (`born_step_model`, `born_alias`, BornFold*). If the field stays a separate fold component and is not added to `realized_env_model` / `new_ind_model`, none of its `constructor`-built records gain a field. Putting the field inside `realized_env_model` instead would force edits there; that is a user decision, and this note recommends against it.

## Estimates [G]

| item | lines |
|---|---|
| prototype → landed joint layer (parts 1–7) | 350–450 |
| export at born step + fold invariant + preservation | 350–700 |
| G2 original-node bridge | 300–600 |
| G3 `bkey_bwd_step_R` variant + group backward proof (c) | 300–500 |
| G1 resolver + semantic coincidence + gate-33/blink_r arm | 400–900 |
| consumers (BornDen/CorrR) | 150–300 |
| **total** | **1.85–3.45k, 5–8 runs** |

This is in line with R232's 1.6–3.5k. The risk item has moved from "does the model provide joint_rec" (now [M] yes, conditional on the field) to G1 and G2.

## Not checked

- G0 (convSpec0's own step is cert-21 clean); whether convSpec0's earlier block really contains `prod` copies matching keys 26/25/24 node-for-node (G1, the semantic half).
- The `genv_agree` facts of the existing fold steps.
- Side conditions on the realization quantifier.
- Native measurements: none were run, and no gate/cert was re-run.
- Performance: no tree file changed, so tree compile times are unaffected.
