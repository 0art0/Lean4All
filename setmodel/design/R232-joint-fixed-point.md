# Run 232: a joint least fixed point for a strongly connected set of keys

Base b1a37b937. **This is a prototype only.** No theory, test or tool file was changed, and nothing was registered in `_RocqProject.in`. The prototype is in `design/r232/R232JointLfp.v.txt` (269 lines), and `design/r232/build.sh.txt` gives the exact compile command. The command compiles the file in a temporary directory against the built tree: about 2.6 s at load ~11.

Tags:
- **[M]**: compiled or measured;
- **[I]**: inferred from the source;
- **[G]**: guess.

## 0. Verdict

**NO-GO on the current model invariant.** It becomes a **conditional GO** once the model supplies one new semantic fact per group (`joint_rec` below).

- **[M] The joint backward theorem compiles** with no Admitted, admit, Axiom, Parameter or fuel. The 2-cycle (recursive container + prod) is proved end to end. The abstract statement does not depend on the number of keys, so a 4-cycle needs no new lemma.
- **[M] The gate part is decidable.** `scc_links_okb comp crk links` says that every link stays inside its group or goes to a group of smaller rank. `scc_links_okb_spec` proves what it means.
- **[M] The semantic part is not decidable, and the model cannot supply it today.** `joint_rec C` is the joint induction principle of the group's container family. The model currently exposes only per-key facts: `cm_ind` (a fixed-point equation for each mib) and `cm_rec` (induction for each mib, with an IH only at that mib's own direct recursive fields).
  - `perkey_bwd_refutes_pair` shows that any theorem "per-key facts ⇒ container ⊆ copy" for a cycle refutes the existence of sets `a ≡ ⟨0;b⟩`, `b ≡ ⟨1;a⟩`. That is an instance of ∈-foundation.
  - **What the set theory lacks:** a foundation (∈-induction) axiom. `IZFU` has none [I, SetTheory.v]. Such a non-well-founded pair is consistent with IZFU-style axioms (anti-foundation) [I, not formalised].
  - **The operator is monotone.** The obstruction is not monotonicity or a size bound. It is that the per-key data does not determine which fixed point the containers are.
- **Conditional GO.** If the model invariant gives `joint_rec` for each group, the landing is mechanical. Section 3 sizes it. This is R168's option 1 or 2: keep a joint (nested) recursor, or the translated top, for born-accepted inductives. Part 2 (`perkey_of_joint`) shows that such an invariant implies the current per-key `cm_rec`, so the change only strengthens the invariant.
- **The semantic route (R206) avoids this obstacle.** There the target is a single lfp of the positive signature, and nested occurrences are monotone operators applied to the target. There is no container-to-copy transport, so no joint induction over earlier containers is needed [I]. Its obstacle is the size bound (R206 §0), not foundation.

## 1. Statement (T1)

`R232JointLfp.v`, Part 1:
- codes `j` = (key, block) of the group;
- `args` = `cs ++ Is`;
- `Φ` = joint container operator, where inside-group fields read the family and outside links are constants;
- `Ψ` = τ operator;
- `cp` = copy block.

```coq
Definition bimg : fam := fun j a y => exS ZFSet (fun x => trel (cp j) a ⟨ x ; y ⟩).   (* trel := lfp_fam Ψ *)
Definition joint_rec (C : fam) : SProp :=
  forall P : fam, fam_le (Φ (fam_and C P)) P -> fam_le C P.
Definition joint_step (C : fam) : SProp := fam_le (Φ (fam_and C bimg)) bimg.
Theorem joint_copy_bwd C : joint_rec C -> joint_step C -> fam_le C bimg.
```

This is the analogue of `born_copy_bwd_r` for a group:
- `C j (cs++Is) y` stands for `y ∈ iblock_original g (kc k) b (uc k) v (Kf k cs) Is`.
- `joint_step` is `bkey_bwd_step_R` lifted to the group. Inside-group fields get the copy preimage from the family argument.
- Links leaving the group are discharged inside the step by the outer strong induction on the **group** rank, which is the `blink_r` arm 1 with `rk` replaced by the group rank `crk (comp k)`.
- The gate hypothesis is `scc_links_okb comp crk links = true` (Part 0). `comp` can be an untrusted certificate: soundness needs only that each group has `joint_rec`, not that groups are exact SCCs [I].

## 2. What is proved

| Part | Content | General / special |
|---|---|---|
| 0 | `scc_links_okb`, `scc_links_okb_spec` | general |
| 1 | `joint_copy_bwd`, `joint_rec_lfp` (lfp of a monotone Φ has `joint_rec`), `joint_rec_ext` (also any family equal to it pointwise) | general: any number of keys and blocks, abstract Φ/Ψ |
| 2 | `perkey_of_joint` (Bekić direction: joint induction ⇒ per-key `cm_rec`-style induction, own blocks selected by `inB`) | general |
| 3 | `perkey_bwd_refutes_pair` (no-go) | special: 2-cycle of non-recursive one-ctor containers |
| 4 | `twocycle_copy_bwd`, `twocycle_perkey0` | special: block 0 is a list-like recursive container holding block-1 values; block 1 = prod(block 0, external T); the copy retags and copies T by a total relation E (the smaller-rank IH) |

**4-cycle [I].** Parts 0–2 are already generic. The measured group {19, 26, 25, 24} needs only its `Φ` (one disjunct per constructor of convSpec0's block plus three prod blocks) and its `joint_step`. The step is the existing per-field transport of `bkey_bwd_step_R` with the self arm generalised to an inside-group arm. The open item is `joint_rec`, not the cycle length.

**Prototype abstractions.** The prototype is at the `fam` level:
- containers are given by a family and an operator, not by `container_model` and `iblock_operator`;
- the τ operator is abstract, not `tau_operator`;
- link denotations (`hk_den` / `Kf`) are not modelled.

## 3. Landing estimate (conditional on the invariant) [G]

1. **Model invariant giving `joint_rec` per group.** Keep a nested recursor or the translated top through the born fold (`born_top_restr` / realized env, R168 options 1/2). The plan is to prove that the g_ind sets of the group's mibs at the key parameters are pointwise the lfp of Φ, then use `joint_rec_ext`. This touches the fold invariant, near protected ModelNestedEnv, and needs approval. Estimate: **800–2000 lines**, and it is the risk item.
2. **Gate arm** (`comp`/`crk` certificate + `scc_links_okb` replacing `mvp_brank_okb` in NestedMvpBornRank): **100–200 lines**.
3. **Model.** A group version of `born_copy_bwd_r` / `blink_r` (rk → crk∘comp, the self arm → an inside-group arm), built on `joint_copy_bwd`: **400–800 lines**.
4. **`blink_r` users** (BornCorrR `born_lok`, BornDen `born_lokt`): **200–400 lines**.
5. **Gate-33 consumer** (`mvp_kkbx_born_xokb`, KKBornFoldIx): **50–150 lines**.

Total: **1.6–3.5k lines, 4–8 runs**. Without item 1: 0.75–1.5k lines, but it cannot close.

## 4. Not done / not verified

- **T3 (native driver check of the measured cycle) was not run.** The gate check cost is not timed. It is expected to be negligible: Tarjan, or a checked certificate over ~70 keys [G].
- **Not checked:** whether the measured group's containers satisfy `joint_rec` given the realization of convSpec0's earlier born step (`born_copy_realization_r`: container = τ-image of its copy lfp). If it does, item 1 could be smaller.
- **Not checked:** whether the intra-group links are already dischargeable by the τ-image arm of `born_lokt`. That would mean gate 33 is over-strict there.
- **Independence not formalised:** that IZFU does not prove ¬∃ a b. a ≡ ⟨0;b⟩ ∧ b ≡ ⟨1;a⟩.
