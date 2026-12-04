# Run 188: L under ZCN, the new index-argument class, gate 15, and the upper-bound line

Scratch-only diagnosis. No theory edits. HEAD b818a25aa (run 187 P, rebased onto upstream).
All numbers come from the native driver (`ty.exe`, `OCAMLRUNPARAM=o=120`), built from the extracted current theories. The r187 extraction was rechecked against HEAD: all 520 files are byte-identical.
- "ZCN" = SIMULATED env, as in run 187: the let-in inductive convSpec0 is replaced by its `mvp_zeta_block` image (driver flag `z`).
- Every hack below is an OCaml edit to the scratch `TyExt.ml`, gated by an environment variable. The patch is `r188/TyExt-hacks.patch.txt`.
- The theory-side debug roots added to the scratch driver are in `r188/TyList-lokdbg.patch.txt` and `r188/main-lok.patch.txt`.

Baseline reproduced (`ty.exe z top`, r188/base-ztop.txt): `ZCN gate fails={7,12,15,25} | cert fails={21} nkeys=37 keyfails={15,18}`.

## T1: the new class (6 distinct fields; keys 15 and 18 identical)

The fields are: ctor 22 conv_fix q12; ctor 24 conv_delta q5; ctor 26 conv_quot_lift q26 and q29; ctor 27 conv_quot_ind q24 and q27.

### Which branch rejects [measured, r188/lok1.txt, lok2.txt]
- tc is `ik_fixed` (head tRel, the raw self-reference) and tt is `ik_rec 0`. So the only arm that can accept the field is `tau_blink_certb lok` with `lok = BornDen.born_lokt`.
- `tau_free tc` = true. bky0, bkym, bself and bky_k are all None, because `rdok`, i.e. `born_rdalt … fd q tc`, is false. `born_lok` is never reached.
- In every case `rdf ky q tc` is already syntactically equal to tt.

### Rejecting sub-condition [measured, r188/lok2.txt, xd1-xd4.txt]
Inside `born_rdalt_r159`, the bit vector over [tt==ts, beta_okb, Some rt==mvp_beta, nokf, strip_up, betahdc, betahd2c, betahduc, bzcmp] is `[0,0,1,0,0,0,0,0,0]` for all six fields.
- So the β reduct matches, and the only failing piece is the β side condition `mvp_beta_okb (mvp_wfu 0) (xokf k D ts) D ts`.
- Here ts = `(λ Σ Γ _ _. target.0 [...]) @ #p @ #p' @ X @ #r`. The tRel arguments pass (code 1111).
- The failing argument X always has type `term.0`, with `A==A'` true and wfu true, but `xok X term` = false (code 0011).
- xok is `born_xos true ue d'` (born_xokc). It reduces to `mvp_beta_xokw` ∨ `born_icmp` ∨ `mvp_xoko_c`, and all three fail.

Smallest witnesses, the failing X per field:

| field | X |
|---|---|
| ctor22 q12 | `PROJ(#6)` |
| ctor26 q26 | `PROJ(#14)` |
| ctor27 q24 | `PROJ(#13)` |
| ctor26 q29 | `mkApps (PROJ #19) (list#c1 [.. #13 #12])` |
| ctor27 q27 | `mkApps (PROJ #17) (list#c1 [.. #12 #11])` |
| ctor24 q5  | `term#c9 [#4 #0]` and `subst_instance (up[..] term.0) subst_instance_constr #0 (cst_type #3)` |

(The PROJ terms are `aa_arg` projections of annotated-argument records, e.g. `n6.(aa_arg)`, and cst_type is `decl.(cst_type)` in conv_delta. They are not let bodies.)

**There is one function and two sub-causes. Both are in the open membership oracle `mvp_xoko_g`** (NestedMvpXOracle.v:133), replicated step by step in scratch as `xoko_diag`:
- **(a) PROJ arguments (5 of 6 fields).** They fail at the universe-levels step: closedu l0/x0 = true, levels l0 = true, **levels x0 = false**.
  - `mvp_levels_xb` (NestedMvpInfer.v:1462) has no tProj arm.
  - Behind that, `mvp_infer_cv` (NestedMvpConv.v:680) has no tProj arm either. NestedMvpConv and NestedMvpInfer never mention tProj.
  - So the open oracle cannot type projections at all. Strengthening (below) does not help: for example D 29→20 with 0 non-wf doms still fails on levels x0.
- **(b) conv_delta q5.** It fails at "lower: x mentions dropped vars".
  - D = [+t; −declared_constant (fst_ctx #4) #2 #1; +term; +constant_body; +kername; +context; +global_env_ext].
  - `mvp_xo_drop_g` drops everything up to and including the outermost non-wf dom (n=2), which removes #0, and x uses #0. Yet nothing depends on the non-wf hypothesis `declared_constant …`.
  - A scratch `strengthen` removes non-wf doms that are referenced neither by x nor by inner doms. With it, the **real** `mvp_xoko_g` (mvp_wfu / mvp_xo_cvu) accepts both arguments.
  - Without dropping (wf=true), xo_ctx fails.

### What fails next [measured, upper-bound hacks]
- **H1** (accept the xok side condition in r159's beta_okb) → r188/h1-kf.txt: all 6 new-class fields and their q=997 ctor checks pass. The only remaining failures are the C2b fields (ctors 14/15 q=11, ctor 16 q=10, in both keys).
- **H1N** (narrow version: accept X only if it contains `PROJ(`, otherwise run the real `mvp_xoko_g` on the strengthened (D, x)) → r188/h1n-kf.txt: the same result as H1. ctor24's arguments pass for real via strengthening.
- **So nothing else fails after the xok condition. The class has exactly two causes, (a) and (b), and no third.**

### Classification and line estimates [GUESSES, basis given]
- **(a) tProj in the open oracle: new machinery.**
  - Closest relatives are "open constant-head membership" and run 187's C-site finding: C also died inside `mvp_xoko_g`'s infer/conv (`context` δ). (a) is in the same oracle but is a different missing feature.
  - It needs a tProj arm in `mvp_infer_cv`, plus `mvp_levels_xb` and its soundness case (typing of `tProj` from `declared_projection`), plus whatever conversion arm checking needs.
  - `mvp_infer_cv` is referenced from 44 theory files, and there are already 6 variants (`_cva/_cvs/_cvz/_cvp/_cvap/_e1`).
  - Estimate: 400-900 lines if the arm goes into the main inferer with soundness. Alternatively ~200-400 lines for an opaque-abstraction arm in the β side condition (treat a closed-in-wf-prefix `tProj` subterm like a fresh variable of its inferred type). That alternative is unexplored.
- **(b) Strengthening of unreferenced non-wf hypotheses** before dropping in `mvp_xo_drop_g`: close to the capture-permutation family (context reshuffling with a renaming).
  - Estimate: 150-300 lines (a strengthening lemma for the oracle context plus the noccur bookkeeping). Basis: the scratch implementation is ~25 OCaml lines, and the proof cost is a renaming/strengthening argument similar to the existing drop lemma.
- **Not covered by** born_dl/born_nokx δ-development, C2b, stuck-match or fixpoint-application arms: rdf already equals tt, and only the membership side condition fails.

## T2: gate 15 (`mvp_born_keys_chkb2`) under ZCN [measured, r188/g15-z.txt, g15c-z.txt, g15i-z.txt, g15w.txt, g15b-z.txt]
- **Keys and conjunct.** Keys 15 and 18 (convSpec0) fail with `npars=true capb=false order=true base=true badctors=[0/21]`, so only body 0 ctor 21 = `conv_iota_irrel` fails. In `mvp_born_ctor_chkb2` it passes pi_capb, lead_eq (gs=gn=15, gb=18), all fields and all fix_leq. **The only failing conjunct is `mvp_lead_instb_g`** (q=9, g=15). All lower_okb are true.
- **Which index.** Indices tested singly with `lic`: idx0 true, **idx1 false**, idx2 true. idx1 = `iota_red 0 #17 ((λ x:term. rev (make_projections …)) @ #18) #14`.
- **Root cause.** It is the β-redex `(λ x:term. rev@{List.970} …) @ c`, created by ZCN: `get_proj` is a let-bound λ in conv_iota_irrel (PCUICCumulativitySpec.v:1560), and the zeta image substitutes it into `get_proj c`.
  - The minimal failing node is that tApp. Its codomain annotation is `B = list@{BasicAst.625} term`, while f infers `Π x:term. list@{List.970} (up[625→970] term)`. The annotation does not match syntactically: a universe instance and an `up` lift.
  - Without z the gate passes (fails={7,12,25}), and G15 prints nothing.
- **What next.** β-normalizing the lowered indices in scratch (G15B): all three indices pass `lic` singly and jointly (`G15B beta-normal ic=true`). Since all other conjuncts already pass, gate 15 has this single cause.
- **Relation to T1 and C2b: independent.** The other places are different: T1 is the β side condition oracle in the cert, and C2b is under All/conv_prims. Gate 15 is in the gate's lead instantiation and is a ZCN artifact (zeta of a function-valued let).
- **Fix options [GUESS].** Either make the zeta image β-contract substituted λ heads, which changes L's design (mvp_zeta_term proofs then need β), or β-normalize before `lic` in `mvp_lead_instb_g`, or make the app-annotation check cumulative. 150-400 lines. Basis: one normalization pass plus its conversion-soundness lemma.
- **Upper-bound hack H3:** `(mvp_born_keys_chkb2 … ) || hk_h3` in `rocq_X_ty_stepchk`. It is still evaluated, so timing is preserved.

## T3: upper-bound line with all causes hacked
Hacks on, all in scratch TyExt.ml:
- **H1N**: the T1 xok condition, PROJ accepted by string test, ctor24 via real oracle on strengthened ctx.
- **H2**: the C2b upper bound. In `rocq_X_born_lokt`, the final `born_pren … (rdf …) == tt` gets `|| hk_h2`, so any field with rdok true is accepted after the normal attempt.
- **H3**: gate 15 forced true after evaluation.
- The cert uses TyExt's local born_keys_okb/born_rdalt, so H1N/H2 affect the cert. The gate (stepchk) uses library functions, so only H3 touches the gate.

Interleaved, 3 rounds (r188/t3-times.txt), `top`:

| config | gate line | gate s (3 runs, avg) | cert line | cert s (avg) |
|---|---|---|---|---|
| no ZCN (current theory) | fails={7,12,25} | 15.9/15.8/15.4 (15.7) | fails={9} nkeys=21 | 7.2/7.2/7.1 (7.17) |
| ZCN | fails={7,12,15,25} | 19.4/19.3/19.3 (19.33) | fails={21} nkeys=37 keyfails={15,18} | 9.4/9.4/9.4 (9.40) |
| ZCN+H1N+H2+H3 | **fails={7,12,25}** | 19.6/19.2/19.5 (19.43) | **fails={} nkeys=37 keyfails={}** | 11.8/11.6/11.5 (11.63) |

Bracket (r188/t3-times-b.txt), interleaved, 3 rounds:

| config | gate s | cert s |
|---|---|---|
| ZCN+H1+H2+H3 (H1 = unconditional accept, no oracle work) | 19.2/19.5/19.6 | 11.5/11.6/11.7 (11.60) |
| ZCN+H1N+H2+H3 | 19.3/19.8/19.3 | 11.5/11.9/11.8 (11.73) |

Both configurations give the same lines.

- **Reading [measured].** With the convSpec0 copies passing in full, the gate costs +3.7 s (+24%) over no-ZCN, about the same as ZCN failing. The cert costs about +4.5 s (+62%) over no-ZCN: 2.2 s more than ZCN-failing. The H1 row shows that H1N's own work (string test + strengthening + real oracle) costs ≤0.1 s, so the +2.2 s is the passing keys doing the full check: forallb no longer short-circuits at the first failing ctor. One caveat: H2 accepts after the normal C2b attempt has run, so a real C2b arm's own cost is not included (it could be more or less). `kt`: all 37 keys true.
- **What remains:** gates 7 and 12 (cause C, run 187 T3) and gate 25. Cert 9 passes under ZCN (as in run 187), so the cert would be fully green.

## Not determined
- Whether a tProj arm in the oracle would then hit a conversion problem in `mvp_check_cvi` (the H1N PROJ acceptance is a string-test upper bound, not the real oracle).
- Gate 25 was not looked at.
- Exact proof line counts are estimates only.
- The cost of a real C2b arm and of a real tProj oracle arm (the hacks only bound the "rest of the check" cost).
- The full mk.sh rebuild once took 26:50 (all 418 modules recompiled after the first re-extraction, cause unclear). Later TyExt-only rebuilds took 10-25 s.
