# R186 — inventory of the pure theory gate on `typing` top (run 186)

Target (user decision 2026-12-04): what the theories at HEAD compute. The extraction is unchanged since run 185.
The OCaml generator passes are not used.
Native line (r185 build reused, reproduced in run 186 with `./ty.exe r=true top`):

    gate r=true [1111111011110111111111111011111111] fails={7,12,25} 15.8s
    cert r=true [1111111110111111111110111111111] fails={9,21} nkeys=21 keyfails={16,19} 7.2s

Method: Dbg logging in the extracted OCaml only (scratch `r186/w`). The patch is archived as
`design/r186/instrument.patch.txt`, with the printer in `design/r186/Dbg.ml.txt` and filtered outputs in
`design/r186/native-r186.txt`. The modes are `dcert`/`dgate` (main.ml) and `DLHACK=1`, a scratch-only upper bound, see C.

## Summary: three root causes for six items

| item | failing conjunct (exact) | root cause | fix class | approved now? | Rocq lines |
|---|---|---|---|---|---|
| key 19 (prod/2) | `tau_ictor_certb_l` ctor `pair`: first `m=10` capture types of `rev ct args` vs `capTs` (caps 0-5 differ, 6-9 equal) | **P**: capture permutation, pm = [5,4,3,2,1,0,6,7,8,9]; the driver passes `kpm := fun _ => None` | capture permutation step 3 (wire `born_kperm`, run 166) | **no** (not in the run 186 list; was "option (ii)" in run 166) | 150-300 |
| key 16 (All2i/4) | `All2i_cons` field q=4: `tau_blink_certb` → `born_lokt` false (ck=fixed, ct=rec20, the key-19 copy; free=1, other disjuncts 0) | **P** (it links to the permuted key-19 copy) | same as key 19 | **no** | 0 extra |
| cert 21 | AND of per-key `born_key_okb` | keys 16, 19 | same | **no** | 0 extra |
| cert 9 | `mvp_fields_okb_g`, ctor `type_Conv` field 8 `convSpec0.0 [...]`: io=0 (`mvp_iocc_ix`: `mvp_icontainer (mvp_npr_full convSpec0)` = false; len/keyargs/idx ok), noind=0, recshape=0 | **L**: convSpec0 has let-in ctor args: conv_Case/13-16, conv_iota_rel/14-15, conv_iota_irrel/13-17 | let-in containers (R160 layer 2), i.e. "type_Conv 8 via convSpec0 container" / "convSpec0 via born route (A)" | yes (class) | 1050-2250 (R160 §4), plus see below |
| gate 25 | `tau_block_okb` (xokb[0]), body 0 ctor `type_Conv`: `tau_fields_okb` q=8 cls=fixed **free=0** (same field) | **L** | same | yes (class) | same item |
| gates 7, 12 | `mvp_born_okb_gulb` over b / bo: closed, allb, ctorsb, consb, copies_valid = 1; **kb=0, capb=0, origs_valid=0** | origs_valid: **L** (`ORIG b0 ctor type_Conv invalid`). kb and capb: **C** (below) | L + C | L yes; C partly (see C) | L + C |

## Details

### P — capture permutation (keys 16, 19, cert 21)
* Key 19 = prod/2 copy (m = 10 captures). `rev ct args` starts with
  [global_env_ext, list context_decl, one_inductive_body, predicate, nat, t, …], while `capTs` is
  [t, nat, predicate, one_inductive_body, list context_decl, global_env_ext, …]. The first six are reversed.
* Run 166 built step 1: `born_kperm` (NestedMvpBornPerm.v) and the key layer (ModelNestedBornPermDen.v).
  BornDen is generalised over `kpm`, with `hkpm` discharged by `born_kperm_pk`.
  Native PERM=1 in run 166 gave keyfails {} and pm = [5,4,3,2,1,0,6,7,8,9] for key 19 only.
* Missing: step 3, a frozen `_r185` cert/gate with a lazy arm that passes `kpm := born_kperm …` instead of
  `fun _ => None` (ModelNestedBornCert.v:120, ModelNestedBornEnv.v:258 `born_arm_certb`), plus the
  soundness threading.
* Effect: cert 21 passes and cert fails become {9}. The gate does not change.

### L — convSpec0 let-in container (cert 9, gate 25, origs part of gates 7/12)
* `ICONT npr=5/5 params=5 assum=1 bad=[conv_Case/13..16, conv_iota_rel/14,15, conv_iota_irrel/13..17]`.
  The only failing conjunct of `mvp_icontainer` is "ctor args are assumptions". The non-uniform Γ part is already
  handled by `mvp_npr_full`.
* The design is R160-letin.md (zeta image via `container_model`): 1050-2250 lines, 8-11 files.
* Run 160 measured this natively (ZCN). Cert 9 passes, but keys grow from 18 to 34 and the two convSpec0 copies then fail 58 τ fields
  that are C2b-class (born occurrences inside δ/β-reduced copy fields), with gate eval 15 s → 44 s.
  So under the pure theory, L alone moves the failure into the convSpec0 copies. It needs C2b in the theory
  (1250-2650, R181 §3), and it breaks the perf rule (gate eval ×3) unless the copies are cheap.
  Not re-measured in run 186: ZCN was a generator-side simulation in r160.

### C — δ-domain of a β-argument (kb, capb of gates 7/12)
* Failing key: b-table entry 17, prod/2, from `case_branch_typing`. Its field q=0 is a block-dependent β-redex
  `(λ Γ _ _. up(target.0 …)) (app_context Γ (fst (case_branch_type …))) (bbody br) (snd …)`.
  `mvp_beta_fieldb_x`: single=1, **betaok=0**, nosrc=0 (redb arm skipped), alt=0. kb and capb fail on
  the same `mvp_beta_key_okb_n3b` (the cap's last step).
* First failing conjunct (72 hits, all the same): `mvp_beta_argb` **eqA=0**. The lambda binder type is the
  constant `context`, while the app annotation of the argument is its δ-unfolding
  `list (context_decl t term)`. nonprop=1, aok=1.
* Upper bound `DLHACK=1` (scratch only, accepts this exact pair): eqA then passes, but the NEXT conjunct fails.
  `xok x0 a` for x0 = `app_context (…) #1 (fst (case_branch_type (ci_ind #2) #3 … #8))`
  gives closedu=1, ufree=0, closedn=0, check=0, xtype=0, isapp=1, **xo=0**. The argument is open and
  constant-headed, and `born_xos` does not accept it. The native line is unchanged
  (`gate fails={7,12,25}`, kb=0, capb=0).
* So C needs (C1) a δ-aware domain comparison in `mvp_beta_argb` (approved class "δ-developed comparison").
  It also needs (C2) membership for open constant-head β-arguments (`app_context`, `case_branch_type`,
  `bbody`). That is R181's NEW-A "constant-head args", which is **not** in the run 186 approved list.
  C1 alone does not flip any bit.
* C1 size: `mvp_beta_argb`'s `A == A'` is consumed by the typing side (NestedMvpCtorTyping.v:3099) and the
  semantic side (ModelGenericBlockRealization.v:1056-1075, ModelNestedBetaInst.v). It is threaded through
  `mvp_beta_okb` → `mvp_beta_fieldb_x` → `…_fieldsb_xlb` → `mvp_beta_key_okb_gbx/n3b` →
  `mvp_born_keyb_mtgb_s` / `mvp_container_capb_*` → gulb → gul15k → final. As a frozen lazy arm without
  proof twins it needs an oracle-parametrised argb (old = instance), which changes old definitions.
  Otherwise it needs a copied chain. Estimate 500-1200 (typing δ-conversion via the mvp_cv_d10 lemmas, semantic via
  `born_dl_sound`-style δ equality). **Unverified, and with no effect on the line without C2 and L.**

## What would change the native line
* P alone: cert {9}, keyfails {}, gate unchanged. This is the cheapest bit-flip (150-300), but it needs approval.
* Gate 25 and cert 9: L, plus whatever the zeta image exposes (C2b class, perf risk).
* Gates 7/12: L (origs) + C1 + C2 (NEW-A constant-head membership).
* No item is closable by an approved class alone at a size that fits one run, and no approved class alone
  flips a bit of the line.
