# R158 — inventory of the born route on the `PCUICTyping.typing` block

Run 158.  Measured with the extracted native diagnostics (scratch `r158/ty/`: `TyHead.v.in`,
`TyList.v`, `gen.py`, `main.ml`, built like `tests-extracted/`; ~20 s per typing evaluation),
confirmed in Rocq vm where stated.  Environment: `(kn, InductiveDecl md) :: rest`
(`TypingAcceptanceDefs`, `md = mvp_elab_block ... typing_block`), universes `cs_U`.

## 0. Prerequisite found first: stale universe table (class C0, FIXED)

The upstream rebase of 11-30 regenerated the quoted `typing_environment` with new universe level
numbering.  `cs_U` has 213 levels; 1455 level occurrences of `NEW421`'s 424 pairs are no longer in
it.  Consequences at HEAD 6cf8df87f:

* `mvp_np_checkb2 cs_rest0 cs_kn cs_md = false` (Rocq vm, 32 s) — almost every ctor of convSpec0
  fails at its first sort comparison; so `ConvSpecC1.lc_k` and the whole long test
  `long-test-cs` no longer hold (it was last built on 11-29, before the rebase).
* extracted `mvp_env_okb_nb [] cs_Σ` with `orc421`: false (8 s); with the all-true oracle: true.

Fix: re-recorded the queried pairs natively to a fixpoint (logging oracle, certify each new
non-reflexive pair with `mvp_tab_certw`, rerun): convSpec0 env 203 tested / 191 certified, typing
top 151 / 148; union `P158` = 281 pairs, all certified true in Rocq vm
(`design/upb-recorder/r158/cert/`, 10 chunks).  12 queried pairs are false and are not in the
table.  With `orc158 := orcu uo158` the extracted wrapper gate accepts `cs_Σ` (true).  The long
test now uses `orc158` (`tests-long/ConvSpecDefs.v`, parts switched).

## 1. Prefix between convSpec0 and typing

Only 3 inductives sit between convSpec0 (index 9 of `rest`) and `typing`:
`literal_nat_rule_view`, `literal_constructor_view`, `literal_self_view`.  The old step
`mvp_block_okb_nx []` accepts all three.  The scope/fold checks are therefore all fine below
`typing`; `born_scopeb` on the typing top is true.

## 2. Typing top: the born arm (f tables and r tables give the same result)

Under `orc158` (and identically under the all-true oracle — all remaining failures are structural):

| piece | failing conjuncts |
|---|---|
| gate `mvp_kkbx_born_okb`: np checks (okbw, checkb2, wfub, sideb) | none |
| gate stepchk[2] `mvp_born_okb_final` on `b` (n3 share) | FAIL |
| gate stepchk[7] `mvp_born_okb_final` on `bo` (old share) | FAIL |
| gate stepchk[9] `mvp_born_keys_icontb` | FAIL (key All2i) |
| gate xokb[0] `TauCorr.tau_block_okb` | FAIL (4 ctors, below) |
| other 16 stepchk + 8 xokb conjuncts | pass |
| cert `born_arm_certb_s` conj 9 `mvp_fields_okb_g` | FAIL (type_Conv field 8) |
| cert conj 21 `born_keys_okb` | FAIL (keys 9, 10, 16 of 18) |
| other 29 cert conjuncts (incl. kfacts, oldkeyb, kargsb_ar_s, shape, hw0, closed, ueb, subsets) | pass |

The block has 18 born keys (not 65: the "65 keys" figure does not match the current
environment), identical in the n3 table and the kkbx table: prod×5, sigT×2, All_local_env_c,
ctx_inst×2, case_side_conditions, case_branch_typing, All_def_type_c, All_def_body_c, All×2,
primitive_typing_hyps, All2i.  No convSpec0 key (convSpec0 is not a container of typing in
the icontainer sense, see C1).

### Failure list (block typing, key/ctor/field, sub-check, class)

| # | where | sub-check | detail | class |
|---|---|---|---|---|
| F1 | body 0 ctor 14 `type_Conv`, field 8 (of 9) | `mvp_fields_okb_g`, `tau_block_okb` | field `convSpec0 typing Σ Γ A B (tSort s)`: head convSpec0 has 5 params / 3 indices, but is not an icontainer (`Γ` is a non-uniform parameter: `ind_npars_rec ≠ ind_npars`), so it is neither a key nor a fixed field | C1 |
| F2 | key 16 `All2i` (and body 17 copy) | `born_keys_okb`, `mvp_born_keys_icontb`; tau body 17 ctor 1 `All2i_cons` field 12/14 | icontainer conjuncts [0,1,1,1,1,1]: the index-like param `n : nat` of `All2i R n` is non-uniform | C1 |
| F3 | keys 9 `case_side_conditions`, 10 `case_branch_typing` (12 args each) | `born_keys_okb` | key args are higher-order and mention the block (`fun Σ Γ => wf_local Σ Γ`, `typing`) | C2 |
| F4 | body 10 copy (case_side_conditions) ctor 0 field 11/20, body 18 copy (ctx_inst) ctor 1 `ctx_inst_ass` field 8/10 | `tau_block_okb` | in the compiled copy the higher-order parameter (`typing`, `typing Σ`, All2i's `R`) becomes a placeholder lambda built from its arity type, e.g. `(λ Σ. Π ctx. Π t. Π T. Sort) @ #7 @ ...`, which `tau_field_okb` classifies `ik_pi`/non-free | C2 |
| F5 | gate `mvp_born_okb_final` (b and bo), conj 5 `mvp_copies_validb_bsh` and conj 7 `mvp_origs_validb_bsh` | see §3 | consequences of F1/F2/F4 | C1/C2 |

Counts: C0 1 (fixed), C1 2 (F1, F2), C2 2 (F3, F4).

## 3. `mvp_born_okb_final` (gate stepchk[2] on `b`, stepchk[7] on `bo`)

Its eight conjuncts (`mvp_born_okb_final_inv`), extracted, all-true oracle, f and r tables, both
shares: `[1 1 1 1 1 0 1 0]` —

| conj | check | result |
|---|---|---|
| 0 | `mvp_bixk_closedb_n2` | pass |
| 1 | `mvp_born_allb_n3u` | pass |
| 2 | `mvp_born_ctorsb_n3x2` | pass |
| 3 | `mvp_born_consb_t` | pass |
| 4 | `mvp_born_keyb_bgb_p` | pass |
| 5 | `mvp_copies_validb_bsh` (caps_okb_sh && `nested_constructor_validb` on every copy ctor) | FAIL |
| 6 | `mvp_copy_capb_lb_l` | pass |
| 7 | `mvp_origs_validb_bsh` (`nested_constructor_validb` on every original ctor) | FAIL |

Conj 7 is the original block: the only original field that is neither a block occurrence, a key
instance nor block-free is type_Conv field 8 (F1), so it is C1.  Conj 5 are the copies with the
placeholder fields of F4 (and the All2i copy, F2): C2/C1.  (A per-ctor dump of the invalid
constructors in Rocq vm did not finish within the session budget, > 1 h, 7 GB; the attribution
follows from the field dumps of §2, which show no other ill-formed field.)  So F5 adds no new class.

## 4. Classes and what fixing them needs

* **C0 stale table** — fixed in `tests-long/` only (data + switch of the instance).
* **C1 non-uniform container parameters** (convSpec0's `Γ`, All2i's `n`): the born route needs
  `mvp_icontainer` (uniform params) for every key and for every container occurrence.  Earlier
  record: D90-2 (handoff ~l.3043) "nonuniform container params in mvp_icontainer (All2i) ...
  model/acceptance change: STOP item"; `NestedMvpBornNu.v` (run 92, D91-2) has
  `mvp_icontainer_nu` and bixn keys moving NU arguments to captures, but its model transfer
  proofs for the n3 route were never written.  Needs a change of the copy/realization side
  (model core) — STOP.
* **C2 higher-order key arguments mentioning the block** (G6): the copies abstract a
  higher-order parameter applied to the block into an arity placeholder; the tau/field checks then
  refuse.  Fixing it means instantiating copies at higher-order block-dependent arguments in the
  copy construction and its realization proof — model core — STOP.

No class is cheap: every remaining failure of the typing top is C1 or C2.

## 5. Decisions needed

1. **C1 (non-uniform container parameters)** and **C2 (higher-order block-dependent key
   arguments)** both need the copy construction and its realization proofs to change (the born
   route requires uniform icontainer keys whose arguments are first-order in the block). This is
   on the stop list (model core). Recommendation: decide whether to open the
   `NestedMvpBornNu` route (run 92, bixn keys moving non-uniform arguments to captures, model
   transfer for the n3 route not written) for C1. C2 (G6) is larger. It would need copies
   instantiated at a lambda argument, `typing`/`typing Σ`, that mentions the block, plus a tau
   classification of applied block-dependent lambdas. Both are multi-run model work; the cheap
   order is C1 for All2i (one key) before convSpec0-in-type_Conv.
2. Alternative without model change: accept typing only after an elaboration step that
   specialises the higher-order parameters away (an inlining of `ctx_inst typing`,
   `case_side_conditions ... typing`, `All2i R`, `convSpec0 typing`) in the elaborated block.
   That is an elaborator/acceptance change, also on the stop list unless approved.

## 6. Sizes and costs

* Typing top: 18 born keys (3 failing). Gate: 34 measured conjuncts, 4 failing. Cert: 31
  conjuncts, 2 failing. 4 tau ctor failures, 1 field failure. Prefix: 3 blocks, all accepted by
  the old step.
* Native diagnostics: ~13–20 s per typing evaluation. The full native build of the diag
  extraction takes ~22 min, incremental ~20 s.
* Universe table: P158 = 281 pairs, vm certificate 10 chunks < 10 min each.
* `long-test-cs` with `orc158`: exit 0, 31:40 wall including the ConvSpecDefs rebuild (C1 is the
  longest part, ~19 min).

## 7. Diagnostic sources

`design/R158-diag/` (archived as `.txt`): `TyList.v.txt` is the diagnostic module `D` plus the
Ltac2 DFS. `gen.py.txt` makes the copies and extraction (`TyHead.v.in` = TyList without the
`Ltac2 Eval L1.run` line). `main.ml.txt` holds the modes `olds`, `old`, `rec`, `csrec`, `deep`,
`flds2`, `ctor`, `keysB`, `bfin`, `valid`. `ocb.sh.txt` is the incremental native build and
`c.sh.txt` the compile helper. Build them like `tests-extracted/run.sh`. Note: the last-added
`ty_run_valid` root makes the TyList DFS step run for > 10 min (not understood). Drop it to
rebuild quickly.
