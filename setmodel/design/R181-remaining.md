# R181: what remains of the `typing` top block (native diagnosis, run 181)

Scope: native mirror only (scratch r181/ext, notes in design/r181/native-notes.txt). No theory
was built for this part. Certified universe table: rec181b (= PT181 in tests-long/TypingTopDefs.v).
Exact certified mirror (`CERT180 CERTX CMR=4`): gate fails {7,12,15,33}, cert fails {21},
cert keyfails {8,15,16,17,19,23,28,29,33,37,59,60,61}.

## 1. Per key: first failing sub-check, shape, class, size

| keys | first failing sub-check (certified mirror) | shape | class | Rocq lines |
|---|---|---|---|---|
| 8, 37, 59, 60 (ctx_inst), 17, 23 (conv_ctx_inst) | `field:fixed` at q=0 (ctx_inst_ass/def, conv_ctx_inst_*) | spec field `aname` vs translated `binder_annot (up name)` | delta/up-stripping (approved) | 100-250 |
| 16, 28, 29 | β-argument membership inside the certified developer, then the final comparison | see §2 | NEW-A + ι/HER + delta/up-strip + NEW-C (generalised) + semantic membership | see §2 |
| 15, 19 (convSpec0) | after the §2 pieces: conv_Case/23,25, conv_Fix/14, conv_CoFix/14, conv_fix_up/6, conv_cofix_up/6 | `prop` β-redexes; variables whose D prints equal (sort/universe differences); `up #2 : Sort` from BasicAst.993 to Datatypes.201 | NEW-B (approved) + universe pair certification | 150-300 |
| 15, 19 | conv_Fix/11, conv_CoFix/11 | `bky:tfmiss` (key All/2 absent from tf), `bkd`, capa/capi/capn | generator (approved) | in the generator item |
| 15, 19 | conv_Prim/10 | `bky:mvfit`; `mvchk:constapp eq_universe (global_ext_constraints #11)`; `mvchk:var` | generator + NEW-A constant head + membership var arm | in NEW-A / generator |
| 33 (conv_prims) | conv_prims_array/3,4 | `bky:mvfit` k'=convSpec0/5, moved `[#5; #3]`; `mvchk:var:unver` `#5 : global_env_ext`, `#3 : context` | generator (moved-arg keys) + membership var arm (approved) | 100-300 |
| 61 (prod) | pair/0 | `bky:mvfit` k'=convSpec0/5; `mvchk:var #0 : global_env_ext`; `mvchk:constapp app_context (up context_decl ..) #1 (fix_context #2) : context` | generator + NEW-A constant head | in NEW-A / generator |
| cert 21 | `rocq_X_born_kargsb_ar_s` on conv_prims/3: `mvp_cap_tel_wb` cap1 `Π t. Π t. Sort` mentions `MSetInterface.28` (not in L) (R171 §3.6, not re-traced) | cap levels | generator/levels change + level fact (approved) | 50-150 |
| gate 7, 12 | `mvp_beta_key_okb_n3b` (+ `mvp_lead_xb`) on convSpec0 (idx 15, 19) and prod (53, 56) keys (R171 §3.7; fail set unchanged in every r181 run) | old single-β check on group keys | group realization via convSpec0's translated block with the developed β check (approved) | in group layers |
| gate 15 | convSpec0 bad ctor conv_iota_irrel | as above | group realization (approved) | in group layers |
| gate 33 | SCC k19 <-> k17 | group rank/realization | SCC group (approved) | in group layers |

Under the full native upper bound (all §2 pieces, unsound K L C T V letters, FDL) the remaining
keyfails are {15,19,33,61}. With `ACC=bky:mvfit` on top, every key and cert 21 pass natively
(gate unchanged). So the moved-argument key route is the last gate for 15/19/33/61 and cert 21.
That run accepts unverified arguments, so it is only an upper bound.

## 2. Keys 16/28/29 (Part 1 measurements)

* The exact certified mirror plus every NEW-A upper bound (`CMUB=KLCUTV`, with TEQC, guarded
  ι+HER, ctor/app/var arms) leaves 16/28/29 failing. **NEW-A alone closes nothing.**
* The minimal closing set needs all of these together:
  1. NEW-A arms: K (bare CASE/FIX/PROJ, mostly record projections = single-branch case on a
     variable; also multi-branch t_/option cases and closed FIX from δ-unfolded library code),
     L (λ with CASE body), C (constructor with CASE fields). 900-1800.
  2. Guarded ι + hereditary developer (`CMACC STRICT`, model-level equality). 450-800.
  3. Variable-type transfer (V) with δ of `context`, `mfixpoint`, `t`, deep up-strip, and an
     instance change of `list`/`def`. 200-400 (δ/up), plus item 4.
  4. Instance change for inductives whose constructor types mention the instance (`list`:
     `closedu_ctorb` false, so `born_icmpw` does not apply). This needs a cumulativity lemma
     for inductive denotations. It is NEW-C generalised and touches no model-core definition,
     but it is a semantic lemma, not a checker arm. 300-700. **Risk:** if it needs facts about
     indexed_rec beyond the current interface, it becomes a stop condition.
  5. Target in a sort under `up` (T/U), via born_ar plus sort cumulativity. 50-150.
  6. FDL (fixed field by certified teq), already counted in §1.
* The 2 extra universe pairs (118 <= ET.513, 118 <= PCS.1491) are certified (PT181). They remove
  the born_ar sort refusals but close no key by themselves.

## 3. Total for all of `typing`

| class | Rocq lines |
|---|---|
| generator: run 167 passes, tf key All/2, moved-arg keys (mvfit), cap levels | 450-1100 |
| delta/up-stripping remaining (fixed fields, variable transfer, deep strip) | 250-550 |
| β/zeta under binders and up/upA | 300-600 |
| ι + hereditary development (guarded) | 450-800 |
| semantic membership remaining (ctor, var-app, var transfer, target in sort) | 600-1200 |
| capture permutation | 150-300 |
| C1/C2a/C2b | 1250-2650 |
| let-in containers | 1050-2250 |
| group layers (gates 7/12/15/33) | 1400-2500 |
| NEW-A (incl. constant-head args app_context/eq_universe) | 1000-2000 |
| NEW-B propositional β-redexes | 150-300 |
| NEW-C generalised (instance-dependent ctors) | 300-700 |
| universe certification (extra pairs as found) | ~50 |

**Total ≈ 7400-15000 lines (central ≈ 11000).** All classes are approved. The one risk is the
generalised NEW-C cumulativity lemma (§2 item 4).
