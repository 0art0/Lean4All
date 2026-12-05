# R191: what closing gate 25 takes under the simulated let-in layer (ZCN)

This was a scratch-only measurement run. No `.v` file was edited. Everything below comes from scratch hacks in the extracted OCaml (`r191/hack-patch.txt`), and **no hack here is a fix**.
- Scratch build: `/tmp/claude-1004/s/154336136332/scratchpad/r191`. It is a copy of r190's toggle build (H2, H3, R189) plus the r191 hooks, rebuilt with `mk.sh`.
- All runs use `OCAMLRUNPARAM=o=120` and `ulimit -s unlimited`.
- Tags: [M] = measured in this run (the archive file is cited). [I] = inferred, not executed. [G] = line-count guess, with its basis given.

## Baseline (reproduced before measuring) [M]
- **r190 `ty-tog.exe`:**
  - Pure: `gate {7,12,25} | cert {9} nkeys=21`.
  - ZCN: `gate {7,12,15,25} | cert {21} nkeys=37 keyfails={15,18}`.
  - ZCN+H2+H3: `gate {7,12,25} | cert {} keyfails={}`.
- **r191 build, median of 3 interleaved runs** (`t2-run.txt`):
  - ZCN+H2+H3: 19.7 s gate / 11.7 s cert. The r190 binary in the same rounds gave 19.9 / 11.7 s.
  - Pure: 15.7 / 7.2 s.

## T1: classification of the gate-25 failing fields

**Where the failures are [M]** (`mtd` dump in the scratch build; `g25-z.txt`, `g25-pure.txt`):
- All 60 ZCN failures are in second-generation copy bodies, i.e. mt bodies 16 and up:
  - 22 in each of the convSpec0 copies (bodies 16 and 19);
  - 16 in the copies of All_local_env, conv_ctx_inst, case_side_conditions, All, primitive_typing_hyps, conv_prims, ctx_inst, All2 and All2i.
- Body 0 (`typing`) has 49 fields that mention the target, and all of them pass.
- The first-generation copies (bodies 1-15) hold reduced fields, as in pure. For example, pure body 9 `ctx_inst_ass q8` = `target.0[#9 #8 #7 #6 #2 #3]` (rec).
- The second-generation copies hold the **raw, unreduced container instantiation**. For example, ZCN body 27 has the same `ctx_inst_ass q8` as a raw `upA(Π…)(λ…)` application.
- Raising the copy-table generator budgets changes nothing [M, earlier in this run]: the count stays at 60 with NB=10, NR=14, NZ=4, and with all three together.

**Method.** The scratch mode `g25x` (`main.ml.txt`) normalizes each failing field with β, upA-β (`mvp_nupab`), δ (`mvp_ndelta`), ζ and ι (`mvp_niota`/`mvp_niirr`). It only descends into subterms that mention the target, then strips any `tUp` directly around the target. It records the container context of each remaining occurrence. `t1cls.py.txt` groups the fields. Outputs: `g25x-z2.txt`, `t1-classes2.txt`, and with ι modulo δ, `g25x-z-iu.txt` / `t1-classes-iu.txt`.

| class | # | fields (body: ctor q) | what the target sits in after δβι + up-strip | nearest existing machinery | new? |
|---|---|---|---|---|---|
| D up-strip only | 5 | 25: prim_array_hyps q4,q5; 27: ctx_inst_ass q8; 30: All_cons q5; 37: ctx_inst_ass q8 | nothing: becomes `target.0[...]` rec0 once `tUp` around it is stripped | copy-field reduction plus `born_rdalt`'s `mvp_strip_up` / `mvp_bzcmpg` arms. The same field is already reduced in pure body 9 | no [I] |
| A lift_typing image | 16 | convSpec0 (both copies): ctors 17,18,29,36,37,42 (conv_beta q14, conv_zeta q9, conv_η_fun q9, conv_up_Prod q8, conv_up_dom q8, conv_upA_beta q16); 17: localenv_cons_abs q6/def q7; 22/23: All_cons q4/q5 | `prod.0`/`sigT.0` from EnvironmentTyping (lift_typing reduced) | born prod/sigT copy keys, as for typing's own lift_typing fields (pure keys 0-4) | new keys for these instantiations [I] |
| A2 lift_typing, ι refused | 8 | convSpec0 (both copies): conv_App q21, conv_Lambda q19, conv_Prod q17, conv_LetIn q18 | after ι: same as A | ι on a constructor-headed `judgment_` scrutinee. In `mvp_niota`, only the `cstr_node_type … == tInd … pparams` check fails [M, `iotadiag-z.txt`: ind, rel, univ, nargs true; node false; **node modulo δ true**]. The args have `t_.0[up(t.0)]` where pparams has the constant `t`. With scratch ι-modulo-δ (env `R191IU`), all 8 become class A [M, `t1-classes-iu.txt`] | small: ι up to δ in the node check. Whether the real generator meets this, or only my probe's reduction order does: not determined |
| B is_relevant / is_irrelevant | 12 | convSpec0 (both copies): conv_iota_rel q18, conv_iota_irrel q18, conv_fix q15, conv_quot_lift q29, conv_quot_ind q27, conv_PI q7 | `sigT.0[_, λs. prod.0[target…, eq …]]` (PCUICCumulativity) | same as A (prod/sigT keys), but a different instantiation (with `eq`) | new keys [I] |
| C nested convSpec0 | 16 | convSpec0 (both copies): conv_Case q25/q27 (ctor 12), conv_Fix q16 (14), conv_CoFix q16 (15), conv_fix_up q8 (39), conv_cofix_up q8 (40); 18: conv_ctx_inst_ass q10; 26: conv_prims_array q6/q7; 28: All2_cons q7 | `convSpec0.0` applied to the target λ, bare (4) or inside All2 (8), conv_ctx_inst (2) or All3 (2) | the convSpec0 copies already exist (ZCN keys 15/18), as do conv_ctx_inst (17) and All2 (27). **No All3 key** is in the ZCN key list | mostly routing to existing copies; All3 needs a new key [I] |
| C2 nested All_local_env | 2 | 20: case_side_info q12; 32: All2i_cons q13 | `All_local_env.0 (λ… lift_typing0 … CASE(#0))`: the match is on the container predicate's own bound judgment variable | the All_local_env copies (pure key 5, ZCN key 16) | routing [I]. Not the stuck-match arm |
| E fix obligation | 1 | 24: All_cons q4 | `up(prod.0[target… ob_lambda…, target… ob_pi…])` (PCUICFixObligation) | same as A | new key [I] |
| pure | 1 | typing ctor 14 type_Conv q8 | `convSpec0.0>λ⁴`: convSpec0 is not copied in pure | this is L itself | L |

The R189 grouping maps onto these classes as follows. Its "24 under stuck CASE" = A 16 + A2 8, with the 8 being the ones where ι refused. Its "34 under other nested inductives" ≈ B 12 + C 16 + D 5 + E 1. Its "2 other" = C2 2. (The R189 counts came from a depth-truncated printer, so the per-field mapping is approximate.)

**Answers to the brief's two questions.**
- **Is `ik_fixed` a misclassification? [I, from the M facts above]** No, not at the classifier level. On the raw term the classifier is right, because the field really is a container application. The gap is upstream: the copy generator does not reduce or route the second-generation copy fields (the copies of containers that appear inside the convSpec0 copies).
  - Once reduced, D gives plain rec fields.
  - A, A2, B, C, C2 and E give nested container occurrences. These need the existing born / copy-key machinery applied one generation deeper. Most of those container kinds already have ZCN keys.
  - At least three container instantiations have no key in the current 37: All3, the is_relevant `sigT`/`eq` instantiation, and the FixObligation `prod`.
  - No new *theory class* showed up. The one exception is ι modulo δ for A2, if the real pipeline hits it at all.
- **Are the 24 stuck-CASE fields the same machinery as the set-aside keys 16/28/29 arm? [M + I]** No.
  - In all 24, the CASE scrutinee is a constructor (`judgment_`) [M]. 16 reduce with plain ι and 8 reduce with ι modulo δ [M]. So the cheaper route the brief suggests is the right one: δι on the constructor-headed judgment, i.e. `lift_typing0`/`j_term` unfolds.
  - The keys 16/28/29 arm handles matches on non-constructor scrutinees, and it is not needed here [I].
  - The 2 C2 fields match on a bound variable *inside* a container predicate. That is container-parameter content, not a field-level stuck match [I].

Archive note. `t1cls.py` uses one label for A2 and C2: in `t1-classes-iu.txt`, the two "A2" rows left (bodies 20 and 32) are C2. The hook in `main.ml.txt` keeps them separate (`CASE:CASE(judgment` versus `CASE:CASE(#`). `t2-cumul.txt` and `t2-mt.txt` come from an earlier build. That build had a depth-truncated target test, which put body 32 in E and C2 inside A2. Its all-on lines are identical to those in `t2-run.txt`.

## T2: per-class upper-bound hacks (scratch, `hack-patch.txt`)

**How the hack works.** The env variable `R191C=<classes>` adds `|| hook` to `rocq_X_tau_field_okb`. The hook re-normalizes the field, determines its class as in T1 (the hook has no ι-modulo-δ, so A2 is kept separate), and accepts the field only if its class is enabled.

**Narrowness [M, `t2-fieldcounts2.txt`].** Failing fields with each single class on: NONE 60, D 55, A 44, A2 52, B 48, C 44, C2 58, E 59, all on 0. Each class accepts exactly its own fields, and the counts add up to 60.

**Cumulative, ZCN+H2+H3 [M, `t2-run.txt`, 1 round].**

| enabled | line |
|---|---|
| none, D, D+A, …, D+A+A2+B+C+C2 | `gate {7,12,25} | cert {} nkeys=37 keyfails={}` |
| all (D,A,A2,B,C,C2,E) | **`gate {7,12} | cert {} nkeys=37 keyfails={}`** |

- Gate 25 is a single conjunct (`tau_block_okb`), so it flips only when the last class is added.
- **Nothing new fails downstream** [M]: no new gate conjunct, no cert conjunct, and nkeys/keyfails are unchanged.
- In pure, `R191C=C` gives `gate {7,12} | cert {9}` [M]. Cert 9 is L.

**mt-rewrite probe [M, `t2-mt.txt`].** `R191M=<classes>` replaces each failing field in `bsh_mt` with its normalized, up-stripped form, via a hook in `mvp_bshare_bixk_n3_ix`. Every other gate and cert conjunct still passes.
- With all classes rewritten and accepted: `gate {7,12} | cert {}`.
- Not determined: whether the cert actually reads these mt fields at all.

**Timings [M, `t2-run.txt`, medians of 3 interleaved rounds, gate / cert].**

| configuration | gate | cert |
|---|---|---|
| r190 ty-tog ZCN+H2+H3 | 19.9 s | 11.7 s |
| r191 ZCN+H2+H3 (hooks off) | 19.7 s | 11.7 s |
| all classes hacked | 19.7 s | 11.6 s |
| all hacked + mt rewrite | 20.0 s | 11.7 s |
| pure | 15.7 s | 7.2 s |
| pure + C hacked | 15.6 s | 7.2 s |

The hook itself only runs on failing fields, so it costs essentially nothing. **These hacks do not create the second-generation copies or keys that a real implementation would add.** The cost of those (more keys, more `born_keys_okb` and stepchk work) is not measured.

## T3: what remains between the current theory and `typing` top accepted

Calibration for the [G] numbers. The last two built arms came in below their guesses:
- R188 (b), guessed 150-300, was built as +130/-4 (run 189).
- R188 (a), guessed 400-900, was built as +199 new lines plus +124/-20 (run 190).

| # | piece | closes | approved | evidence | lines | depends on |
|---|---|---|---|---|---|---|
| 1 | L core: let-in container for convSpec0, zeta image | cert 9, pure gate 25 field, origs part of gates 7/12 | **user decision pending** | simulated by ZCN [M]. Pure→ZCN cost +25% gate, +62% cert [M, this run: 15.7→19.7 s, 7.2→11.7 s; matches R188's +24%/+62%] | 1050-2250 [G, R181/R186/R187] | none |
| 2 | β-contraction in the zeta image | gate 15 | yes, conditional on L | hack H3 flips gate 15 [M, r189/r190, reproduced here] | 150-400 [G, R188/R189]. R189 options (b) and (c) are the alternatives | 1 |
| 3 | C2b (3 ctors in keys 15/18: 14 q11, 15 q11, 16 q10) | cert 21 | **no** | hack H2 → `cert {}` [M, r190, reproduced] | not sized on its own. R181's C1/C2a/C2b class total is 1250-2650 [G]. The 3-field slice was not determined | 1 (these fields exist only in convSpec0 copies) |
| 4 | gate 25 under L: second-generation copies | gate 25 | mostly existing approved machinery (container copy, born key, up-strip, δβι development). A2's ι-modulo-δ is closest to the approved "δ-developed comparison" class, but whether that class covers it is the user's call | **hack-confirmed as an upper bound for gate 25 only** [M]: all 7 classes → `gate {7,12}`, nothing new fails. New keys not built or measured | split below | 1 |
| 4a | D (5) | | | | 50-150 [G: routing plus the existing strip-up arm] | 1 |
| 4b | A + B + E (29): reduce lift_typing / is_relevant / FixObligation fields and key the prod/sigT instantiations | | | | 300-700 [G, analogue: R181 "generator" row 450-1100, scaled down because the key kinds exist] | 1 |
| 4c | A2 (8): ι modulo δ in the node check | | | | 100-300 [G]. Possibly 0 if the real generator keeps `t` folded (not determined) | 4b |
| 4d | C + C2 (18): route nested convSpec0 / All2 / conv_ctx_inst / All_local_env to existing copies; add an All3 key | | | | 200-500 [G] | 1, 3 (C2b also lives in the convSpec0 copies) [I] |
| 5 | cause C: gates 7/12 (kb, capb) | gates 7, 12 | C1 yes (δ-developed comparison). C2 **no** (NEW-A open constant-head membership / δ-aware conversion in the xoko oracle, R187 T3) | not hack-confirmed under ZCN. Gates 7/12 fail in every configuration of this run [M]. The diagnosis is from R186/R187 (pure) | C1 500-1200 [G, R186]. C2 1000-2000 [G, R181 NEW-A] | origs part needs 1 [R186] |

**Totals [G].**
- Pieces 1+2+4+5: about 3050-7250 lines, before C2b.
- Piece 4 alone (gate 25 under L): 650-1650 [G]. Part of it may already be inside the L estimate, because R189 counted gate 25 as "L itself"; the overlap was not determined.

**Unavoidable for `typing` [I].** In pure, cert 9 and the gate-25 field need L. Once L is in, its fallout has to be closed: gate 15 (piece 2 or one of its alternatives), cert 21 (piece 3 or an alternative), and gate 25 (piece 4). Gates 7/12 need piece 5 with or without L. So every row is unavoidable unless the scope is changed; only how 2 and 3 are done is open.

**Expected native time.**
- Measured upper bound for everything except gates 7/12, without the cost of new keys: **19.7 s gate / 11.6-11.7 s cert** [M], against pure 15.7 / 7.2 s.
- This already exceeds the +10% perf rule: +25% / +62%, all of it from L/ZCN [M].
- The cost of the extra second-generation keys from piece 4, and of piece 5, is not determined.

## Not determined
- Whether the real copy generator, extended to the second generation, reproduces my probe's normal forms. In particular, whether A2's δ mismatch occurs there.
- How many new keys piece 4 adds, whether the existing keys' instantiations match the nested occurrences, and what those keys cost in the cert (`born_keys_okb`) and in time.
- Whether cert reads the rewritten mt fields (the `R191M` probe changed no bit).
- Whether gate 25 under L closes independently of H2. All T2 runs had H2+H3 on. [I] says it does, because gate 25 reads only `tau_block_okb`.
- Whether gates 7/12 under ZCN still fail for exactly the R186/R187 reasons. The kb/capb/origs sub-conjuncts were not re-read in this run.
- The C2b slice size, and every line count in T3. All of them are guesses.
