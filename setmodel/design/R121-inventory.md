# Run 121, T0: complete inventory of what the acceptance refuses on the real block

Status of every number below: **recorder-only** (extracted OCaml, untrusted) unless tagged
[Rocq]. Table mode kb (`mvp_bshare_bixk_n3_k`), certified universe table of run 120
(383 pairs); uncertified universe queries are answered false. Oracle of the start
inventory: the run 120 one (`mvp_copy_dv9` / `mvp_copy_cvy9`, acceptance `gul10`/`gul11`).
Recorder sources and outputs: `design/upb-recorder/r121/` (`diag24.v` = the inventory,
`diag25.v` = per-argument beta diagnostic and the replaced-step conjuncts,
`out/inv_a.out`, `out/ivs_all.out`, `out/ba15.out`, `out/kkc_*.out`, `out/z_*.out`).

## 0. Decisions needed (read this first)

The list of run 120 (c1..c4) was **not closed**. The first-failure reports hid two more
classes, and one premise of the brief does not hold on the table.

- **D121-1 (class c2, `conv_iota_irrel`; the premise of task T2 is false).** In the block
  the acceptance reads, no constructor argument is let-bound. Entries 15 and 18 are keys on
  the *compiled* `convSpec0` block (`tg0 = mvp_compile Σ1 convSpec0 ..`, produced by the KK
  replaced step), and `mvp_compile` builds fields from the types only
  (`mvp_original_constructor`, `NestedMvpCompile.v:4203`): the five `let`s of
  `conv_iota_irrel` (positions 11 `predctx`, 12 `ptm`, 25 `cbty`, 27 `ci_br`, 28 `get_proj`
  of 29 [Rocq]) become assumptions, so `get_proj` is a *variable* in the conclusion index
  `iota_red 0 p (get_proj c) br` and no zeta-expanding lowering can remove it: the body is
  gone. A checker-side lowering as asked in T2 cannot be written against this block.
  Experiment (recorder, `ZETA=1`): with `convSpec0` zeta-expanded *before* the compile
  (`NestedMvpZeta.mvp_zeta_block`, today applied to the top block only),
  `conv_iota_irrel` has 24 arguments, the lowering test passes, and the instance check of
  the expanded index then fails because the annotated inference returns `None` on it
  (`iota_red 0 p (List.rev (make_projections ..)) br`, a 31 KB term; which sub-term is not
  determined). So zeta alone moves c2, it does not close it.
  Options: (a) source: declare `ci_br` and `get_proj` before the `=s` premise or state the
  index through a definition (outside `setmodel/`); (b) zeta pre-pass on replaced
  containers (changes the compiled block `tg0`, see D121-2) plus making the expanded index
  inferable; (c) keep the let bodies in the compiled block (compiler and model change).
- **D121-2 (new class c5: the replaced step of `convSpec0` itself was never measured and
  is refused).** The born route is taken for the top block only; `convSpec0` goes through
  the old capture gate `mvp_kk_stepb` → `mvp_nested_cap_okb`
  (`NestedMvpMutualizeKKEnv.v:57`, `ModelNestedEnv.v:540`). On `convSpec0` (1 body,
  45 constructors, 5 parameters, 11 let-bound fields): `mvp_source_shapeb` false (lets),
  `mvp_source_okb` false, `mvp_block_okb` false (`ind_npars_rec` 4 vs 5 parameters),
  `mvp_fields_okb` false, `mvp_copies_validb` false; true: fresh, parameters are
  assumptions, monomorphic, `mvp_indexed_capb`, `mvp_s2_keys_okb`, `mvp_tbl_fok`; not
  evaluated (long): `mvp_order_capb`, `mvp_copy_sorts_okb`, `mvp_copy_capb`,
  `mvp_deps_capb` and the functor conjuncts. After a zeta pre-pass: `source_shapeb` and
  `source_okb` true, the other three still false. So even with the acceptance true on the
  typing block, the environment `d′` under it is not accepted by the present gate. This is
  a model/translation question (how `convSpec0` is compiled and linked back to Σ), not a
  checker arm: born route for replaced containers too, or a zeta pass plus a non-uniform
  parameter treatment in the old route.
- **D121-3 (new class c6: open beta arguments, 6 fields per entry on 15 and 18).** The
  open-argument oracle is wired inside the gate file (`mvp_beta_xokw` in
  `mvp_beta_fieldb_w`, `NestedMvpTarget.v:7383`). Closing c6 needs a parametrised copy of
  the `_w` beta family up to the cap and key checks (additive), with (c6a) a
  projection-aware level test and inference in `mvp_xoko_g`, and (c6b) a finer
  strengthening than the prefix drop `mvp_xo_drop_g`. Approve this additive family?
- Carried over unchanged: D120-3 (c3, approved, see section 3), D120-4 (c4), D120-5,
  D120-6, D119-5, D113-1, D112-3..6, D110-1/2, D99-2.

## 1. Method

`diag24.v` evaluates, for an entry of the born table, every sub-check of every conjunct of
`mvp_born_okb_gulx` independently (it does not stop at the first failure, and the instance
checks continue after a failing position). One line per failing
(entry, constructor, field, sub-check). Sub-check codes: `capS.*` = the cap conjunct in the
arm `ue = Some L` (the arm `ue = None`, `capN.*`, fails on all 78 entries by design: the
cap is `if capN then true else capS`); `ct.*` = constructors-lead conjunct; `key.*` = key
check read at `bsh_mt`; `allb` = born fields. `*.lead.lower.idxN` = `mvp_lower_okb` on
conclusion index N; `*.lead.inst.posN` = instance check at position N;
`*.beta.fieldb_w` = `mvp_beta_fieldb_w`; `*.beta.blead.*` = the lead side of the beta
check (`mvp_blead_gb`); `ct.beta_after_born` = first conjunct of `mvp_born_leadb_gx`.
Continuation rows (`afterzeta.*`, `cont.beta_bornaware.*`) re-evaluate a check past a
known obstacle and are not counted.

## 2. Summary over the 78 entries (start of run 121)

| conjunct | failing entries |
|---|---|
| closure, born fields (`allb`), constructors reduce, cons, copies valid, recb, origs, raw args | none |
| cap (`capS`) | 11 15 18 |
| constructors lead | 15 18 |
| key check (beta sub-check; order, s2, nu, npars pass) | 11 15 18 |

Entry 11 = `All_def_type_c` (old copy, 2 captures). Entries 15 (old) and 18 (new) = the
same key on the compiled `convSpec0` block (2 captures, 52 constructors in the copy view).
This agrees with the Rocq probe P24 of run 120.

## 3. Rows by root-cause class (start)

91 counted rows (plus 134 rows of the `capN` arm and 18 continuation rows; 243 lines).

| class | entries | rows | constructors / fields | sub-checks |
|---|---|---|---|---|
| c1 delta under a lift | 11 | 3 | `All_def_type_c_cons`, conclusion index 0 | `capS.lead.inst.pos0`, `capS.beta.blead.inst.pos0`, `key.beta.blead.inst.pos0` |
| c2 index mentions a late argument | 15 18 | 6 (3+3) | `conv_iota_irrel`, conclusion index 1 | `capS.lead.lower.idx1`, `capS.beta.blead.lower.idx1`, `key.beta.blead.lower.idx1` |
| c3 beta field after a born field | 15 18 | 58 (29+29) | 12 constructors, 29 fields (list below) | `ct.beta_after_born` |
| c6 open beta argument (NEW) | 15 18 | 24 (12+12) | 6 fields of 4 constructors | `capS.beta.fieldb_w`, `key.beta.fieldb_w` |
| c4 `hcpsa` | (hypothesis, not a conjunct) | – | all 16 old entries | syntactic copy-sort test |
| c5 replaced step of `convSpec0` (NEW) | (environment below the block) | – | whole block | 5 conjuncts false, 4+ not evaluated |

- **c1.** The index `d :: mfix` is checked twice against a type with `Sort.t` under a
  lift: its tail (declared `mfixpoint (tUp _ _ Sort.t) term`, expected
  `list (def (Sort.t_ ..) term)`) and then the whole index (inferred
  `list (def (Sort.t_ ..) term)`, expected `mfixpoint (tUp _ _ Sort.t) term`) [Rocq, fast
  probes]. Run 120 saw only the first. Both need one delta step of `Sort.t` under the
  lift, on the inferred side and on the expected side. Fixed by T1 (`mvp_cv_d10`).
- **c2.** See D121-1. Constructor data: 29 arguments, lead 26, recursive premise 26,
  born fields 18 20 21 26, beta fields 17 19 22; the index mentions `Rel 0`.
- **c3.** Fields (constructor: positions): `conv_Case`: 23 24 30; `conv_beta`: 13 14 15
  16; `conv_zeta`: 8 9; `conv_iota_rel`: 22 25; `conv_iota_irrel`: 19 22;
  `conv_quot_lift`: 28 29; `conv_quot_ind`: 26 27; `conv_η_fun`: 8 9 10; `conv_up_Prod`: 7;
  `conv_up_dom`: 7 8; `conv_upA_beta`: 15 16 18 19; `conv_Construct_irr`: 21 22.
  Continuation with a born-aware field-domain list (dummy domain at born positions): the
  beta field check gives the same result as today on every one of these fields (the only
  failing ones are the six of c6), so no beta field of `convSpec0` uses a born field as a
  witness. The generalisation D120-3 is sufficient for c3.
- **c6 (new).** Fields `conv_fix` 12, `conv_delta` 5, `conv_quot_lift` 26 and 29,
  `conv_quot_ind` 24 and 27: the beta redex is found, single, the reduct is the typing
  target, but `mvp_beta_okb` refuses one argument of the spine that is an open
  non-variable term (7 arguments in total; all have equal domains, `aok` true, non
  propositional sorts). Stage reached in `mvp_xoko_g` (same with the conversion of run 52,
  `mvp_cv_d2`, `d9`, `d10`: the conversion strength is not the cause):
  - c6a, 5 arguments (`conv_fix` 12, `conv_quot_lift` 26/29, `conv_quot_ind` 24/27): the
    argument is or contains a projection `tProj app_annot_ ..`; the level test
    `mvp_levels_xb` (`NestedMvpInfer.v:1395`) has no `tProj` case. What the later stages
    (context check, inference of a projection with `mvp_infer_cv`) answer is measured in
    section 5.
  - c6b, 2 arguments (`conv_delta` 5: `tConst c u` and the instantiated body): not
    lowerable; `mvp_xo_drop_g` drops a prefix of 2 domains because domain 1 is not
    accepted by `mvp_wfu`, and the argument mentions variable 0.
  Run 120 attributed the beta failure of the key check on 15/18 to c2 and c3 only.
- **c4.** `mvp_cap_sorts_okb` (syntactic) is false on all 78 entries, in particular on the
  16 old ones, in mode kb; the oracle version `mvp_cap_sorts_okb_u` is true on 74 and
  false on 11 12 23 24 with the present certified table (uncertified pairs, to re-measure
  after re-certification). So `hcpsa` is still false on the originals route in mode kb.
- **c5.** See D121-2.

## 4. What is closed by which task

| class | task | state after run 121 |
|---|---|---|
| c1 | T1 | see the run 121 block of the handoff |
| c2 | T2 | premise false; decision D121-1 |
| c3 | T3 | approved; independent of c2, c5, c6 |
| c4 | T4 | (i) approved, (ii) measured: still false |
| c5 | – | decision D121-2 |
| c6 | – | decision D121-3 |

## 5. Addendum: the inventory repeated at the end of the run

Recorder only (untrusted), table in mode kb, universe table re-certified to a fixed point
(384 pairs: rounds a1 = 1 true + 1 false pair, a2 = no new pair), conversion oracle
`mvp_cv_d10` (run 121, T1).  Outputs: `design/upb-recorder/r121/out/f_*.out`.

Summary over the 78 entries: `capS` FAIL on 15 18; `ctorslead` FAIL on 15 18; `key.beta` (read
at `bsh_mt`) FAIL on 15 18; everything else passes on all 78.  **Entry 11 passes every
conjunct** (recorder; the Rocq probe P25 is the verified statement, see the handoff).

| class | rows at start | rows at end | entries | status |
|---|---|---|---|---|
| c1 `Sort.t` unfolded | 3 | 0 | 11 | closed by `mvp_cv_d10` (T1) |
| c2 `conv_iota_irrel` index | 6 | 6 | 15 18 | decision D121-1 |
| c3 beta field after a born field | 58 | 58 | 15 18 | T3 step (a) proved; step (b) proved up to the born constructor theorem (`born_ctor_typed_gb_mtb`, with `mvp_beta_key_okb_gb` and `mvp_born_leadb_x2`); recorder: the lead check without its first conjunct passes on all 78 entries, so these 58 rows are exactly that conjunct; the acceptance chain above the constructor theorem is not built, so the rows remain for the committed acceptance |
| c6 open beta arguments | 24 | 24 | 15 18 | decision D121-3; see below |
| total (counted rows) | 91 | 88 | | |
| c4 `hcpsa` (not a row of the acceptance) | — | — | all | syntactic `mvp_cap_sorts_okb` false on 78/78; oracle form `mvp_cap_sorts_okb_u` true on 74, false on 11 12 (old) and 23 24 (new) at the fixed point |
| c5 replaced step of `convSpec0` (not a row of the acceptance) | — | — | — | decision D121-2 |

Rows of the irrelevant `ue = None` arm (`capN.*`, 132 at the end) and continuation rows are
not counted, as at the start.

c6 in detail (per entry, identical on 15 and 18; 7 refused arguments in 6 fields, each field
counted once in the cap and once in the key check).  The recorder replayed the open-argument
oracle with a projection-aware level test (`mvp_levels_xb` plus a `tProj` case) and the
projection-aware inference `mvp_check_cvpi` at the last stage:

| field | argument | stage reached today | with the projection-aware variant |
|---|---|---|---|
| `conv_fix` 12 | arg 2 `Proj(app_annot_ …)` | 7 (level test refuses `tProj`) | passes |
| `conv_quot_lift` 26 | arg 2 | 7 | passes |
| `conv_quot_lift` 29 | arg 2 | 7 | passes |
| `conv_quot_ind` 24 | arg 2 | 7 | passes |
| `conv_quot_ind` 27 | arg 2 | 7 | passes |
| `conv_delta` 5 | arg 2, arg 3 | 1 (not lowerable: `mvp_xo_drop_g` drops 2 domains, `doms[1]` is not `mvp_wfu`) | unchanged |

So c6a (5 arguments) is closed by one additive arm whose two ingredients are known
(recorder-only); c6b (`conv_delta`, 2 arguments) needs a finer strengthening.

Experiment for D121-1 (recorder, `ZETA=1`: `convSpec0` zeta-expanded by `mvp_zeta_block`
before the KK compile): still 78 entries, same failing summary; `conv_iota_irrel` has 24
arguments and its index is lowerable, but the instance check of the expanded index
(`iota_red 0 p (List.rev (make_projections …)) br`, a 31 KB term) fails because the
annotated inference returns `None` on it (cause not determined).  Zeta alone does not
close c2.
