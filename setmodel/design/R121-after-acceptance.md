# Run 121 — T5: from "the acceptance is true on the real block" to "`mvp_env_okb_n` accepts `typing`"

Reading and analysis only.  Every link below gives: what exists (file, theorem, hypotheses),
what is missing, an honest size estimate, and what it depends on.  "Routine" means: the
statement is known and the proof follows an existing pattern in the development; "design"
means that a choice has to be made before any line is written.  Sizes are lines of Rocq.

The inventory of what still makes the acceptance false is `R121-inventory.md` (classes c1–c6).
This document starts where that one stops, but §0 recalls the prerequisites, because three of
them (c2, c5, c6) are not checker extensions of the kind done in runs 113–121.

## 0. Prerequisite: the acceptance is true (not reached in run 121)

| class | status after run 121 | what is left | size |
|---|---|---|---|
| c1 entry 11 (`Sort.t` unfolded) | arm `mvp_cv_d10` proved (`NestedMvpConvD10.v`), acceptance `mvp_born_okb_gul12/gul13` (`NestedMvpBornL11.v`) | nothing in the theory; table re-certification | done |
| c3 beta field after a born field (15, 18; 29 fields in 12 ctors) | step (a): `copy_fields_typed_gbl` over an abstract field-domain list and guard (`NestedMvpCtorTyping.v`) | step (b) up to the constructor, done after this table was written: `mvp_beta_fdl_b`, `copy_fields_typed_gbb`, `copy_ncc_typed_genl`/`genb`, `mvp_beta_fieldsb_wlb`, `mvp_beta_key_okb_gb`, `mvp_born_leadb_x2`, `born_ctor_typed_gb_mtl`, `born_ctor_typed_gb_mtb` (`NestedMvpBornFields.v`, `NestedMvpBornCtorB.v`); remaining: the n3 form of the lead check without conjunct 1, the call sites of `NestedMvpBornMt.v` over `born_ctor_typed_gb_mtb`, key check + acceptance + consumers, measurement | 300–500, routine, 3–5 h |
| c6 open beta arguments (15, 18; 6 fields, 7 arguments) | diagnosed (new class) | c6a: projection-aware level test and inference in the open-argument oracle (`mvp_xoko_g`), 5 arguments; c6b: `conv_delta` field 5, finer strengthening than `mvp_xo_drop_g`, 2 arguments.  `mvp_beta_xokw` is called inside `mvp_beta_fieldb_w` (gate file): needs an additive parametrised copy of the `_w` family (fieldb, fieldsb, key check, cap) and of its model-side lemmas (`tau_xoko_mem`, `tau_xokw_mem`) | 600–1000; c6a routine, c6b small design question (which prefix of the domains may be kept); D121-3 |
| c2 `conv_iota_irrel` (15, 18) | premise of T2 refuted: in the compiled block the trailing lets are assumptions | design decision D121-1 (zeta pre-pass on replaced containers + inferable expanded index, or keep let bodies in the compiled block, or reorder the source) | open design; ≥ 500 whichever option |
| c5 replaced step of `convSpec0` | measured for the first time: `mvp_nested_cap_okb` false (`source_shapeb`, `block_okb`, `fields_okb`, `copies_validb`) | design decision D121-2 (see link L7) | open design |
| c4 `hcpsa` | copy route: removable (approved, not done); originals route: still false on the real table | T4 (i) mechanical, ~100 lemmas, 26 files to retime; (ii) restate `mvp_original_field` / `orig_occ_typed_g` over `mvp_cap_sort_u` | (i) 150 edits, routine; (ii) 200–400, small design question |

## 1. The chain

Notation: Σ1 = environment before `convSpec0`; d′ = `(mvp_mutualize_kk cs rest).1` (KK
translation of the rest, containing the compiled block `tg0` of `convSpec0`); md′ = the top
block `typing` renamed (`mvp_kk_ren`) and zeta'd; `b` = born table
`mvp_bshare_bixk_n3_k`; `mt` = born block; Σ″ = `(kn, md′) :: (tg, mt) :: d′`.

### L1. One acceptance predicate (consolidation)

- Exists: the generic `mvp_born_okb_gulx sb Σ kn target md acb icv lic lsc kb Lf lk oki cv b`
  (`NestedMvpBornLx.v`), of which gul9/10/10b/12/12b are instances; lazy disjunctions
  gul11, gul13; `_of_` lemmas and `mvp_born_okb_gul13_inv`; generic monotonicity in the
  oracles (`NestedMvpBornL10.v`, Sections `MonoCv`, `MonoAcc`); argument check
  `mvp_args_capb_n15`; conversion `mvp_cv_d10`.
- Missing: nothing mathematical.  The final predicate should be defined ONCE, after c2/c3/c6
  are closed, as `mvp_born_okb_gulx` at the last oracles with the key check read at `bsh_mt`
  (the `b` forms: `gul12b`); the lazy `if old then true else new` towers (gul8…gul13,
  n5…n15, d2…d10) are needed only where an old acceptance is already consumed, which is
  nowhere in the gate.  Recommended: keep the towers as they are (they are proved) and name
  the top `mvp_born_okb_final`, with one lemma `mvp_born_okb_final_inv` returning the eight
  conjuncts at the final oracles.
- Size: 60–100, routine.  Depends on: c2/c3/c6 arms existing.

### L2. Acceptance ⇒ every constructor of the born block is typed

- Exists: `born_ctor_any_typed_lv11(_mt)`, `born_ctor_typed_lv11(_mt)`,
  `born_ctor_idx_any_lv11(_mt)` (`NestedMvpBornL11.v`), instances of `born_ctor_any_typed`
  (`NestedMvpBornOld.v:168`) / `born_ctor_any_typed_mt` (`NestedMvpBornMt.v:208`).  Their
  hypotheses are the per-conjunct facts (`ik keys T`, cap, lead, key checks) plus the
  section context of `NestedMvpCtorTyping.v`, which contains `hcpsa` (c4).
- Missing: (i) `hcpsa` removed from the copy route (T4 i) and discharged or restated on the
  originals route (T4 ii); (ii) a body-level theorem in the style of
  `mvp_born_bodies_check` (`NestedMvpBornBody.v:416`) taking the FINAL acceptance at the
  table `mvp_bshare_bixk_n3_k`: today `mvp_born_copy_body_check`, `mvp_born_copies_valid`,
  `mvp_born_originals_valid`, `mvp_born_params_valid`, `mvp_born_itargetb` all take
  `hok : mvp_born_okb_bsh D kn target md b` with `b := mvp_bshare …` (old acceptance, old
  table).
- Size: (ii) 300–500, routine (re-run the proofs of `NestedMvpBornBody.v` with the new
  consumers; the table is abstract in most lemmas).  Depends on: L1, c4.

### L3. Born-env step theorem at the new acceptance

- Exists: `mvp_born_target_environment` (`NestedMvpBornBody.v:443`) and
  `nested_target_step_born_env` (`ModelNestedBornStep.v:17`).  Hypotheses: wf Σ0,
  `accepts_production_positivity pc`, `on_udecl`, fresh `kn`/`target`, `on_inductive kn md`,
  `mvp_source_okb md`, `mvp_block_okb md`, parameters are assumptions, `mvp_indexed_capb`,
  `mvp_fields_okb`, `mvp_order_capb`, `mvp_copy_sorts_okb`, `mvp_caps_okb`, `mvp_deps_gokb`,
  and `mvp_born_okb_bsh rest kn target md (mvp_bshare rest kn target md)`.  Conclusion: wf of
  `(target, mt) :: rest`, `on_inductive target mt`, supported/plain, `iblock_shape`.
- Missing: the same theorem with (a) the final acceptance at `mvp_bshare_bixk_n3_k`
  (the bixk-table bridge `mvp_bixk_capsb`, `NestedMvpBornIxK.v:231`, open since run 99);
  (b) WITHOUT the old-chain hypotheses that are false on the real top block: run 82/83
  measured on the zeta'd `typing` block `mvp_fields_okb` false (4 rows), `mvp_order_capb`
  false, `mvp_deps_capb` false, `mvp_copy_sorts_okb` / `mvp_caps_okb` not finished in
  2700 s.  Each use of these in `NestedMvpBornBody.v` (`hord`, `hsorts`, `hcaps`, `hdeps`,
  `hfo`) has to be replaced by the corresponding conjunct of the acceptance (order =
  `mvp_order_gb` in the key check; sorts = `mvp_cap_sorts_okb_u`; deps/fields = the born
  `allb` and `itargetb` facts).
- Size: 500–900.  (a) routine; (b) contains one real question: `mvp_born_itargetb` needs
  `mvp_fields_okb` and `mvp_deps_gokb` to prove the positivity side (`itargetb`) of the born
  block — whether the born acceptance already implies it has NOT been checked.  Depends on:
  L2.

### L3b. Lifted fields in the born block (what is left of D99: emission of `nfu_up`)

- Exists (run 103, D99-1): `mpos_up` in `ModelRecursive.v`, `SupportedPositivityUp.v`
  (`prod_ind_shape_u`, `plain_tel_u`), `ModelNestedPosUp.v` (`nested_constructor_view_u`
  with `nfu_up` fields, `specialized_constructor_model_telescope_u`): the model side
  accepts a constructor with lifted fields.
- Missing: the born block `mt` is built by `nested_declaration_block` from
  `nested_field_view` (no `nfu_up`), and `mvp_born_target_environment` concludes
  `supported_decl`/`plain_decl`/`iblock_shape` for that block.  The new acceptance accepts
  born fields under lifts (arms n3u…n15).  It has not been checked whether the block that
  the born compiler emits for those fields is still `supported`/`plain` in the old sense
  (then nothing is missing) or needs the `_u` views (then `nested_declaration_block`,
  the body check and `realized_cons_block` must be instantiated at the `_u` view).
- Size: 0 or 300–700; one measurement decides (evaluate `supported_decl`-side booleans on
  the born block of the real table in the recorder).  Not done in run 121.

### L4. The universe table inside the theorem (certified oracle)

- Exists: `mvp_tab_certw` (`NestedMvpOrcTab.v:79`), `mvp_up_tabw_sound` (:82): a table
  certified by the kernel-side check gives `mvp_up_sound`; the gate-side consistency
  theorems already take a table (`checked_consistency_gen_nu`, `checked_empty_inductive_nu`,
  `NestedEnvConsistency.v:214/225`, arguments `pairs tbl ncs`).
- Missing: the final list of pairs as a Rocq definition next to the gate tests (today: 383
  pairs in the recorder's `cert.txt` + the pairs added in run 121), and the statement that
  the acceptance is evaluated with `mvp_orc_tab` of exactly that list.
- Size: 50 + the data.  Routine.  Cost: certifying the table is a few minutes of
  `vm_compute`; it is NOT part of the gate evaluation if stated as a separate boolean
  hypothesis `mvp_tab_certw … = true` (as `_nu` does).

### L5. Model of the born block (realisation)

- Exists: `mvp_kkb_step` (`ModelNestedKKBorn.v:85`) = `nested_target_step_born_env` +
  `G.realized_cons_block`; `mvp_kkb_top_wf` (:57); `mvp_kkb_env_model` (:121): from
  `mvp_kk_envb univs retro cs ((kn, md) :: pre) base`, the old-chain checks and
  `mvp_born_okb_bsh`, concludes wf (at `mvp_true_pc`) of Σ″ and a realised model `g` of
  `(tg, mt) :: d′` with `iblock_shape`.
- Missing: restate over L3 (mechanical once L3 exists: the proof is two applications).
- Size: 80–150, routine.  Depends on: L3, L7 (the hypothesis `mvp_kk_envb` on d′).

### L6. `kn` itself: container ⊆ copy and ⊇ (aliasing)

- Exists: `born_copy_fwd` (`ModelNestedBornReal.v:265`), `born_copy_img_fwd` (:282): the
  image of a born copy is included in the container's interpretation (⊆).  The top block
  `kn` (which nests through the replaced name) is to be modelled by aliasing
  `g(kn, i) := g(tg, i)`.
- Missing: the converse inclusion (⊇), i.e. `tau_img … j (cs ++ Is) ≡ iblock_original g
  (kc k) b (uc k) v (Kf k cs) Is`; planned proof: lexicographic induction (born-key order,
  then `iblock_least` of the plain container).  Then `realized` for the `kn` declaration
  from the alias (constructors of `kn` typed in Σ″ and interpreted through `tg`).
- Size: ⊇ 600–1200, NOT routine (the induction measure across born keys has never been
  written; this is the main open mathematical item of the model side).  Alias step
  200–400, routine after ⊇.  Depends on: L5.  Open question: with the copy sorts as they
  are on the real table (18 old born copies have the container sort, D119-5), is copy =
  container still the right statement, or copy ≅ container up to the sort lift?  This must
  be answered before starting.

### L7. The rest of the environment: `mvp_kk_envb` on d′ (includes NEW class c5)

- Exists: `mvp_kk_env_model` (`NestedMvpMutualizeKKEnv.v:192`): needs `mvp_kk_lastb`,
  wf/extends/realised base, wf + `axiom_free` decls, and
  `mvp_kk_envb univs retro cs ((kn, dtop) :: pre) base`, whose per-step boolean
  `mvp_kk_stepb` asks, for every inductive, fresh ∧ `mvp_s2_keys_okb` ∧ `mvp_closedb` ∧
  `mvp_tbl_fok` ∧ `mvp_nested_cap_okb`.
- Missing: on the replaced container `convSpec0` this boolean is FALSE (run 121, recorder):
  let-bound fields (11), `mvp_block_okb` (`ind_npars_rec` 4 vs 5 parameters), `mvp_fields_okb`,
  `mvp_copies_validb`; four conjuncts not evaluated.  So the compiled block `tg0` of
  `convSpec0` is in d′ without any theorem that d′ is well-formed or has a model; the
  handoff (run 80) already notes "the model of convSpec0 in Σ′ is NOT built".  Options
  (D121-2): (A) treat `convSpec0` by the born path too (it is a nested block whose
  containers are plain): needs the born acceptance on a second block, with its own table
  and probe; (B) relax the old capture gate for a replaced step (non-uniform parameter,
  zeta pre-pass, `fields_okb`/`copies_validb` causes still to be diagnosed); (C) change the
  source (`PCUICCumulativitySpec.v`) so that `convSpec0` fits — outside `setmodel/`.
- Size: not estimable before the decision; (A) is at least the size of what was done for
  `typing` in the checker (no new theory, a new measurement campaign); (B) ≥ 500 with open
  causes.  This link is independent of L1–L6 and can be worked in parallel.

### L8. Link back to Σ (the user-facing statement is about the original environment)

- Exists: `mvp_kkb_top_wf`, the KK step theorems (wf/extends of the translated environment),
  `checked_model_n`, `checked_consistency_gen_n(u)`, `checked_empty_inductive_n(u)`
  (`NestedEnvConsistency.v:176–225`, not to be edited) which follow the arms of
  `mvp_env_okb_n` through `genv_checked_n`.
- Missing: an arm of `genv_checked_n` for the born top step: from the model of Σ″ to the
  statement about the source environment (typing in Σ implies typing in Σ″ under the
  renaming ρ; consistency is then inherited).  The existing arms do this for the old
  capture path (`mvp_nested_f_okb` etc.); the born arm needs the same three facts
  (translation preserves typing, the model of the translated environment, the empty type
  stays empty) with the born block in place of the compiled one.
- Size: 300–600, routine by analogy with the `fplitbdergyaf` arm, provided L5–L7 give the
  same shape of conclusion (wf + realised + `iblock_shape`).  Depends on: L5, L6, L7.

### L9. Wiring in the gate; the two-pass compile switch (D99-2)

- Exists: `mvp_env_okb_n` (`ModelNestedEnv.v:8004`) is a lazy chain of arms
  (`mvp_block_okb_n_r22 || mvp_nested_f_okb || mvp_nested_fc_okb`, then `fu fs fw fp fr
  fplitbder frlitbder fpl frl fplc frlc fplitbdergyaf frlitbdergyaf`).
- Missing: (i) a last arm `if <all old arms> then true else mvp_kkb_envb …` evaluating, on
  a declaration that nests through a replaced name, the KK translation, the table and the
  final acceptance.  The arm must be added in a NEW file wrapping `mvp_env_okb_n`
  (`mvp_env_okb_nb := if mvp_env_okb_n … then true else …`), since `ModelNestedEnv.v` and
  the consistency file are frozen; the theorems of `NestedEnvConsistency.v` are then
  re-stated for `_nb` in a new file.  The live arms keep their computation by construction.
  (ii) D99-2 as written in run 99 (two-pass compile: captures before arguments, in
  `mvp_arg_k/c` of `NestedMvpCompile.v`): run 103 measured that re-sourcing fixes 2 of the
  31 lift-headed arguments only, and since run 115–120 the raw-argument conjunct passes on
  all 78 entries with `mvp_args_capb_n15` on the mode-kb table (P24).  So the switch is NOT
  needed for the acceptance any more; what remains of D99 is the emission side (link L3b).
  Proposal: close D99-2 as "not needed", confirm D120-5 (mode kb is the wired table).
- Size: 200–400, routine.  Depends on: L8.

### L10. Cost of evaluating the acceptance in the gate

- Measured: P24 (run 120) evaluates the acceptance conjuncts in 6258 s, 6.3 GB; the present
  gate evaluation is about 102 s; building Σ′ alone is 103 s (mostly the compile of
  `convSpec0`).  The recorder (extracted OCaml) evaluates all conjuncts on the 78 entries in a few minutes, so
  the cost is `vm_compute` on large terms and repeated work (each of the ~25 probe components
  recomputes `prep`; the inventory conjuncts recompute the same inference per arm of the
  lazy towers), not the algorithm.
- Missing: (i) a profile per conjunct in Rocq (never done: P24 measures the sum); (ii) the
  lazy towers gulN/nN/dN evaluate the failing old arms first on the three hard entries —
  the final predicate (L1) should call the last arm directly; (iii) sharing of the table
  and of `prep` across conjuncts (`let`-bound once).
- Constraint: the present gate time must not change.  Since the new arm is evaluated only
  when all old arms fail (L9), the existing tests are unaffected by construction; the
  `typing` test itself is NEW and will cost what the acceptance costs.  Realistic target
  after (ii)–(iii): 15–30 minutes and < 8 GB for the `typing` test — to be kept OUT of
  `ModelNestedEnvTests.v` (frozen), in a separate test file not built by default.
- Size: 100–200 of restructuring, routine; one decision: is a test of that duration
  acceptable in the default build (D121-4)?

### L11. The final switch

- `mvp_env_okb_nb` accepts the elaborated `typing` block: one `vm_compute` test (L10), then
  `checked_consistency_gen_nu`-style theorem instantiated on it.  No further proof.
- Depends on: everything above, and on §0.

## 2. Summary

| link | exists | missing | size | kind |
|---|---|---|---|---|
| §0 c3 (b) | `copy_fields_typed_gbl`, `copy_fields_typed_gbb`, `copy_ncc_typed_genb`, `mvp_beta_key_okb_gb`, `mvp_born_leadb_x2`, `born_ctor_typed_gb_mtb` (added after this document was first committed) | acceptance chain above the born constructor theorem | 300–500 | routine |
| §0 c6 | diagnosis | parametrised `_w` family + projection-aware oracle | 600–1000 | routine + small design (c6b) |
| §0 c2 | diagnosis | D121-1 | ≥ 500 | **design** |
| §0 c4 | diagnosis, approval for (i) | T4 (i), (ii) | 150 edits + 200–400 | routine / small design |
| L1 | generic `gulx`, towers | final name + inversion | 60–100 | routine |
| L2 | per-constructor consumers | body-level theorems at the final acceptance | 300–500 | routine |
| L3 | born-env theorem at the old acceptance | new acceptance, drop old-chain hypotheses | 500–900 | routine + one unchecked point (`itargetb`) |
| L3b | D99-1 model side | emission of lifted fields in the born block | 0 or 300–700 | one measurement decides |
| L4 | `mvp_tab_certw`, `_nu` theorems | table as data | 50 + data | routine |
| L5 | `mvp_kkb_step`, `mvp_kkb_env_model` | restate over L3 | 80–150 | routine |
| L6 | ⊆ (`born_copy_fwd`) | ⊇ and alias of `kn` | 800–1600 | **open** (induction measure; copy sort) |
| L7 | `mvp_kk_env_model` | replaced step of `convSpec0` (c5) | not estimable | **design** (D121-2) |
| L8 | old-path arms of `genv_checked_n` | born arm | 300–600 | routine |
| L9 | lazy gate chain | wrapper gate `_nb` + restated consistency theorems | 200–400 | routine |
| L10 | P24 = 6258 s | restructure evaluation, separate test file | 100–200 | routine + decision D121-4 |
| L11 | — | one test | — | — |

Total of the routine part: about 2 800–4 900 lines.  Three items are not routine and decide
whether the chain closes at all: **c2/D121-1** (the compiled container loses let bodies),
**L7/D121-2** (the container `convSpec0` itself is not accepted by any gate), **L6** (copy ⊇
container).  None of the three is a universe or conversion question of the kind closed in
runs 113–121; the runs since 113 have been converging on the acceptance of the *top* block
only, and run 121 shows that this is one of four independent fronts.

## 3. Status after run 123 (2026-11-25), link by link

Run 123 built what is additive above the acceptance and measured the rest.  Details,
statements and numbers: `NESTED_MODEL_HANDOFF.md`, run 123 block.  The estimate of L2 in §1–§2
was wrong; the table below replaces the rows L1–L11 of §2.

| link | state after run 123 | what is left | revised size | kind |
|---|---|---|---|---|
| L1 | done: `mvp_born_okb_final`, `_inv`, `_of`, `_entry`, `_key`, `_copy` (`NestedMvpBornFinal.v`) | — | — | — |
| L2 | NOT done; isolated as the named premise `mvp_born_final_bodies` | L2a the typing chain at the oracle sort test (`mvp_cap_sort_u`); L2b at the fixed-field sort of the `n2` compile; L2c the born lift (`copy_born_ok` at the lifted sort; void on `typing`); L2d the bixk-table bridge; L2e the originals' annotations of fields into a copy | L2a + L2b: a generalisation of Section Copy of `NestedMvpCtorTyping.v` (3700 lines) and of the 32 files that mention the lifted-sort functions (254 occurrences); L2d 300–600; L2e 200–400 | **decision D123-1**, then several runs |
| L3 | done conditionally on L2: `nested_target_step_born_final` (`NestedMvpBornFinalStep.v`), no old-chain hypothesis; `itargetb` settled (copies half from the acceptance, originals half the boolean `mvp_born_origs_itargetb`) | nothing of its own | — | — |
| L3b | measured: 0 of 179 born fields of `typing` take the lift arm | nothing for `typing`; in general part of L2c | 0 | — |
| L4 | done as data: `cert397.txt`, the oracle of `tests-long/` | the soundness instance of the table (`mvp_tab_certw`) at the use site (L9/L11) | 50 | routine |
| L5 | done conditionally on L2: `mvp_kkb_step_final`, `mvp_kkb_env_model_final` (`ModelNestedKKBornFinal.v`) | — | — | — |
| L6 | not built; it is the field `kbc_tau` of `mvp_kkb_cert` | as in `R122-L6.md` §4.3 items 7–10, PLUS the block equations of Section NewIndG (`ModelNestedTauNewIndG.v`) on the emitted block: that section is stated for the flat keys and requires `mvp_deps_capb`, `mvp_fields_okb`, `mvp_caps_okb`, `Monomorphic_ctx`, ... | 800–1600 + 300–600 | **open** + decision D123-4 |
| L7 | born arm done as a frame: `mvp_mutualize_kkb`, `mvp_kkb_envb`, `mvp_kkb_env_model_fold` over per-step certificates (`ModelNestedKKBornFold.v`) | the two certificate fields per replaced step (L2, L6); `convSpec0` (D122-1) | as L2 + L6 | **design** (D122-1) |
| L8 | not started | unchanged | 300–600 | routine |
| L9 | not started | unchanged | 200–400 | routine |
| L10 | done: tests outside the default build (`tests-long/`, `make long-test`, `make -j3 long-test-par`), final arm called directly, one evaluation, profile per conjunct in the VM | the preparation (18 min in the VM) is the floor of any split | — | see handoff |
| L11 | not reached | unchanged | — | — |

Two facts found on the way change the reading of §1.

1. **The consumers type another compile.**  The `_lv15` / `_mtb` theorems conclude about the
   old born compile (`mvp_copies_T`, `mvp_copy_constructor_b`, sorts `mvp_cap_sort` with a
   syntactic test, false on 78 / 78 real entries); the accepted table emits
   `mvp_copies_T_bixk_n2` with the oracle test.  L2 is therefore not "body-level corollaries"
   but the typing chain itself at other sorts.
2. **One oracle, not two.**  Since run 112 the block is built under the all-true oracle and
   checked under the certified table.  Then no check compares the capture sorts of a copy with
   the sort of its body: the acceptance of run 122 (384 pairs) held on a block that the
   one-oracle construction refuses (entries 11, 12, 23, 24).  With the 397 pairs the block
   built under the checking oracle is the same block and is accepted
   (`tests-long/TypingAcceptanceOne.v`).  The body-level theorem (L2) can only be stated with
   one oracle (decision D123-2).

### 3.1 Update after run 124 (2026-11-25)

L2 is still open; details in the run 124 block of `NESTED_MODEL_HANDOFF.md`.

| sub-link | state after run 124 | what is left | size |
|---|---|---|---|
| L2a cap test | Section Copy of `NestedMvpCtorTyping.v` parametric (CopyT: `cso`, abstract sorts list `csl`), BornBody smallness lemmas parametric, oracle test a sound instance (`mvp_cso_sound_u`) | body check of BornBody, born constructor chain (BornTyping/BornCtor) instantiated at the oracle test; Section Env (`hcpsa`, c4) | 200–400 + c4 (~100 sites) |
| L2b fixed arm | measured [R]: 29 fixed fields where the n2 sort differs from the generic oracle sort; on all of them the n2 field term differs too (up-marker stripped); 6 have sorts incomparable for the oracle | abstract the fixed arm (term, sort, typing) of `copy_fields_typed_gbl_t`, discharge with the HitSw lemmas of `NestedMvpBornChecksN3.v` (decision D124-1) | 500–900 |
| L2c born lift | void on `typing` (0/179) | decidable hypothesis at T4 | 20 |
| L2d bixk bridge | not started; `mvp_copy_field_bixk_n2_gb` exists | needs L2b (its `hred` is the failing fixed-arm equality) | 300–600 |
| L2e originals | sort step proved: `orig_occ_typed_g_tb`, `mvp_orig_sort_u_eq` (lift arm equal to the body sort from soundness of the test alone), `orig_occ_resort`; [R] the 24 references are oracle-equal under cert417 | caps of the original (`mvp_key_caps`) vs of the copy (`mvp_bcaps T`) (D124-2); assembly needs c4 | 200–400 + c4 |
| T4 | not started | after L2b, L2d, L2e | 200–300 |

### 3.2 Update after run 125 (2026-11-25)

L2 is still open; the n2 copy route is built up to the per-constructor assembly. Details in the run 125 block of `NESTED_MODEL_HANDOFF.md`.

| sub-link | state after run 125 | what is left | size |
|---|---|---|---|
| L2a cap test | done for the emitted copy body: smallness, `check_ind_sorts`, arity, validity, parameters, indices (`mvp_born_final_copy_body_check`, `NestedMvpBornBodyFinal.v`) given per-constructor typing/indices and `mvp_fix_leqb` | discharge from the acceptance (row "assembly") | - |
| L2b fixed arm | done (D124-1): `copy_fix_ok` hypothesis in Section CopyF, n2 discharge `copy_fix_ok_n2` from `mvp_fix_n2b` [R: 214/214 constructors at lead `min gs gn`] | - | - |
| L2c born lift | void on `typing` (0/179) | decidable hypothesis at T4 | 20 |
| L2d bixk bridge | done for the constructor: `born_ctor_typed_n2(_old)`, `born_ctor_idx_n2`; born fields by the decidable check `mvp_born_tyck` in the exact copy context (route B; G2/G3 make the n3u index check unusable) [R: 3/3 on keys <= 17] | - | - |
| assembly | not started: hypotheses of `born_ctor_typed_n2` from `mvp_born_okb_final` at lead `min gs gn` (analogue of `born_ctor_typed_gb_mtlx`) | new decidable checks listed in the handoff | 300–500 |
| L2e originals | D124-2 measured [R]: `mvp_key_caps = mvp_bcaps T` on the 16 old keys only (62 born keys differ) | originals lemma with two cap lists | 300–500 |
| c4 `hcpsa` | removed from the copy and born-final routes (`mvp_wf_source`, `mvp_swap_invol` proofs) | genuine only on the old route (`mvp_mt_old_body`) | - |
| T4 | not started | after assembly and L2e | 200–300 |

### 3.3 Update after run 126 (2026-11-25)

Details in the run 126 block of `NESTED_MODEL_HANDOFF.md`.

| sub-link | state after run 126 | what is left | size |
|---|---|---|---|
| L2d born fields | evaluable check `mvp_born_tyck_c` (one pass per constructor, `mvp_lv_univb` universe test) with `mvp_born_tyck_c_spec` [V]; bundle `mvp_born_tyck_allb` true on 78/78 keys [R] | Rocq-verify in the long tests | - |
| assembly | BLOCKED: `hargs : mvp_args_capb_mt` (Section Copy context) false on 64/78 keys [R]; the acceptance gives only `mvp_args_capb_n15` (78/78) | decision D126-1 (parametrise Section Copy by the argument facts it uses: telescope + `subslet`), D126-2 (one ue vs key/entry ue) | D126-1 ~1 run; assembly 300–500; D126-2 100–200 |
| L2e originals | behind D126-1 (`orig_occ_typed_g_tb` is in Section Copy) | two cap lists | 300–500 |
| T4 | not started | after assembly and L2e | 200–300 |

### 3.4 Update after run 127 (2026-11-25)

Details in the run 127 block of `NESTED_MODEL_HANDOFF.md`.

| sub-link | state after run 127 | what is left | size |
|---|---|---|---|
| D126-1 | done (c): Section CopyA in `NestedMvpCtorTyping.v` takes the telescope and the (boxed) substitution as hypotheses; old names re-derived at `mvp_args_capb_mt`, About diff empty; n15 twins `born_ctor_*_n15*` [V] | - | - |
| D126-2 | done: theorem ue = entry ue; `mvp_order_gb_shape`, `mvp_cap_tel_wb_none/_below`, `mvp_copy_indices_wb_none` (`NestedMvpUeMono.v`) [V] | - | - |
| assembly | done: `born_ctor_typed_n15_x`, `born_ctor_idx_n15_l` (`NestedMvpBornCtorAsm.v`) [V] | - | - |
| L2e originals | done: `mvp_original_ncc_typed_bx/_indices_bx` (`NestedMvpBornOrigBx.v`), caps equated on old keys by the check `mvp_born_oldkeyb` [V] | - | - |
| T4 | done modulo bundle: `mvp_born_final_bodies_of`, `nested_target_step_born_final_u`, `mvp_kkb_step_final_u`, `mvp_kkb_env_model_final_u`, `mvp_kkb_cert_bodies_u` [V] | bundle `mvp_born_final_extrab` FALSE on `typing` [vm]: `mvp_orig_orderb` (late part), `mvp_copy_orderb` 3 keys, `mvp_icontainer` 2 keys, `mvp_fix_leqb` 20 ctors; weaken these premises | 100–300 each |
| remaining | (A′) non-uniform parameters (`mvp_icontainer`), L6, wiring | - | (A′) 1–2 runs |

### 3.5 Update after run 128 (2026-11-26)

Details in the run 128 block of `NESTED_MODEL_HANDOFF.md` and in `design/R128-extra-false.md`.

| sub-link | state after run 128 | what is left | size |
|---|---|---|---|
| F2 `mvp_copy_orderb` | (a), done: only its pi conjunct was used; replaced by `mvp_copy_pi_prop`, derived from the `mvp_order_gb` already given by the acceptance; `mvp_born_key_chkb2` drops the check [V] | - | - |
| F3 `mvp_fix_leqb` | (a), done: `mvp_fix_leqb2` also accepts a `tUp` spine chain (`mvp_up_chainb2`); true on every field of `typing` [vm, cert417] | - | - |
| F4 `mvp_icontainer` | split off: `mvp_born_keys_icontb` / `mvp_born_final_icontb`, a separate premise of the `_u2` theorems; false on keys 49, 50 [vm] | (A′) | 1–2 runs |
| F1 `mvp_orig_orderb` | **(b), stopped**: late fields 7 and 10 of `type_Fix`/`type_CoFix`; field 10 passes the `lsc10` oracle, field 7 (`nth_error mfix n = Some decl`) needs a conversion `mfixpoint (tUp S) T` vs `list (tUp (def S T))` that no checker has [vm] | late check over `lsc10` plus a δ/`tUp`-through-`def` conversion with its soundness proof | 300–600 |
| bundle | `mvp_born_final_extrab2` + `mvp_born_final_icontb`; `nested_target_step_born_final_u2`, `mvp_kkb_*_u2` [V]; on `typing` all conjuncts true except `mvp_orig_orderb` (F1) and icontb (F4) [vm, cert417] | F1, F4 | - |

### 3.6 Update after run 129 (2026-11-26)

Details in the run 129 block of `NESTED_MODEL_HANDOFF.md`, `design/R129-Aprime-plan.md` and `design/upb-recorder/r129/README`.

| sub-link | state after run 129 | what is left | size |
|---|---|---|---|
| F1 `mvp_orig_orderb` | done: `mvp_orig_orderb3` uses `mvp_late_cv3 = late_cve or mvp_cv_d11` (`NestedMvpConvRup3.v`, `NestedMvpBornOrigCv.v`) [V]; true on `typing` [vm, cert419] | - | - |
| universe table | cert419 = cert417 + 2 pairs (`{0,191,643,644} <= L400`, `<= {0,L400}`), certified in Rocq [vm, run 123 script] | the long test P0–P2 still uses cert397 | - |
| bundle | `mvp_born_final_extrab3` + `mvp_born_final_icontb`; `nested_target_step_born_final_u3`, `mvp_kkb_*_u3` [V]; on `typing` all 12 conjuncts true [kernel, `tests-long/TypingAcceptanceP3.v`, cert419, 35 min, 2.9 GB], icontb false | F4 | - |
| F4 / A′ | measured [recorder]: convSpec0 becomes uniform (`mvp_block_okb` true, entries 0/3 pass) but the typing key graph stays cyclic (keys 15+18 merge into an OLD compile) | A′ (A1–A6) + born arm of L7 | 2700–5200 lines |

### 3.7 Update after run 130 (2026-11-26)

Details in the run 130 block of `NESTED_MODEL_HANDOFF.md` and `design/upb-recorder/r130/README`.

| sub-link | state after run 130 | what is left | size |
|---|---|---|---|
| F4 / A′ A1, A2 | done: `mvp_np_md`, `mvp_block_okb_np`, `mvp_compile_born_np` (`NestedMvpNonUniform.v`), old statements as special cases [V]; recorder with the real definition = r129 emulation | - | - |
| F4 / conv_Case field 24 | diagnosed [recorder]: δ-unfolded `conv_predicate`, `prod` whose key argument is the INDEXED container `conv_ctx_inst` applied to a LIFTED lambda over the block; no recogniser covers either (G1 lifted lambda key, G2 indexed inner occurrence) | decision D130-1 (new switch vs twin chain vs elaboration/split) | 1500–3100 lines |
| F4 / A′ A3 | context identities only (`mvp_np_ctx_shift`); `rename_mib_agree` does not apply (npars/params differ) | regrouping invariance of `arities_env` + side check "no tCase/tProj on kn" (D130-2) | 800–1200 |
| F4 / A′ A4–A5 | not started; A5 must take `on_inductive md` (positivity of md′ is not derivable from abstract `pc`, not needed via `accepts_production_positivity`) | - | 1450–2450 |
| L7 born arm (A6) | not started; cannot remove the typing cycle before D130-1 (its container would be the born block of convSpec0, refused on field 24) | - | 800–1500 |

### 3.8 Update after run 131 (2026-11-26)

Details in the run 131 block of `NESTED_MODEL_HANDOFF.md` and `design/upb-recorder/r131/README`.

| sub-link | state after run 131 | what is left | size |
|---|---|---|---|
| F4 / A′ A3 | `mvp_np_on_inductive_arities`, `mvp_np_wf_arities_env` (`NestedMvpNonUniformTyping.v`) [V]. Transport `arities_env md ⇒ arities_env md′` not provable under the abstract guard (any syntactic side check); re-check `mvp_np_checkb` (`NestedMvpNonUniformCheck.v`) false on convSpec0 [recorder]: 6/46 ctors (tProj of `app_annot_`; App/let comparison) | D131-1: (a) new guard regrouping law in pcuic, or (b) tProj case + comparison fixes in `mvp_infer_cva` + soundness | (a) 600–900, (b) 900–1600+ |
| F4 / conv_Case field 24 | unchanged (D130-1) | G1 + G2 | 1500–3100 |
| F4 / A′ A4–A5 | not started; A5 needs `on_cargs`/`on_cindices` of md′ from A3 | - | 1450–2450 |
| L7 born arm (A6) | not started | - | 800–1500 |

### 3.9 Update after run 132 (2026-11-26)

Details in the run 132 block of `NESTED_MODEL_HANDOFF.md`, `design/R132-G2.md` and `design/upb-recorder/r132/README`.

| sub-link | state after run 132 | what is left | size |
|---|---|---|---|
| F4 / A′ A3 | done (D131-1 (b)): `mvp_np_checkb2` (`NestedMvpNonUniformCheck2.v`: `mvp_infer_cvap` with tProj arm, oracle `mvp_cv_d11 ∪ mvp_cv_ptmpl`, relevance conjunct) true on convSpec0 [V, vm 14.3 s]; `mvp_np_checkb2_sound` (`NestedMvpNonUniformCheck2Sound.v`) [V] gives `sorts_local_ctx`/`ctx_inst` constructor content of md′ in its arities env | - | 0 |
| F4 / conv_Case field 24 | G1 at the elaborator built and reverted: no-op on the real environment (0/961 declarations change [V]); the lift-of-lambda is created by the NormGen δβ of `conv_predicate`, and the certified reducer already has the push step (`nc_eta ; nc_lam (nc_upab ; nc_beta)`). G2 designed (R132-G2 §2: inner recogniser twins with `npars + #indices`, target-free indices, old names as special cases) | D132-1 (G1′ in the certificate generator), then G1′ + G2a–d | 1450–2850 |
| F4 / A′ A4–A5 | A5 constructor content now supplied by A3; left: wf side conditions, `cunivs`/`ind_sort`, assembling `on_inductive` | - | A4 850–1450, A5 400–800 |
| L7 born arm (A6) | not started | - | 800–1500 |

### 3.10 Update after run 133 (2026-11-26)

| Link | Status | Ref | Remaining (lines) |
|---|---|---|---|
| F4 / conv_Case field 24, G1 | done in the untrusted generator: `mvp_born_pre_env_upa` (`NestedMvpNormGenUpA.v`). After it, K is a λ^4 with `kax=1` [recorder]. Soundness is free (certified replay) | `36f17eda0` | 0 |
| F4 / field 24, G2 recognise/compile | twins `mvp_inner_occ_ix`, `mvp_key_args_ok_ix`, `mvp_iocc_ix` (`NestedMvpIContainerIx.v`) and `mvp_arg_c_ix` (`NestedMvpCompileIx.v`), all equal to the old definitions when gsw=false [V] | `7a04ef3dd` | 0 |
| F4 / field 24, G2 born share | computational twin `mvp_bshare_bixk_n3_ix` (`NestedMvpShareIx.v`) with gsw-off equality [V]. convSpec0 as a top block under A′: fields_bad=0, origs_valid=1, all 10 `fin` conjuncts 1 [recorder, cert417]; gul15b and every conjunct true [V, vm, oracle orc_f] | `f356efaaf` | proofs: D133-1, (c) 1500–3000 or (a) 3000–8000 |
| F4 / A′ A4 | core `tau_source_realization_np` [V] (`ModelNestedTauSourceNp.v`). Left: `sctors_corr_np` from the md′ compile (400–800), NewIndG `_np` (300–600), `nested_tau_step_at_np` (~150) | `185139e95` | 850–1550 |
| F4 / A′ A5, L7 born arm (A6) | unchanged | - | A5 400–800, A6 800–1500 |

### 3.11 Update after run 134 (2026-11-26)

| Link | Status | Ref | Remaining (lines) |
|---|---|---|---|
| F4 / field 24, G2 born share, T0 | D133-1: option (d) (source rewrite) rejected as not general. The inner indexed occurrence is a key argument of another container, and no type-preserving source rewrite lifts it to top level except container-specific uncurrying, which changes constructor arity and so the model. The compile-level reading of (d) is G2b's `mvp_arg_c_ix`. Option (c) taken | - | - |
| F4 / G2 born step | `nested_target_step_born_final_g` for any share whose block is built from its own originals; the instance at the G2 share is `nested_target_step_born_final_ix`, and the old share is a special case [V] (`NestedMvpBornFinalStepIx.v`). The body premise `mvp_born_final_bodies_g` stays open for G2 | `ac8748615` | - |
| F4 / G2 copies | arities transfer: the G2 block has the arities of the old originals over the G2 copies [V] (`NestedMvpBornArIx.v`); `ar_body_check(s)` transfers body checks between blocks with equal arities [V] (`NestedMvpBodyCheckAr.v`); `mvp_born_g_copies_bodies` gives the copies for any share whose block is old originals over its own copies, with key consistency from `consb_t []` [V] (`NestedMvpBornCopiesG.v`). Its premises at b′ hold on convSpec0 [V vm, cert419], except `hidx` | `1b9a700b0` `513b54b3a` `7b0300baa` | blocked by `hidx` (D134-1) |
| F4 / extrab3 under A′ | **new negative finding** [V vm, cert419]: `mvp_indexed_capb`, `mvp_orig_orderb3` and `mvp_born_oldkeyb` are false on convSpec0. `indexed_capb` fails only because conv_Fix/conv_CoFix fail the result-index instance check at the late oracle `mvp_late_cve`; this is independent of G2 (it happens with the old first occurrence too). These three had never been evaluated under A′ | - | D134-1 / D134-2 |
| F4 / G2 originals (field 24 arm) | not started | - | 1000–2000 |
| F4 / A′ A4 | (i) `sctors_corr_np_of(_np_md)` [V] (`ModelNestedTauSctorsNp.v`), reading the non-uniform correspondence off the md′ one. (ii) core `tau_sem_nil_np` [V] (`ModelNestedTauNewIndNp.v`), with the transfer facts as named hypotheses. Left: discharging cap_shape/capix_val/Cap_fixed from the md′ compile (100–250), the rest of the `_np` new_ind_model record (ni_sub needs Gs fitness from target membership, ni_rec, ni_small, ni_cidx, ni_ctor; 400–800), and the step (~150) | `0dfc433b3` `91d66d505` | 650–1200 |
| F4 / A′ A5, L7 born arm (A6) | unchanged | - | A5 400–800, A6 800–1500 |


### 3.17 Update after run 140 (2026-11-27)

Born route L6: born hcorr and the born NewInd instance proved (`ModelNestedBornHcorr`, `ModelNestedBornBlock`), copy realization discharged by `born_keys_okb`; pass transfer `born_pass_model`; key-oracle self branch (`ModelNestedBornSelf`). kbx_tau still open: L6c composition gap (np_env_model_cons wants sctors facts of `mvp_np_md md'`, the born block comes from `norm(zeta(np_md md'))`), Env/Born/Np module chains to merge, keys 5/8 and 6/9 of `born_key_okb` on convSpec0.


Late run 140: `mvp_innerd1_ix` extended to lifted views, true on convSpec0 and typing's top [vm]; `ModelNestedBornKbx.born_kbx_insert` closes L6b + target insertion in the KM.E copy (KM.E is now ModelNestedBornPass); remaining for kbx_tau on convSpec0: L6c (np fires there, `mvp_np_okb` = true [vm]), the born/KM.E chain merge (perf decision), keys 5/8 and 6/9.

### 3.27 Update after run 151 (2026-11-28)

- term: b2 closed by the poly-instance late check `mvp_s2_key_okb_l` (NestedMvpS2L.v) in `mvp_born_okb_final` [V]; the born route accepts term (gate half and certificate) [vm].
- Multi-block born fold (ModelNestedBornFold.v): every inductive block goes through the old step (`nested_env_step_n`) or the born step (`born_step_model` + `born_top_restr`, with the decidable scope check `born_scopeb`), each over any base model; `mvp_env_okb_nb` extended additively, `checked_consistency_gen_nb` unchanged in statement [V].
- Milestone: tests-long/ConvSpec.v, `cs_accept : mvp_env_okb_nb [] ((convSpec0, md) :: rest0) = true`, kernel-checked in 7 parallel parts (longest about 3 h), oracle with the certified table NEW421. Next: hup for the full 421-pair table from one kernel certificate, and wf/axiom-freeness side conditions of the consistency corollary.

### 3.26 Update after runs 149-150 (2026-11-28)

- convSpec0, L9 gate half: run 149 located the three failures (conv_quot_lift decl 26, All2_cons field 6 with a two-level redex under Up, copies_validb_in). Run 150 closes them: NestedMvpNormGenRu certificates (untrusted, replayed by mvp_nred2) plus two universe-lift oracle pairs (certified by mvp_tab_certb) make `mvp_kkbx_born_okb` true [vm]. The wrapper `mvp_env_okb_nb` has a third arm born_arm_gr with consistency proved [V].
- term: b1 (0 params) closed by mvp_np_okbw [V]; b2 (poly late field, key 16) open, plan in the handoff; then the born-arm fold over several blocks and the T4 end-to-end test.

### 3.25 Update after run 148 (2026-11-28)

- term (entry 365 of rest0): the old gate cannot accept it after a small widening; on the born route only np_okb (k=0) and the key-16 s2 late field (polymorphic `list` instance) fail [vm]. R148-term.md.
- New blocker: on convSpec0 the gate half of the L8 born arm (`mvp_kkbx_born_okb`) is false: np_checkb2 at conv_quot_lift, tau_block_okb and copies_validb_bsh [vm]. The end-to-end milestone needs a decision on the born-arm gate (R148-term.md, options).

### 3.24 Update after run 147 (2026-11-28)

- Key 6 fixed by the compiler-side alternative: born table keyed on raw args (`mvp_btabu`, NestedMvpBornNuU.v); born_key_okb true on all 14 keys [vm]. Certificate chain generalised over the table (`tuf` selector). R147-key6-alt.md.
- L8 (ModelNestedBornEnv.v) and L9 (ModelNestedBornGate.v, `mvp_env_okb_nb`, consistency theorems) proved.
- Open: the base `rest0` of convSpec0 is rejected by the old gate at block `term` [vm]; end-to-end test blocked. Full asel certificate: [vm] Probe147c (8887 s) `born_cert_xbt (Some mvp_btabu) true true` = true and `born_wfbt` = true (`Some [1; 1]`).

### 3.22 Update after run 145 (2026-11-28)

- The born chain hk_args now carries an extra per-key arm Pk (BornPk); the old names are the Pk := False instances.
- New arities-typed arm born_pk_ar, with membership and the decidable check born_kargs_arb (BornPkAr). Widened check born_kargsb_ar (BornArgsAr).
- [vm] born_kargs_arb is true on all 14 keys of convSpec0.
- Open: threading into BornCert (born_cert_xbs selector), key 6 (relational fold, R145-key6.md), typing keys 39/40.

### 3.23 Update after run 146 (2026-11-28)

- The born_pk_ar arm is now wired into BornCert. `born_cert_xbs`/`born_wfb`/`born_kkbx_cert_b` take a selector `asel`. With `asel = true` the last conjunct becomes `tclosed (negb (c == tg)) 0 (ptel mt) && born_kargsb_ar`. The old names are the `asel = false` instances.
- New files ModelNestedBornArgsArX.v (`born_kbx_tau_argsx_ar`, `born_hk_pm_ar`) and ModelNestedBornCertAr.v (`born_cert_ar_facts`: onI/hud/blk/pa/idx/cps0/wfΣt/onT derived from the gate).
- The onI premise of the born_pk_ar_of_armb chain is weakened to the trivial positivity criterion (stronger theorems).
- [vm] Probe146a: on convSpec0 all 24 non-key conjuncts of the asel=true gate are true; per key, born_key_okb is true except key 6.
- Key 6: R146-key6.md. Every case of blink_r is a set equality, so the relational action needs a fourth relational case of blink_r and a relational forward predicate (XL), not just a boolean arm. A compiler-side alternative should be evaluated first.

### 3.21 Update after run 144 (2026-11-28)

- Universe-instance invariance holds in the model for inductives with universe-closed constructors and assumption parameters (`ind_sem_instance`, `born_ind_mem`, ModelNestedBetaInst.v); β-argument annotations are compared up to instance with the sort parameters re-typed at the new instance (`born_icmp`, `born_xokc`). The level-inequality alternative is false in the real constraints.
- On convSpec0 [vm]: born_key_okb true on all keys except 6 (keys 8, 9 fixed: `born_xokc`, `mvp_betahd2c`, `born_lokt`). Key 6 needs folding of inner container instances (relational).
- Certificate wf premises decidable (`born_wfb`, ModelNestedBornWf.v).
- hk_args: semantic route via the arities stage with the tau family built down to per-argument membership (`born_aopen_cap_mem`, ModelNestedBornAr.v) and generic key fit (`tau_key_pars_fit_anyg`); remaining: typing premises of `copy_dsubslet_n15` in the born context, subslet inversion, threading (R144-kargs §7).

### 3.20 Update after run 143 (2026-11-27)

- The TauSource args chain is generic over mt (TArgsMt, mt-twin checks). `born_kargsb`/`born_hk_args` (ModelNestedBornArgs.v) turn hk_args into a decidable check. `born_caps_fn` discharges hk_caps by construction. `born_rdalt` accepts β at any tInd head (ModelNestedNokBeta.v), which fixes key 5.
- On convSpec0 [vm]: kfacts true, keys_okb false (keys 6/8/9), kargs false (4/14 keys).
- Blockers:
  - a β-argument annotation mismatch (universe instance + tUp), which needs a semantic instance-insensitivity lemma for inductives;
  - semantic soundness of the sopenz/dargs_n15 argument arms.
- kbx_tau is built: `born_kkbx_cert_wf` (ModelNestedBornCert.v) yields a full `mvp_kkbx_cert` from the gate boolean, the decidable `born_cert_xb` (its 17 structural conjuncts are true on convSpec0 [vm]) and wf facts. born_cert_xb is false on convSpec0 only through keys_okb and kargs. See NESTED_MODEL_HANDOFF run 143.

### 3.19 Update after run 142 (2026-11-27)

- The np Include chain is merged into one file (ModelNestedTauNp.v), which recovers the run 141 load-time regression.
- TauSource oracle soundness (tau_xokw_mem, tau_nok_sound) is generalised over the target block mt. `born_kbx_tau_orc` instantiates born_kbx_tau at the typed oracles (no untyped hit) with the key-wise facts discharged by `born_kfactsb` (true on convSpec0 [vm]) and `born_kcapsb`.
- Remaining:
  - hokb: keys 5/8 need the applied-hole nok rule (R142-key5-8.md), keys 6/9 need inner normalisation and the view branch;
  - hk_args (born args chain);
  - the structural context for the cert.
- See NESTED_MODEL_HANDOFF run 142.

### 3.18 Update after run 141 (2026-11-27)

- Model chain linearised: KM.E := ModelNestedBornNp, which sits on top of born on top of np on top of BornPass.
- L6c closed by a decidable commutation check np(pre md') = pre(np md') (true on convSpec0 [vm]). `born_kbx_tau` (ModelNestedBornKbxTau.v) proves the kbx_tau conclusion for `mvp_kkbx_block`. Its hypotheses are decidable checks, wf facts, and the born oracle facts (hokb, hk_xok, hk_nok, ...).
- Remaining semantic gaps:
  - hk_xok/hk_nok soundness for the born mt (generalise TauSource TContainer over mt);
  - `born_keys_okb` false on convSpec0 keys 5 (first-table reduct not accepted by nokdb), 6 (inner normalisation) and 9 (view branch);
  - key 8 needs the untyped ft2 hit.
- An indexed-hole oracle with params-only holes is insufficient, because tInd carries its index args.
- See NESTED_MODEL_HANDOFF run 141.

### 3.16 Update after run 139 (2026-11-27)

np_checkb2 holds under cert419 + 4 true pairs (vm), no new rule. `born_fam_realization_kb`: hk_rd and the per-key syntactic hypotheses replaced by the decidable `born_keys_okb` (10/14 convSpec0 keys at the hk_rd-free oracle). Self links (D138-1) sound: `blink_r` self disjunct under `born_gselfb`, backward copy via `rm_rec`. Open: keys 5/8 (ft2 indexed-hole nok oracle), keys 6/9 (inner normalisation, joint rank induction), born hcorr / `hsct`, L6b, L6c. See HANDOFF run 139.

### 3.15 Update after run 138 (2026-11-27)

L6: hk_den discharged (ModelNestedBornDen, modulo hk_rd), born_lok reads key off the container field (fd-aware oracle), TContainerG/NewIndG generalised in place over field/constructor views (deviation from D123-4 (b): view layer instead of key layer). Per-key born certificate vm-true for 12/14 convSpec0 keys (6: inner norm, 9: view branch). np_checkb2: 2 upb queries certified FALSE (List.970 <= BasicAst.644), D138-2. Typing: All2i self-links block the ranked born route, D138-1. Next: born NewInd instance (bv/cw facts, born hcorr), keys 6/9, hk_rd via typing, L6b, L6c.

### 3.14 Update after run 137 (2026-11-27)

| Item | Status |
|---|---|
| I4/I5 twins | deleted (19 files); `orig_*_cv` and `mvp_original_ncc_*_cvl` generic in the late oracle, in place |
| A6 | fold proved [V] (`mvp_kkbx_env_model_fold`, top at `mvp_true_pc`); premise L6 `kbx_tau`; decidable part true on convSpec0 [vm] except `np_checkb2` under cert419 (true under `orc_f`) |
| L6 | design R137-L6.md; rank (item 9), instance (item 7), link-generic certificate (item 8, in place), ranked realization [V] up to `hk_den`; remaining 1700–3400 lines |

### 3.13 Update after run 136 (2026-11-26)

| Item | Status |
|---|---|
| G2 originals (field-24 arm) | done [V]: `mvp_born_ix_final_bodies_g`, `nested_target_step_born_final_np_ix`; premises vm-true |
| In-place weakening | CtorTyping Env + copy tower at `mvp_indexed_asmb`; I3 twins deleted; I4/I5 remain (oracle cv3), 300–600 lines |
| A6 | key graph acyclic under the born route [vm]; fold parked (elaboration of the bodies application) |

### 3.12 Update after run 135 (2026-11-26)

| Link | Status | Ref | Remaining (lines) |
|---|---|---|---|
| F4 / D134-1 indexed check | `mvp_indexed_capb3` at `mvp_late_cv3`, true on convSpec0 [V vm cert419], implied by capb [V]; the copy tower (`mvp_born_ix_copies_bodies3`), the originals lemmas and the old born step (`nested_target_step_born_final_u3x`) at capb3 [V] via generated twins I3/I4/I5 | `904414297` `d210a7324` `9679e1e5b` `5872fc08b` `9fb9460cc` | - |
| F4 / D134-2 | orderb3 lead part false at ctors 14/15/39/40 [vm]; `mvp_orig_orderb4` (lead at cv3) true [vm], implied by orderb3 [V]; `mvp_born_oldkeyb_ix` true [vm] [V def + `_at`] | `c21c3c915` | - |
| F4 / G2 copies | done at capb3 [V] | `3f4a0c2a2` `d210a7324` | - |
| F4 / G2 originals (field 24 arm) | not started; needs ix order checks, ctor-level twin over `mvp_original_field_sh_ix`, IXN arm | - | 1500–3000 |
| F4 / A′ A4 | done: `np_new_ind_model`, `np_env_model_cons`, `np_env_model_cons_compile_b` [V]; residual = uniform TCompileInst premises at md0 + decidable hw0 (true [vm]) | `66272f7ad` .. `668e80623` | - |
| F4 / A′ A5 | `np_on_inductive_b` and `nested_target_step_born_final_np` [V]; side checks checkb2/wfub/sideb true [vm]; bodies premise waits on G2 originals at md′ | `aee7526fe` .. `8b2baafe9` | - |
| F4 / A6 | waits on G2 originals | - | 800–1500 |
