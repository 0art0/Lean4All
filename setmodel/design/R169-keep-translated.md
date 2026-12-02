# R169: keep the translated blocks, group realization via convSpec0's translated block

Run 169, user decision (option 2) after R168-scc.md. This note sizes the build.

## 1. Native facts (measured this run, scratch r169/, pipeline r167/ext overlaid as r169/ext)

- Position of convSpec0 in the typing base: 9 (`ty.exe pos convSpec0`; new `pos NAME` command).
- Born step of convSpec0 itself, `RKD=1 FBR=1 ./ty.exe all 9 true` (22.6 s):
  scope true, gate true (34/34), cert true (31/31), **14 keys, no key failure**.
  So tg_cs := `mvp_kkbx_block .. base9 convSpec0` is a 15-body mutual block
  (body 0 = translated convSpec0, bodies 1..14 = the copies).
- RK link lines of tg_cs (`k-1` = body 0):
  k0 conv_ctx_inst→k-1; k1 prod→k-1; k2 prod→k1; k3 conv_ctx_inst→k-1;
  k4 prod→k0,k2; k5 All3→k10; k6 All2→k12; k7 conv_prims→k-1,k-1,k9;
  k8 All2→k13; k9 All2→k-1; k10 prod→k-1; k11 prod→k-1; k12 prod→k-1,k11; k13 prod→k-1.
- The typing SCC (R168: 15 keys) has exactly this link graph, with k19 ↦ body 0:
  k17,k23 ↦ k0/k3; k24 ↦ k1; k25 ↦ k2; k26 ↦ k4; k27 ↦ k5; k43 ↦ k10;
  k30 ↦ k6; k62 ↦ k12; k61 ↦ k11; k33 ↦ k7; k42 ↦ k9; k41 ↦ k8; k63 ↦ k13.
  **The group is an instance of tg_cs's mutual structure, body for body (15 = 1 + 14).**
  The typing copies differ from tg_cs only by the instantiation of the parameters
  (their other links, e.g. k19→k16 All_local_env, k18, k20..k22, leave the group,
  which is why they are not in the SCC). k15 (top convSpec0 copy, outside the SCC)
  has the same link list as k19 and maps to body 0 as well.
- Not measured natively: the typing top with the redirect. The extracted generator has no
  hook for a kept block, and a hand-written OCaml prototype of the redirect costs about as
  much as the Rocq generator change (step G below). So this is the first measurement of
  the build (step G, then `all top` on the extended base).

## 2. Design

### 2.1 Environment fold keeping the translated tops (ModelNestedBornFold.v)

- New fold `mvp_env_okb_nbk` over the *extended* list: after a born step at (kn, md) on
  the extended prefix `e`, the prefix becomes `(kn,md)::(tg,mt)::e` (the approved
  insertion layout), and later blocks are checked against it, so the typing step sees tg_cs.
  Old steps and constants are checked on `e` too (the gate code is the old code, applied to
  another list). Freshness of each later name w.r.t. the inserted tg is a decidable check.
- Invariant (by induction on decls): `∑ e, sublist decls e × names_fresh e × wf pcuic e ×
  ∑ g, realized_env_model e g × kept_ok e`, where `kept_ok` records, for each kept top,
  the facts of §2.3 (statement: for every (kn,tg) pair born in e, the realization equalities).
- At the end, one application of the existing `realized_env_model_restr` (ds := decls,
  db := e): constants closed w.r.t. `declared_name decls` (same check as today) and blocks
  closed by `born_scopeb`. **`born_top_restr` is no longer used by the new arm**; it and
  `mvp_env_okb_nbf_model` stay (old arm, special case).
- Wrapper (as built): the run 151 wrapper `mvp_env_okb_nb` and `checked_consistency_gen_nb`
  are untouched; the new arm lives in the new file `ModelNestedBornFoldK.v`
  (`Include ModelNestedBornFold`): `mvp_env_okb_nbx := if mvp_env_okb_nb then true else
  mvp_env_okb_nbk`, `checked_consistency_gen_nbx` (+ prop/sprop instances). A first version
  edited ModelNestedBornFold.v in place (third wrapper case); it cost +31% compile time on
  that file (7.9 → 10.4 s), so the new material moved to a new file. Public theorems unchanged.

**Status (run 169): §2.1 is built** — ModelNestedBornFoldK.v, 257 lines, 7.8 s:
`born_fold_topk`, `born_const_scopeb`, `mvp_env_okb_nbk_d` (option fold over the extended
list, freshness check `declared_name e kn = false`), `born_restr_ok`, `born_wf_cons_ext`
(old steps on the extended base: `weakening_on_global_decl` at the pcuic criterion),
`born_restr_ok_cons`, `mvp_env_okb_nbk_inv` (extends × wf pcuic e × sublist × restr premises
× model of e), `mvp_env_okb_nbk_model` (one `realized_env_model_restr`). `kept_ok` is not
yet in the invariant (it is §2.2). `born_step_model` (ModelNestedBornEnv.v) now returns
`wf pcuic top` (old `wf mvp_true_pc top` recovered in `born_arm_model` by
`wf_production_transfer`); 7.42 → 7.41 s.

### 2.2 Born step on an extended base (ModelNestedBornEnv.v, ModelNestedKKBornFoldIx.v)

- `mvp_kkbx_born_core` already returns `wf pcuic ((tg,mt)::d')`. `born_step_model`
  currently returns `wf mvp_true_pc top`; generalised in place to also give `wf pcuic top`
  (from the core's wft and `on_inductive` of md at pcuic, which the fold has from `wf pcuic e`;
  `mvp_kkb_top_wf` at the pcuic criterion). Old statement = first projection.
- `kept_ok`: the core's `∑ g'` is strengthened with the realization facts of the step:
  (a) alias: `g' (kn,j) u v ≡ timg_j` (the τ image of tg's body j) — g' is built by
  `born_kbx_insert` from HB, so this is a projection of the existing construction;
  (b) copy realization: for tg's copy body j with key k, `g_ind (tg,j) ≡ g_ind (kc k)` at the
  key instantiation — this is `born_copy_realization_r` (ModelNestedBornRealBwd.v), already
  proved inside the step. Threading: born_np_kbx → born_kbx_tau_t → kbx_tau field →
  mvp_kkbx_born_core → born_step_model (5 statements, each generalised in place, the old
  `∑ g', model` form recovered by projection).

### 2.3 Generator: group keys realised by the kept block (NestedMvpBornRank.v + share)

- Decidable recognition: a typing key whose container `kc k` is an original block `kn0`
  with a kept translation `tg0 = mvp_target_name e0 kn0` in the base, and whose copy
  structure matches tg0's bodies (the map of §1, checked by comparing link lists /
  container names body by body). The key's container becomes `(tg0, j)` (body j of the
  kept block) instead of the original nested container.
- Rank: keys whose container is in the same kept mib form one node; links between them
  are allowed (generalising the self-link rule D138-1 `born_gselfb`: "link to a key with
  container (tg0, j') where tg0's body j has a reference to body j' at that position").
  Links leaving the group stay rank-decreasing. On the typing top this removes the cycle
  (all cycles lie inside the group, R168).

### 2.4 Group realization proof (ModelNestedBornRealBwd.v, ModelNestedBornCorrR.v, ModelNestedBornDen.v)

- fwd (`born_copy_fwd_r`): unchanged (induction on the typing translation, generic in the
  container).
- bwd (`born_copy_bwd_r`, today rank induction with self links through `iblock_rec_ih_at`):
  new disjunct for group nodes. One `rm_rec` of tg0 (a single mib, available because tg0 is
  kept in e — this is what the env fold of 2.1 buys) with the mutual predicate
  `P j a x := ∀ k in the group with container body j and instantiation a, x ∈ timg k`.
  The IH of rm_rec is exactly on the direct references to tg0's bodies, which are the
  intra-group links. `iblock_rec_ih_at` is generalised from "the same body" to "any body of
  the mib" (it is already stated per body index).
- Den/CorrR: the source field of a group key is the original term (`convSpec0 ..`,
  `conv_ctx_inst ..` at the convSpec0 instantiation); its interpretation is transported to
  `g_ind (tg0, j)` by kept_ok (a) for body 0 and (b) for the copies. One transport lemma,
  used in the link case of `born_lok`/`blink_r`.

### 2.2' Alias, as found in the code (run 169)

The born step's model is explicit: `born_kbx_insert` returns
`g' = genv_over kn (zeta_genv gn kn md') (block_step g tg mt)` with
`gn = nested_tau_step_at_np g0 gt kn tg mt X caps` (`born_np_HB`), so definitionally, for
`j < #|bodies|`: `g'.(g_ind) (kn,j) u v a = tau_ind gt tg mt caps j u v a`
`= tau_img gt tg mt xpredT caps u v (firstn npars a) j (skipn npars a)`, the image of
`gt (tg,j)` under the relation `tau_rel` (ModelNestedTau.v). `kept_ok` (a) is therefore an
*equation* (no new semantics), and its proof is: replace the `∑ g'` of born_kbx_insert,
born_np_kbx, born_kbx_tau_t, kbx_tau, core and born_step_model by `∑ g', model × alias g'`
with `alias g' := ∀ j u v a, j < nb -> g'(kn,j) u v a = tau_ind g' tg mt caps j u v a`
(g' and gT agree on tg). Cost: ~40 lines per statement plus the `caps` witness
(it is computed from the step data `kpm`/`Cap`, so `kept_ok` stores `∃ caps`). The group
proof then needs the bwd half of `tau_rel` (a preimage in `gt (tg,0)` for each
`x ∈ g'(convSpec0,0)`), which is the existing `np_fit_bwd`/`np_gs_bwd` family used in
`born_np_env_model_cons`; their statements are per-field, so the transport lemma of §2.4
has to re-assemble them per constructor (this is the 400–700 line item).

**Status (run 169, built):** `born_alias g' kn tg mt nb := ∑ gt caps, Box (genv_agree (≠kn) g' gt) ×
(∀ j u v a, j < nb -> g'(kn,j) u v a = tau_ind gt tg mt caps j u v a)` (ModelNestedKKBornFoldIx.v) is
threaded: `born_np_HB` (+ the τ-image equation), `born_kbx_insert` (explicit model
`genv_over kn (zeta_genv g2 kn md') (block_step g tg mt)`, g2 curried), `born_np_kbx`,
`born_kbx_tau_t`, the `kbx_tau` field, `born_cert_taut`/`born_cert_tau_ftt`,
`mvp_kkbx_born_core`, `born_step_model` now conclude `∑ g', model × born_alias g' kn tg mt
#|md'.(ind_bodies)|`; users take the first component. `born_zn_length` (ModelNestedBornKbx.v):
zeta + normalisation keep the number of bodies. ~45 lines net. Timings all within ±2%.

## 3. Statements

- Public theorems (NestedEnvConsistency.v, `checked_consistency_*_nb`): unchanged.
- Changed in place (strengthened conclusions, or extra disjuncts, old statements as
  projections/special cases): born_np_kbx, born_kbx_tau_t (+ kbx_tau field), mvp_kkbx_born_core,
  born_step_model, born_copy_bwd_r, blink_r, iblock_rec_ih_at, mvp_brank (group node), the
  nb wrapper (additive arm). No change to indexed_rec, rm_rec or realized_env_model.

## 4. Line estimates

| part | file(s) | lines |
|---|---|---|
| 2.1 fold + model theorem + restriction | ModelNestedBornFold.v | 250–400 |
| 2.1 wrapper arm, frozen r169, tests/pins | ModelNestedBornFold.v, NestedMvpElabTests.v | 80–150 |
| 2.2 wf pcuic top | ModelNestedBornEnv.v, ModelNestedKKBornFoldIx.v | 60–120 |
| 2.2 kept_ok threading (alias + copy realization) | KbxNp, KbxTau, KKBornFoldIx, BornEnv, insert | 250–500 |
| 2.3 generator recognition + container redirect | NestedMvpBornRank.v, share/inst files | 300–600 |
| 2.3 copy checks against a kept (non-nested) container | BornKeysOk section of ModelNestedBornDen.v | 0–300 |
| 2.4 group bwd | ModelNestedBornRealBwd.v | 400–700 |
| 2.4 transport in Den/CorrR | ModelNestedBornDen.v, ModelNestedBornCorrR.v | 400–700 |
| **total** | | **1740–3470 (central ~2600)** |

Not included (separate, already sized in earlier notes): the 22 non-group key failures,
gate 7/12/15, cert 21/23, the let-in layer (R160-letin.md, 1050–2250), C2b
(R160-C2b.md, 1250–2650), porting the run 167 generator passes.

## 5. Risks

- Step 2.3 is unmeasured natively (§1). If the redirected typing keys expose new copy-check
  failures, 2.3/2.4 grow.
- Perf: the new gate arm computes `mt` per born step (already computed by the step check);
  old arms are untouched, so gate timing of the passing tests is unchanged.
- ModelNestedBornRealBwd.v was already +16% in run 139; the group disjunct goes in a new
  section at the end of the file, or a new file if the budget is exceeded.

## 6. Native measurements after the build of §2.1/§2.2' (run 169, scratch r169/, archived in design/r169/)

The prototypes are on the pre-rebase extraction (r167/ext overlay). The upstream change only adds the
`conv_str_view` constructor to convSpec0.

1. **SCC as one rank node** (`design/r169/TyExt-grp.diff.txt`, flag `GRP=1`).
   - `fast_brank` gives every key of a nontrivial SCC the same rank. A link inside the SCC is accepted through
     an index table, which is what the group realization of §2.4 justifies.
   - Run 167 flags + `GRP=1` on the typing top:
     - gate fails {7,12,15,33} (unchanged);
     - cert fails {21,23} (unchanged);
     - key failures drop from 22 to 10: {15,16,19,28,29,31,33,47,60,61}.
   - The cert also runs in 30 s instead of 489 s: the cert path now uses `fast_brank` when `FBR=1`. Before, it
     always used the Rocq `mvp_brank`, which hits the iteration cap (rank 81) on the cycle.
   - So the cycle accounts for 12 of the 22 key failures. The 10 that remain do not fail on rank.
2. **The 10 remaining keys** (`BKY=1 RDD=2`, `design/r169/dz_argfail.out.txt`).
   - k15, k16, k19, k28, k29, k31, k33, k47 and k60: the redirect check `born_rdalt` fails (`nordok`).
   - k61: `mvfit`/`mvr` (moved-argument fit).
   - Prototype `DZ=1` (`design/r169/main-dz.diff.txt`) adds two things, in the comparison only:
     - δ-unfolding of the environment constants in the BZ β-comparison (lift_typing0, on_def_type, ...);
     - β through `upA`.
     It changes no key result. The developments still fail the β-argument domain check (`BZ argfail`): the
     argument and the binder domain differ only by `up` lifts and the typing instantiation of the parameters,
     e.g. `list (context_decl (up t) (up term))` against `list (context_decl (up (t_ (up t))) (up term))`, or
     `(up Sort)` against `Sort`.
     - k60 is the only one left with a plain DIFF after the upA β.
     - k33 also has an XO failure on one argument.
   - Next native step: a lift-insensitive β-argument check, i.e. the domain check up to `up`/instantiation, which
     is the approved "lift stripping in copy checks" class. Then rerun.
3. **Consequence for the estimate (§4).**
   - The group node is confirmed as the right rank structure: no new failure appears when the SCC is collapsed.
   - The redirect/argument layer (the C2b and lift-stripping classes) is independent of the group realization and
     still needed after it.
   - §4 (central about 2700 lines for the group) stands. Built so far: about 300 lines (§2.1 FoldK about 257,
     §2.2' alias about 45).
   - Still to build for the group:
     - genv agreement of `tau_rel`/`tau_img` along later fold steps, which kept_ok (a) needs: about 150–250 lines.
       It needs a `tau_operator` agreement over `genv_agree` names, via `interp_genv` + wfm of the mt fields; the
       existing `tau_rel_agree` only covers universe instances.
     - FoldK kept_ok threading: about 150–250.
     - Group rank in Rocq (`mvp_brank` group node + `born_lok` SCC table): about 300–600.
     - Group bwd: about 400–700.
     - Den/CorrR transport: about 400–700.
