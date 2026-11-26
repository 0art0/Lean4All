# R129 — option (A′): measurement and implementation plan

Status: measurement done (recorder only), plan only, **no A′ theory built**.
A′ (approved by the user, see `R122-convSpec0.md` §2–§4): the non-uniform DATA
parameters of a block (here `convSpec0`'s last parameter `Γ : context`,
`ind_npars = 5`, `ind_npars_rec = 4`) are treated as captures of the original
bodies (leading indices / leading constructor fields), instead of making the
whole born chain refuse the block through `mvp_block_okb`'s third conjunct.

## 1. Measurement (recorder only, cert417 table)

Emulation (`upb-recorder/r129/aprime/apr_emulation.v`, env flag `APR=1`): in the
environment, `convSpec0` is replaced by the declaration where its last
`npars - npars_rec` parameters become leading indices: `ind_params := skipn k`,
`ind_indices := ind_indices ++ Γs`, every constructor gets `cstr_args ++ Γs`,
conclusion indices `tRel (#args + ...) :: indices`, `cstr_arity + k`;
`ind_type`, `cstr_type` and every `tInd convSpec0 args` occurrence are untouched
(same de Bruijn layout). For the born table this is the layout A′ produces
(Γ = one more capture of the original bodies). It is an emulation of the
SOURCE shape, not of the A′ model; the KK layout is the present one
(old compile for containers).

### 1.1 `typing` as top block (`DIAG=str:tbk`)

| | baseline (APR=0) | A′ emulation (APR=1) |
|---|---|---|
| table entries | 78 | 77 |
| born block | bodies=83, fields_bad=0 | bodies=80, fields_bad=0 |
| key graph | keys=78 copies=82 edges=180 acyclic=0 | keys=77 copies=79 edges=115 acyclic=0 |
| keys on/above a cycle | 14: 15,18,22–26,29,39–41,55–57 | 13: 15,21–25,28,38–40,54–56 |

- Keys 15 and 18 were the SAME container (old compile of `convSpec0`, 3 bodies)
  at two values of the non-uniform argument Γ (nargs=5). Under A′ they merge
  into one key 15 (nargs=4): one key and 3 copies fewer, 65 edges fewer.
- **The cycle does NOT disappear.** It now goes through key 15: key 15's copy
  (old 3-body compile of convSpec0) points to born keys 24, 25, ... and those
  point back to 15 (exactly the old pattern with 18 renamed 15; see
  `tbk_apr1.cycle_keys.txt`).
- Consequence: the cycle is a property of the KK layout (container of a key =
  OLD compile, whose bodies contain the born keys of its own fields), not of
  the non-uniform parameter. What removes it is the born arm of L7 (the
  container of key 15 = the plain born block of convSpec0, whose key graph is
  acyclic, maxrank 2 — see 1.2). The R122 §3 expectation "cycle vanishes under
  A′" only holds together with that born arm.

### 1.2 `convSpec0` as top block (`TOPC=1`)

| check | baseline | A′ emulation |
|---|---|---|
| `mvp_block_okb` | 0 (npars 5, npars_rec 4) | **1** (npars 4) |
| entries 0 (conv_ctx_inst), 3 (conv_prims): capS / key.beta | FAIL / FAIL | **pass / pass** (ncaps 0→1) |
| other entries 1,2,4–9 | pass | pass (ncaps +1 each) |
| born block `fields_bad` (code 4, "fixed field not free of target") | 11 | **1**: body 0 ctor 12 (conv_Case) field 24 |
| `mvp_origs_validb_bsh` | 0, conv_Case field 23 | 0, conv_Case field 24 (same field, shifted) |
| born key graph | acyclic, maxrank 2 | keys=10 copies=10 edges=5 acyclic=1 maxrank=2 |

So A′ removes every Γ-induced failure (block_okb, the two beta arguments,
10 of 11 τ fields); the one left is the conv_Case field (the case predicate /
`case_info` field, closed constant, no source, mentions the target), which is
independent of A′ and also blocks the old route. Distinct oracle queries grew
(71→77 on is4), all answered by cert417 (recorder table; not re-certified).

## 2. What changes shape (definitions / theorems)

Principle: additive. New `*_np` names; every old statement is the special case
`k := npars - npars_rec = 0` (proved as a corollary, old names kept).

L1 syntactic (decidable side, `NestedMvp*`):
- `mvp_block_okb` (NestedMvpTarget.v:3239): new `mvp_block_okb_np` with third
  conjunct `ind_npars_rec <= #|ind_params|` and the non-uniform params assumed
  (`decl_body = None`), target-free and not key arguments. `mvp_block_okb md ->
  mvp_block_okb_np md`. ~60 lines.
- `mvp_npars_eq`, `mvp_rename_arities` (NestedMvpCtorTyping.v:1116,1126): `_np`
  versions over `ind_npars_rec`; arities renaming keeps all params in `ind_type`
  (no change of `ind_type`), so `rename_mib_agree` is stated on the shifted
  params. ~200 lines, new file (do not edit CtorTyping).
- The born compile: the non-uniform params become the first captures of every
  original body (`caps i := k + caps_old i`); `mvp_capture`/`mvp_born_pre_env`
  get a `k` argument; the copy-as-container side is unchanged (copy =
  container untouched). ~400–700 lines.
- `hblk` consumers in the born chain (66 files mention `mvp_block_okb`; the ones
  on the born route: NestedMvpBornBody.v:443 `mvp_born_target_environment`,
  ModelNestedBornStep.v:17, ModelNestedKKBorn.v:85/121, BornOrigBx/OrigCv,
  BornBodiesFinal{,U2,U3}, FinalStep{U,U2,U3}): `_np` twins taking
  `mvp_block_okb_np`; old ones become corollaries. ~400–800 lines (mostly copies).

L2 model (`ModelNested*`):
- Section NewIndG (ModelNestedTauNewIndG.v:53): hypotheses `mt_params`,
  `mt_npars : mt.(ind_npars) = #|md.(ind_params)|` and `caps0 : caps i = 0`
  (lines 63, 104, 955) generalise to `mt_npars_np : mt.(ind_npars) =
  ind_npars_rec md` with the dropped params as captures, `caps i = k`. The τ
  realisation already erases `skipn (caps p.1)`; the work is the
  index-transfer of the captured Γ in `tau_ind_sem_transfer` (line 235) and
  `tau_env_model_cons` (912). ~500–900 lines.
- `nested_tau_step_at` (ModelNestedTauGenv.v:192): `_np` version where the
  target block's params are `skipn k`. ~150 lines.
- `classify_ifield` (ModelNestedIndexedRealization.v:49) at
  `n = ind_npars_rec`: the indexed realisation is at fixed params; captured
  params are classified as constant fields. ~200–400 lines.

L3 environment fold: born arm of L7 (`mvp_mutualize_kk` with the born compile
as container, NestedMvpMutualizeKK.v:60/68) — needed for the cycle (1.1),
independent of A′ but required for `typing`. Estimate as in R122-L6:
~800–1500 lines.

Total A′ (L1+L2): about 1900–3700 lines; with L3 about 2700–5200. Consistent
with R122's 2300–4000 for A′ alone.

## 3. `ModelNestedEnvTests.v` (protected — NOT edited, report only)

- Lines 514–519 `nuvec_block` (vec with `ind_npars_rec = 0`) and the Examples
  at 1990–1996 (`nuvec_no_keys`, `nuvec_fields_rejected`, `nuvec_rejected`,
  `nuvec_rejected_cap`): they evaluate the OLD names (`mvp_keys`,
  `mvp_fields_okb`, `mvp_nested_okb`, `mvp_nested_cap_okb`), which A′ keeps
  unchanged (additive `_np` names), so they keep their values and need no edit.
- If later the live checker switches to the `_np` checks, `nuvec` must stay
  rejected: its non-uniform parameter is the one receiving the nested
  occurrence (`vec Tree n`), so A′ restricted to target-free non-uniform
  parameters still refuses it. A new test "accepted: target-free non-uniform
  parameter" would be added in a NEW test file, not in the protected one.
- The `mvp_block_okb_x` rows (lines 3159, 3658, 3705, 3752) are unchanged.

## 4. Layered order and sizes

1. A1 `mvp_block_okb_np` + spec + `old -> np` (~60).
2. A2 born compile with `k` leading captures, recorder re-run of 1.2 on the
   real definitions (expect the same numbers) (~400–700).
3. A3 syntactic typing of the born block at `ind_npars_rec` (`_np` of
   `mvp_npars_eq`, `mvp_rename_arities`, ctor typing hooks) (~600–1000).
4. A4 model: NewIndG / τ step / indexed realisation `_np` (~850–1450).
5. A5 born chain `_np` twins up to `nested_target_step_born_final_np` (~400–800).
6. A6 (independent, needed for `typing`) born arm of L7 and the KK fold;
   then re-measure the key graph of `typing` (expected acyclic).
7. Separately: the conv_Case field (fields_bad=1 / origs_valid=0) on convSpec0.

Stop conditions to watch: A4 may need the model's indexed realisation to quantify
over the captured parameter (fixed params today); if that changes
`indexed_rec`'s statement rather than adding a generalisation, stop and ask.
