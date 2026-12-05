# R189: xok-oracle context strengthening (T1 built), β-arm for lead_inst (T2 stopped), gate 25 diagnosis (T3)

Base 3d73f36b0. Archives are in `design/r189/` (all .txt). "ZCN" means the simulated env in which convSpec0 is replaced by its `mvp_zeta_block` image (driver flag `z`; see R188).

## Native line (real re-extracted code, `OCAMLRUNPARAM=o=120`, 3 interleaved runs; `r189/native-times.txt`)

| config | gate | cert |
|---|---|---|
| pure, before (r188 binary) | {7,12,25}, 16.0/16.0/16.0 s | {9} nkeys=21 keyfails={}, 7.4/7.3/7.3 s |
| pure, after | {7,12,25}, 15.7/15.9/15.7 s | {9} nkeys=21 keyfails={}, 7.2/7.2/7.2 s |
| ZCN, before | {7,12,15,25}, 19.9/20.0/19.9 s | {21} nkeys=37 keyfails={15,18}, 9.7/9.7/9.7 s |
| ZCN, after | {7,12,15,25}, 19.6/19.9/19.5 s | {21} nkeys=37 keyfails={15,18}, 9.6/9.6/9.5 s |
| ZCN, after, hacks H1P+H2+H3 | {7,12,25}, 19.6/19.7/19.6 s | {} nkeys=37 keyfails={}, 11.8/11.8/11.8 s |

The pure line is unchanged. The ZCN headline line looks the same before and after, because keys 15/18 still fail on other fields (C2b ctors 14/15/16 and the PROJ class). The T1 effect shows at field level:

- `ty.exe z kf`, before (`kf-z-before.txt`): conv_delta (ctor 24) q5 fails in keys 15 and 18.
- After (`kf-z-after.txt`): conv_delta q5 is gone in both keys.
- Remaining failing fields: ctor 14 q11, 15 q11, 16 q10 (C2b), and 22 q12, 26 q26/q29, 27 q24/q27 (PROJ class).

Hacks remaining are in the r189 patch (`TyExt-hacks-r189.patch.txt`):

- **H1P** replaces H1N. It accepts the xok condition only when X contains `PROJ(`, i.e. only the tProj arm, which is not approved. H1N's strengthened-oracle half is now real code.
- **H2**: C2b upper bound.
- **H3**: gate 15 forced true.

With H1P alone, only ctors 14/15/16 fail (`kf-z-h1p.txt`).

## T1: built and proved

All changes are additive and none is a public statement. Diff: +130/-4 over 4 files.

- `NestedMvpXOracle.v`:
  - `mvp_xo_strg wf x i p doms` returns (doms', σ, τ). It keeps dom i iff `wf 0 B` or `x` mentions `#i` (lazy `if`). Kept doms get σ ↦ `tRel i` and τ ↦ `tRel p`; dropped doms get τ ↦ `tRel 0`.
  - `mvp_xo_strg_spec`.
  - `mvp_xoko_s cvy ue doms x A`: computes x' := τ-substituted x. If `subst σ 0 x' == x`, it runs the existing `mvp_xoko_c` on (doms', x'); otherwise false.
  - `mvp_xoko_s_inv`.
- `ModelNestedTauSource.v`: `tau_xokus_mem_mt`. Its hypothesis is the same as `tau_xoku_mem_mt`'s. The proof goes through γ' := `subst_env σ 0 γ`, `interp_subst`, `tau_xoku_mem_mt` on (doms', x'), and `interp_closed` for A, which is closed by `mvp_xoko_c_inv`.
- `ModelNestedBetaInst.v`:
  - The old definition is frozen as `born_xokc_r188`.
  - New `born_xokc := if born_xokc_r188 … then true else if mvp_is_app Y then mvp_xoko_s rest (mvp_xo_cvu rest) ue D x A else false`.
  - The old lemma is kept as `born_xokc_r188_mem`. `born_xokc_mem` gains one premise for the new arm.
- `ModelNestedBornOrc.v`: `born_hk_xokc` discharges that premise with `tau_xokus_mem_mt`.

**Deviation from the brief's wording.** The brief says to drop non-wf doms "unreferenced by x or by inner doms". The keep rule here tests only x. This is sound because the semantic proof needs memberships only for the wf doms, which are closed (`mvp_wfu 0`). The σ round-trip check guarantees that x' is x with the dropped variables removed. Acceptance can only grow, since the arm runs after the frozen oracle.

## T2: STOPPED, nothing built

The check side is the wrong place.

- `mvp_lead_instb_g`'s ic must satisfy `mvp_lic_sound`: `lic Γ ts Δ -> … -> ctx_inst (lift_typing typing) Γ ts Δ` (NestedMvpCtorTyping.v:887). That is typing of the ORIGINAL indices.
- A β-normalising arm would therefore need subject expansion, which fails in general and fails here concretely. The redex `(λ x:term. rev@{List.970} …) @ c` carries the tApp codomain annotation `list@{BasicAst.625} term`, while the λ infers `Π x:term. list@{970}(up term)`. So the original index is not typable by `type_App` as annotated (R188 T2).

Options (decision needed):

- (a) The zeta image β-contracts substituted λ heads, so the redex never exists. This is part of the zeta layer / L. GUESS 150-400 lines.
- (b) A cumulative, up-erasing tApp annotation rule in inference/ctx_inst. This changes the cv oracle (cause-C-like). GUESS 300-600 lines.
- (c) Weaken `mvp_lic_sound` to a semantic statement. This is a statement change cascading through BornL10/BornMt/BornLp.

Gate 15 under ZCN without H3 remains failing (row "ZCN, after").

## T3: gate 25 diagnosis (scratch only; `main.ml.txt` modes `g25`, `g25n`)

Gate 25 is xokb[0] = `tau_block_okb tg mt` (ModelNestedTauCorr.v:103). The failing conjunct is `tau_field_okb`, class `ik_fixed` with `tau_free tg` = false: a field mentions the target outside a recognised recursive position.

- **Pure** (`g25-pure.txt`): exactly 1 failure.
  - Body 0 (typing), ctor 14 type_Conv, q=8: `convSpec0.0 [#9 #8 (λ Σ Γ _ _. up[…](target.0 […])) #7 #6 #4 #3 (term#c3 [#2])]`.
  - The target is passed as an argument to the uncopied convSpec0. This is cause L, consistent with R186.
- **ZCN** (`g25-z.txt`): 60 failures over 38 bodies, all ik_fixed with free=false.
  - 22 in each convSpec0 copy (bodies 16, 19), plus All_local_env, conv_ctx_inst_ass, case_side_info, All_cons, prim_array_hyps, conv_prims_array, ctx_inst_ass, All2_cons and All2i_cons.
  - 42 have a constant head applied to a λ that mentions the target (lift_typing0 25, conv_mfixpoint(_up) 8, conv_branches 2, conv_predicate 2, on_def_* 3, is_irrelevant).
  - 18 are β/upA-β only.
  - Smallest witness: conv_ctx_inst_ass q10 `(λ Γ t u A. convSpec0.0[… target …]) @ #8 @ #4 @ #3 @ #5`.
- **δβ probe** (`g25n-z.txt`): an untyped whd with β, upA-β, head δ and zeta, applied inside target-mentioning subterms.
  - All 60 STILL fail after it: 24 leave stuck CASE (e.g. j_term from lift_typing0), 34 leave the target under other nested inductives (All2, All3, sigT, prod, conv_ctx_inst), 1 a nested convSpec0.0, and 1 is a λ-head All2i_cons the probe missed.
  - Typed β agreed with untyped β everywhere.
- **Verdict:** gate 25 is not a new class. Pure: cause L. ZCN: the C2b/L fallout. The target is reached through nested inductives that need their own copies, which is the L layer itself, not a tau classification arm.
- **"What fails next" under an upper-bound hack:** NOT measured natively; no gate-25 hack was built. Inference from the r188/r189 upper bound: with H1P+H2+H3 the gate is {7,12,25}, and gate 25 is the only xokb conjunct failing. So with gate 25 forced, the expectation is gate {7,12}, cert {}. [inferred, not run]
- **Line estimate:** a δβι-normalising tau arm would not suffice by the probe above. Fixing gate 25 = L (nested copies of the inductives reached through convSpec0 args). Basis: the R186/R187 L estimate of 1050-2250 lines. [GUESS]

## Verification

- `make -f Makefile.rocq -j8 real-all`: exit 0. `make -q real-all` = 0. `check-build-coverage.py` = 0.
- PA10 is byte-identical to `design/r185/PA10.out.txt` (2117 lines).
- `make -j8 long-test-cs long-test-typing`: exit 0 in 32:18, after deleting the stale tests-long .vo (`longcs-tail.txt`).
- No Admitted/admit/Axiom/Parameter/&&/|| in added lines.

### Compile times (`rocq c … -o scratch`, `OCAMLRUNPARAM=o=120`; `compile-times.txt`)

Idle machine, 3 interleaved rounds, old vs new:

| file | old (s) | new (s) |
|---|---|---|
| NestedMvpXOracle | 4.60 / 4.59 / 4.69 | 4.66 / 4.65 / 4.76 (+1.3%) |
| ModelNestedBetaInst | 8.15 / 8.05 / 8.16 | 8.27 / 8.11 / 8.18 (+0.8%) |
| ModelNestedTauSource | 18.98 / 19.05 / 19.34 | 19.35 / 18.99 / 19.37 (+0.9%) |

- The first, loaded run (concurrent with long tests) had a BetaInst outlier (8.01 → 8.90). The idle re-run does not reproduce it.
- ModelNestedBornOrc: 9.45-9.77 s new. The old file cannot be compiled against the new chain. `-time` shows that its post-Require sentences sum to 0.40 s, the rest is loading (`BornOrc-time.txt`), and the changed `born_hk_xokc` proof costs ≤ 0.01 s.
- ModelNestedEnv: 20.6-20.9 s.
- ModelNestedEnvTests: 94.2 / 95.3 / 94.9 s (loaded), and 103.59 s in the real-all build. Baseline 102-105 s.
