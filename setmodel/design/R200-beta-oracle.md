# R200: hypothesis-free β route (H) for gate 15: the oracle check

Run 200, 2026-12-07, base `22d13f2ea`. This is a scratch-only run: no `.v` file was changed. The driver patch lives in the scratch build `r200/ty` and is archived in `design/r200/driver-patch.diff.txt`. Tags: [M] measured, [I] inferred, [G] guess.

## T1: what the relation must be, and whether the oracle proves it

The failing redex is in the zeta image of `convSpec0`, body 0, ctor 21 (`conv_iota_irrel`), index 1. It sits under 29 binders (smashed args and params). Archive: `r200/p200-oracle-probe.txt`. [M]

    node  sA=Type@{625}  sB=Type@{0⊔625}   A=term   B=list@{625} [term]
    λ     sA'=Type@{625} sB'=Type@{0⊔970}  A'=term  B'=list@{970} [up[Type@{625}→Type@{970}] term]
    bdom=true  lrel=false  nbeta2=false  infer(B)=Type@{0⊔625}  seqb(sB,sB')=false
    mvp_cv_rup (Γ,x:A) sB' B B' = true        (both o=base and o=pt181)

Here 625 means `MetaRocq.Common.BasicAst.625` and 970 means `Stdlib.Lists.List.970`.

**What the chain needs.** It follows the style of `mvp_nbeta2_sound`: it goes from B' to B, so that `b : B'` gives `b : B`, and Pi-injectivity is never needed.
- Step 1: `B' ≡ tUp sT sB' B : tSort sB'`, with sT the sort of B (`0⊔625`). This is `conv_Sym` of `conv_up_Ind` for `list`. `conv_up_Ind` needs:
  - `ind_variance list = Some v`, with the level position Irrelevant (otherwise 625 = 970 would be required);
  - `ind_movable`;
  - consistent instances;
  - up_shape of the args (`term` against `up term`);
  - `leq_sort (0⊔625) (0⊔970)`, i.e. **625 ≤ 970**;
  - `eq_sort` on the right.
- Step 2: `sch_lower` from `tUp sT sB' B` (at sB') to B (at sT). This needs `leq sT sB'`, which is the same 625 ≤ 970.
- Step 3: `sch_resort` sT → sB. It needs `eq_sort (0⊔625) (0⊔625)`, which holds trivially (`seqb`).

So the only universe fact needed is **625 ≤ 970** (leq, from the application annotation to the λ annotation). No equality is needed, and the reverse direction is not needed. Variance and movability of `list` come from the declaration. `mvp_cv_rup` returning true means `mvp_ru` accepted them (`mvp_varb` on 625 against 970 passes only at Irrelevant positions). [M+I]

**Oracle evaluation** (`ty.exe p200`) [M]:

    upb(625,970):  o=base true,  o=pt181 true
    upb(970,625):  false / false
    upb(644,970):  o=base true,  o=pt181 false
    cs_U leq0_universe_check 625<=970 : true      (raw ContextSet of typing_environment)
    cs_U leq0_universe_check 970<=625 : false

**Result.** The relation is proved three ways:
- by PT181 itself (`orct181`, already certified by `mvp_tab_certw`);
- by the run-184 base oracle;
- directly by `leq0_universe_check` on the environment's own constraints.

No new table pair is needed. [I] The stage env `arities_env (mk_global_env univs rest retro, ind_universes) kn md` carries the same `univs`. So the certified table, or `mvp_orc_check (global_constraints Σ)`, is sound there. The certificate is stated against `global_constraints typing_environment`; that it transfers to the stage env still has to be checked against the definition of `univs`.

The existing checker `mvp_cv_rup` (NestedMvpConvRup.v, run 116), with its soundness `mvp_ru_sound` / `mvp_cv_rup_sound`, is exactly the decision procedure for step 1. No new `mvp_lrel` arm has to be invented; the new case reuses it.

## T2: native simulation

The β pass is hooked into `mvp_zeta_ctor` (extracted ML; on only with flag `h`). It walks each ORIGINAL index and its zeta image in parallel. A candidate is a `tApp` whose ORIGINAL head is a `tRel` (a let-bound variable) and whose image head is a `tLambda`. A candidate is contracted to `b{0:=a}` only if the check passes:

    bdom A A' && (lrel sB' B' sB B || (infer(Γ,x:A) B = tSort sT && seqb sT sB && cv_rup (Γ,x:A) sB' B B'))

Here lk = lookup in the driver env, oki = `mvp_poly_inst`, and orc = the gate oracle. The check is a single pass (no re-contraction of created redexes), so it is NOT unconditional. Archive: `r200/timings-3rounds.txt`, `OCAMLRUNPARAM=o=120`, interleaved, load 3.80-4.24 (1 min avg). [M]

| exe | line | gate s (r1/r2/r3) | cert s |
|---|---|---|---|
| A run-198 exe | `gate {7,12,15,25} \| cert {21} nkeys=37 keyfails={15,18}` | 23.2 / 23.0 / 23.0 | 11.0 / 11.0 / 11.1 |
| B r200 exe, hook off | same as A | 23.2 / 23.1 / 23.0 | 11.2 / 11.1 / 11.0 |
| C r200 exe, `h` | **`gate {7,12,25} \| cert {21} nkeys=37 keyfails={15,18}`** | 24.5 / 24.4 / 24.6 | 11.3 / 11.2 / 11.3 |
| C with o=pt181 | same as C | 24.3 | 11.3 |
| negative control `hneg h` (empty oracle in the check) | same as A (gate 15 fails) | 23.3 | 11.1 |

- C hits the target line.
- Cost against the run-198 exe: gate +1.4 s (+6%), cert +0.2 s (+2%). Both are under the 10% reporting threshold, but gate 15 is now part of a run that is 1.5 s over the r188 ZCN bound of 23.0 s.
- The hook fired 1906 times with 0 refusals. The zeta image is recomputed at every call site (1 redex). With the empty oracle it fired 1851 times and refused all of them.
- Memoising the image per block would probably recover most of the +1.4 s. [G]

## T3: soundness sketch and sizing

**Typing (no Pi-injectivity, no hNorm/hInj).** New `mvp_nbeta3 lk oki Γ t` = `mvp_nbeta2 t` OR the cv_rup arm above. Proof of `mvp_nbeta3_sound`, a copy of the `mvp_nbeta2_sound` proof:
1. `inversion_tApp` gives hj/hB/hf/ha. `inversion_tLambda` gives hB' (B' : sB' under Γ,x:A') and hb (b : B').
2. `bdom` gives `mvp_ctx_retype`, so B', b hold under Γ,x:A.
3. `typing_wf_universes` on hB and hB' gives the `wf_universes` premises of `mvp_ru_sound`. `wf_local` comes from typing.
4. `mvp_cv_rup_sound` (or `mvp_ru_sound` after inverting `mvp_cv_rup`) gives `tUp sT sB' B ≡ B' : tSort sB'`. `conv_Sym` of that heads a new `mvp_sch` chain: `sch_conv` (B' to tUp sT sB' B), then `sch_lower` (needs `B : tSort sT` from `mvp_infer_app_sound`, wf sB', and `leq sT sB'` from `mvp_up_sound_ext` on the oracle answer that `mvp_cv_rup` checked), then `sch_resort` (seqb sT sB).
5. `mvp_sch_type` gives `b : B` under Γ,x:A. `conv_beta ... hj hB hb2 ha hf` then `conv_retarget`, exactly as in nbeta2.

So the relation is checked on the annotations themselves, and `conv_beta` applies at the node's own annotations. `conv_typing` (PCUICAnnotatedCumulTyping.v:195) then gives the contracted term the same type, as `mvp_nred2_sound` already uses it.

**Image well-formedness.** We need `on_constructor` for the contracted ctor, as an extension of `mvp_zeta_on_constructor_g`:
- ctx_inst of the contracted indices comes from the ctx_inst of the zeta image plus `conv_typing` per index.
- Gap: this transport is only immediate when later index types do not depend on earlier indices. `convSpec0` has the non-dependent indices `term -> term -> term` (fine here). In general a guard is needed (contract only where the remaining index telescope does not mention the position), or a ctx_inst-under-conversion lemma, which is bigger.
- `cstr_type` is recomputed by `mvp_ctor_type`. Positivity and nocase of indices are preserved by subst.

**Model.** We need `interp t ≡ interp t'` under tsat of the smashed telescope. `interp_beta_bodyh` / `GR.beta_fold_appg` (ModelNestedBetaInst.v) need `⟦a⟧ ∈ ⟦A'⟧`. Here a = `#18`, a telescope variable, and A' = A = `term`. Membership comes from tsat, as in `mvp_betahd2c_sound`'s context hypothesis. The model restriction is therefore "argument is a tRel whose declared type is A' (up to bdom)", or a membership oracle as in `beta_argc`. The ModelNestedZetaBlock agreement (`zs_interp`, `zt_ctors`, the index agreements) then has to compose with this lemma.

**Placement/threading (the main open cost).** `mvp_zeta_gd kn c` takes no environment. The check needs `lk`, `oki` and a sound oracle at that point. There are two options:
- (a) Thread `lk` and orc, with `mvp_up_sound` at the stage env, into `mvp_zeta_gd` and its call sites (NestedMvpBorn, NestedMvpIContainerIx x2, NestedMvpCompile, and their lemmas in about 10 files).
- (b) Make the oracle a function of the env (`mvp_orc_check (global_constraints Σstage)`), which needs no hypothesis but still needs the env's universes at the zeta site. `mvp_container rest k` passes only `rest`.

Option (b) avoids a soundness premise entirely. Its native cost was not measured: leq0 on cs_U per call, times 1906 calls.

**Size** [G, basis: `mvp_nbeta2_sound` ≈30 lines, zeta typing files 313+117, ModelNestedZetaBlock 1183]:
- [I] checker `mvp_nbeta3` + restricted parallel walk + new image function: 60-100
- [I] `mvp_nbeta3_sound`: 50-90
- [I] on_constructor / on_inductive of the β image (ctx_inst transport, non-dependence guard): 100-200
- [M] model β under tsat + agreement lemmas for the β image: 150-300
- [G] threading lk/oracle into `mvp_zeta_gd` and call-site lemmas, driver: 80-200
- Total: about 450-900 lines.

Everything is inside the approved list: β-contraction in the zeta image restricted to let-bound λ heads; universe-table certification (not even needed, since PT181 already contains the pair); lazy arms with frozen `_r198` if the new image function is introduced next to the old one. No hNorm/hInj and no per-stage hypothesis family is needed.

## Not determined
- That the certificate transfers formally to the stage env (identity of `univs` with `typing_environment` universes) [I].
- The native cost of option (b), and of memoising the image.
- Whether the stage-env typing sites (ModelNestedEnv.v:1891/3638/4261) can host the β image without new premises. This needs a read of those sites.
- The list variance itself was not printed (the probe's name lookup missed); it was inferred from `mvp_cv_rup = true`.
