# R192: let-in layer core, increments 1-2 (model record + checker definitions)

Run 192 (2026-12-05). Approved task: L core (R160) + β in the zeta image (R189 T2 (a)).
Outcome: two sound, compiling, verified increments; the gate arm itself is NOT wired, so the
native line is unchanged (see handoff). Tags: [B] built and proved, [M] measured, [I] inferred, [G] guess.

## Increment 1 [B]: model side, `container_model`

- `ModelNestedIndexedRealization.v`: the IBlock section (fixed point of an indexed block) is
  generalised in place into `Section IBlockG`, parameterised by an abstract model of the block
  instead of `realized_env_model Σ g` + `declared_minductive Σ kn md`:
  `hok : genv_ok g`, `hlen : iblock_inst_len md u`,
  `hind` (g_ind ≡ ind_sem on informative bodies at fitting parameters),
  `hrec` (rec_step ⇒ P on members). Lemmas `giblock_*`, `gleast_pred_app`.
  The old Section IBlock now consists of one-line wrappers (`exact (giblock_… )`) plus
  `iblock_decl_ind` / `iblock_decl_rec` (from `rm_ind` / `rm_rec`). Every old lemma keeps its name,
  statement and `Arguments` signature (checked with `About`), so no consumer changed.
  `iblock_inst_len` is a Definition so that `lia` does not pick it up in context.
- New `ModelNestedContainerModel.v` (functor, Includes ModelNestedZetaBlock):
  - `Record container_model g kn md u v := { cm_ok; cm_len; cm_ind; cm_rec }`.
  - `container_model_decl`: the instance for a declared block of a realized environment.
  - `cm_iblock_fixed_point`, `cm_iblock_least`, `cm_iblock_rec_interp`: the IBlock results for
    any container model.
  - `container_model_zeta`: if `mvp_zeta_block kn md = Some md'` and md is declared in a realized
    environment, then md' (NOT declared) has a container model at the same `g`, `kn`, `u`, `v`:
    the carrier is md's (`zb_ind_sem0`), induction for md' comes from md's (`rm_rec`) through
    `zt_rec_ih_rev` (rec_ih on c ⇒ rec_ih on the zeta ctor) and `zt_ctor_val`/`zt_fits_fwd`.
    Side condition `zt_block_recarg_ok kn md`: no recursive argument of md is hidden behind a let
    (if the zeta'd argument type decomposes to `tInd kn`, the original does too, with the same
    inductive and instance). Checkable by `zt_block_recarg_okb` (increment 2).

## Increment 2 [B]: checker definitions (`NestedMvpContainerZ.v`), not yet used by the gate

- `mvp_zeta_or kn c := if mvp_has_letb c then (zeta image or c) else c`;
  `mvp_container_z Σ k` = `mvp_container` composed with `mvp_zeta_or`; spec
  `mvp_container_z_spec` (disjunctive: the declared block or its zeta image), `_noletb`, `_none`.
- `mvp_icontainer_z kn cmd0 := if mvp_icontainer (mvp_npr_full cmd0) then true else
  mvp_icontainer (mvp_npr_full (mvp_zeta_or kn cmd0))` (lazy, old test first); `mvp_icontainer_z_of`.
- `zt_recarg_okb` / `zt_block_recarg_okb` with specs to `zt_recarg_ok` / `zt_block_recarg_ok`.

## Measurements [M] (archives in `design/r192/`)

- convSpec0 (`tests-long/ConvSpecDefs` `cs_md`), vm check `CsZ.v.txt`:
  `(mvp_has_letb, mvp_icontainer (npr_full), zeta image exists, mvp_icontainer_z, zt_block_recarg_okb)
  = (true, false, true, true, true)`: the zeta arm and the model side condition both hold on the
  only let-in container of the target.
- Native, `OCAMLRUNPARAM=o=120`, 3 interleaved rounds, medians (`native-lines.txt`; machine shared
  with other sessions, so absolute times are ~0.5 s above run 191's):
  - before pure (r190 binary): `gate {7,12,25} | cert {9} nkeys=21 keyfails={}` 16.4/7.5 s;
  - after pure (r192 real re-extraction of HEAD+this run): identical line, 16.3/7.5 s;
  - before ZCN (r190 binary): `gate {7,12,15,25} | cert {21} nkeys=37 keyfails={15,18}` 20.5/10.0 s;
  - ZCN + β-in-image SIMULATION (driver-only `zb_beta` on the zeta ctors, `TyList-zbeta.diff.txt`):
    `gate {7,12,25} | cert {21} nkeys=37 keyfails={15,18}` 22.7/10.1 s, failing fields exactly
    ctors 14/15/16 (q 11/11/10) in keys 15 and 18 (`kf-z-zbeta-sim.txt`). This is the expected
    acceptance line: β in the image fixes gate 15 without H3 and breaks nothing else.
  - Cost: the simulated β adds +2.2 s to the gate (20.5 → 22.7, +11%) over plain ZCN, i.e.
    ~+15% over the accepted bound 19.7 s [M]; not diagnosed further (the simulation β-normalises
    every term of every zeta'd ctor, a real arm could restrict to let-bound λ heads [I]).

## What remains for L (T1) [I]

1. Thread `mvp_container_z` through the born pipeline: `hk_decl` becomes disjunctive
   (decl or zeta image) in BornDen/KbxNp/BornTau/BornNp/BornBlock/BornOrc/BornDenMv/KbxTau;
   the ~15 proofs that unfold `mvp_container` (BornOrc, BornTau, SourceTransfer, Env, TauSource(G),
   BornChecks) case on `mvp_container_z_spec`; the model consumers (BornReal(Bwd), Tau, TauNewInd(G),
   TauNp, TauCopy, TauSource(G)) switch from `iblock_*` to `cm_iblock_*` with
   `container_model_decl` / `container_model_zeta`.
2. Copy typing for the zeta image: `mvp_zeta_on_inductive(_g)` (NestedMvpZetaTyping(G).v).
3. Gate wiring: freeze `_r191`, `if old then true else new` in ModelNestedBornFold/BornEnv.
Estimate unchanged from R160/R191 T3: 1050-2250 lines in total, of which ~470 are done [G].

## T2 (β in the zeta image) [I]

Not built. Two obstacles, both outside "zeta-image model argument":
- Model: β is not unconditionally sound in the set model (`interp (tApp (tLambda A b) v)` is
  `app (lam ⟦A⟧ f) ⟦v⟧`, which is junk unless ⟦v⟧ ∈ ⟦A⟧); the contraction needs domain membership
  from typing (as ModelNestedBetaInst's `beta_argc`/`mvp_betahdc_sound` do for the check side).
  [I] This is probably obtainable: the original ctor is typed in a wf environment, so the
  application `get_proj c` is typed and model soundness gives ⟦c⟧ ∈ ⟦A⟧ at each valuation; the
  cost is threading the ctor's typing derivation into `zt_carrier`/`zt_ctor_val` (today purely
  syntactic, no typing needed).
- Typing: the copy typing of a β-contracted image needs β subject reduction for the annotated
  PCUIC; there is no subject-reduction lemma in pcuic/ or setmodel/ (searched).
  The R189 redex annotation mismatch (`list@{625}` vs `list@{970}(up term)`) is exactly where
  a typed β step would need cumulativity of the annotation.
