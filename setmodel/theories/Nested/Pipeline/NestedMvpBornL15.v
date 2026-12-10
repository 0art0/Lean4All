(* Distributed under the terms of the MIT license. *)
(** * Run 122 (T2, class c6): the born acceptance over the subset-selection
    open-argument oracle

    The β-field test of the entry and key checks accepts an open argument
    of a β-field through the oracle [mvp_xoko] (NestedMvpXOracle.v), which
    lowers the argument under the longest suffix of closed field domains.
    It refuses an argument that mentions a field before a non-closed
    domain ([conv_delta], field 5 of the [convSpec0] containers of
    [typing]) and an argument with a primitive projection of a
    universe-polymorphic record ([conv_fix], [conv_quot_ind],
    [conv_quot_lift]).  [mvp_xoko_x] (NestedMvpXOracleS.v) is [mvp_xoko]
    first and otherwise the oracle that selects every closed domain and
    checks the levels of the lowered argument through projections.

    The checks of NestedMvpBornL12.v are parametric in the oracle; this
    file instantiates them:

    - [mvp_born_okb_gul15k], [mvp_born_okb_gul15b], [mvp_born_okb_gul15s]:
      the born-aware acceptance at [mvp_xoko_x], the key check being a
      parameter, at the born block, at the block of the share;
    - [mvp_born_okb_gul15]: the acceptance [mvp_born_okb_gul14] first, the
      new ones only when it fails (additive and lazy);
      [mvp_born_okb_gul15_of_gul14], [mvp_born_okb_gul15_inv];
    - the consumers [born_ctor_idx_any_lv15], [born_ctor_typed_lv15],
      [born_ctor_any_typed_lv15]: the table forms of the constructor
      typing (NestedMvpBornMtB.v) at the run 121 conversion oracles and
      at [mvp_xoko_x], by its soundness [mvp_xoko_x_sound]
      (NestedMvpXOracleSTyp.v).

    Nothing here is wired into the gate.  No new hypothesis, no fuel. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses PCUICSubslet.
From MetaRocq.SetModel Require Import SupportedNestedSpec
  NestedMutualDeclarations NestedMutualSyntax NestedMutualChecking
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpConv
  NestedMvpBornIxC NestedMvpBornIxW NestedMvpBornBeta2 NestedMvpBornNu NestedMvpShareChecks NestedMvpBornChecksN3
  NestedMvpBornLevels NestedMvpBornIxAll NestedMvpBetaChain NestedMvpBornSortEq NestedMvpBornUp
  NestedMvpArgsMt NestedMvpArgUp NestedMvpArgSOpen NestedMvpArgSOpenZ NestedMvpBornN5
  NestedMvpRechainD NestedMvpRechainTyping NestedMvpArgSOpenZ11 NestedMvpSrcArity NestedMvpArgSOpenZ12
  NestedMvpBornN12 NestedMvpArgSOpenZ13 NestedMvpBornN14 NestedMvpArgSOpenZ14 NestedMvpArgSOpenD15 NestedMvpBornGxS NestedMvpConvRup NestedMvpBornGx NestedMvpILead
  NestedMvpBornTyping NestedMvpBornIdx NestedMvpBornCtor NestedMvpBornOld NestedMvpBornLx NestedMvpBornKeyS NestedMvpLateG NestedMvpBornLeadGx NestedMvpInferP NestedMvpBornLp NestedMvpConvRup2 NestedMvpBornL10 NestedMvpBetaMt NestedMvpBornMt NestedMvpConvD10 NestedMvpBornL11
  NestedMvpBornFields NestedMvpBornMtB NestedMvpBornLeadGx2.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity.NestedMvpCopyArity MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS.NestedMvpBornN15.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN14.NestedMvpBornN13 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornLeadX MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornMtB.NestedMvpBornCtorB.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnv.
From MetaRocq.PCUIC Require PCUICContextConversionTyp.
From MetaRocq.SetModel Require Import NestedMutualChecking NestedStagedTyping NestedInductiveRenaming NestedMvpTyping
  NestedMvpNorm NestedMvpNormPass NestedMvpNctConv NestedMvpXOracle
  NestedMvpBetaX NestedMvpXOracleS NestedMvpBornL12.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpXOracleS.NestedMvpXOracleSTyp.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section Acc15.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (acb : option LevelSet.t -> mutual_inductive_body -> list nested_binder -> mvp_key -> mutual_inductive_body -> bool).

Local Abbreviation lic10 := (mvp_lic_p (mvp_copy_cvy10 Σ) Σ).
Local Abbreviation lsc10 := (mvp_lsc_p (mvp_copy_cvy10 Σ) Σ).

Definition mvp_born_okb_gul15k (kb : mvp_bshared -> bool) (Lf : mvp_btab -> LevelSet.t) (b : mvp_bshared) : bool :=
  mvp_born_okb_gulb sb Σ kn target md acb (mvp_copy_dv10 Σ) lic10 lsc10 (mvp_xoko_x Σ) kb Lf
    (lookup_global Σ) mvp_poly_inst (mvp_copy_cvy10 Σ) b.

Definition mvp_born_okb_gul15b : (mvp_btab -> LevelSet.t) -> mvp_bshared -> bool :=
  mvp_born_okb_gul15k (mvp_born_keyb_bgb sb Σ target md lic10 lsc10 (mvp_xoko_x Σ)).

Definition mvp_born_okb_gul15s : (mvp_btab -> LevelSet.t) -> mvp_bshared -> bool :=
  mvp_born_okb_gul15k (mvp_born_keyb_shgb sb Σ target md lic10 lsc10 (mvp_xoko_x Σ)).

(** Additive and lazy: the acceptance of NestedMvpBornL12.v first, the ones
    at the new oracle only when it fails (the key check at the born block
    first). *)
Definition mvp_born_okb_gul15 (Lf : mvp_btab -> LevelSet.t) (b : mvp_bshared) : bool :=
  if mvp_born_okb_gul14 sb Σ kn target md acb Lf b then true else
  if mvp_born_okb_gul15b Lf b then true else mvp_born_okb_gul15s Lf b.

Lemma mvp_born_okb_gul15_of_gul14 Lf b : mvp_born_okb_gul14 sb Σ kn target md acb Lf b -> mvp_born_okb_gul15 Lf b.
Proof. rw /mvp_born_okb_gul15. by move=> ->. Qed.

Lemma mvp_born_okb_gul15_of_gul15b Lf b : mvp_born_okb_gul15b Lf b -> mvp_born_okb_gul15 Lf b.
Proof. rw /mvp_born_okb_gul15. move=> ->. by destruct mvp_born_okb_gul14. Qed.

Lemma mvp_born_okb_gul15_of_gul15s Lf b : mvp_born_okb_gul15s Lf b -> mvp_born_okb_gul15 Lf b.
Proof. rw /mvp_born_okb_gul15. move=> ->. destruct mvp_born_okb_gul14; [done|]. by destruct mvp_born_okb_gul15b. Qed.

(** An accepted table is accepted by the acceptance of NestedMvpBornL12.v,
    or passes every conjunct of the born-aware acceptance at the new
    oracle with the key check at one of the two blocks. *)
Lemma mvp_born_okb_gul15_inv Lf b : mvp_born_okb_gul15 Lf b ->
  (mvp_born_okb_gul14 sb Σ kn target md acb Lf b = true) +
  {kb : mvp_bshared -> bool &
    (mvp_born_okb_gul15k kb Lf b = true) ×
    ((kb = mvp_born_keyb_bgb sb Σ target md lic10 lsc10 (mvp_xoko_x Σ)) +
     (kb = mvp_born_keyb_shgb sb Σ target md lic10 lsc10 (mvp_xoko_x Σ)))}.
Proof.
  rw /mvp_born_okb_gul15.
  destruct (mvp_born_okb_gul14 sb Σ kn target md acb Lf b) eqn:e14; [intros _; left; reflexivity|].
  destruct (mvp_born_okb_gul15b Lf b) eqn:e15 => h; right.
  - eexists. split; [exact e15|]. left. reflexivity.
  - eexists. split; [exact h|]. right. reflexivity.
Qed.

(** The conjuncts of the acceptance at the new oracle. *)
Definition mvp_born_okb_gul15k_inv kb Lf b :
  mvp_born_okb_gul15k kb Lf b -> _ :=
  mvp_born_okb_gulb_inv sb Σ kn target md acb (mvp_copy_dv10 Σ) lic10 lsc10 (mvp_xoko_x Σ) kb Lf
    (lookup_global Σ) mvp_poly_inst (mvp_copy_cvy10 Σ) b.
End Acc15.

(** ** The consumers at the run 121 conversion oracles and the new
    open-argument oracle *)
Section Consumers15.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) {hup : mvp_up_sound (global_constraints Σ0)} {hpxs : mvp_px_sound hxf} (wfΣ0 : wf Σ0).

Definition born_ctor_idx_any_lv15 kn target md ik keys T hud fkn ftg onI hblk hpa hidx hcps0 wfΣt mtb hmtb ue hue :=
  born_ctor_idx_any_mtb (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv10 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0)
    (lic := mvp_lic_p (mvp_copy_cvy10 Σ0.(declarations)) Σ0.(declarations))
    (hlic := mvp_lic_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_p _ _ (mvp_cvy_le_cvy10 Σ0.(declarations)))
    (lsc := mvp_lsc_p (mvp_copy_cvy10 Σ0.(declarations)) Σ0.(declarations))
    (hlsc := mvp_lsc_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlsc_of := mvp_lsc_le_p _ _)
    (xo := mvp_xoko_x Σ0.(declarations) ue)
    Σ0 kn target md ik keys T wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0
    (mvp_xoko_x_sound Σ0 kn target md _ wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0 ue hue)
    wfΣt mtb hmtb ue hue.

Definition born_ctor_typed_lv15 kn target md ik keys T hud fkn ftg onI hblk hpa hidx hcps0 wfΣt mtb hmtb ue hue :=
  born_ctor_typed_mtb (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv10 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0)
    (lic := mvp_lic_p (mvp_copy_cvy10 Σ0.(declarations)) Σ0.(declarations))
    (hlic := mvp_lic_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_p _ _ (mvp_cvy_le_cvy10 Σ0.(declarations)))
    (lsc := mvp_lsc_p (mvp_copy_cvy10 Σ0.(declarations)) Σ0.(declarations))
    (hlsc := mvp_lsc_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlsc_of := mvp_lsc_le_p _ _)
    (xo := mvp_xoko_x Σ0.(declarations) ue)
    Σ0 kn target md ik keys T wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0
    (mvp_xoko_x_sound Σ0 kn target md _ wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0 ue hue)
    wfΣt mtb hmtb ue hue.

Definition born_ctor_any_typed_lv15 kn target md ik keys T hud fkn ftg onI hblk hpa hidx hcps0 wfΣt mtb hmtb ue hue :=
  born_ctor_any_typed_mtb (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv10 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0)
    (lic := mvp_lic_p (mvp_copy_cvy10 Σ0.(declarations)) Σ0.(declarations))
    (hlic := mvp_lic_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_p _ _ (mvp_cvy_le_cvy10 Σ0.(declarations)))
    (lsc := mvp_lsc_p (mvp_copy_cvy10 Σ0.(declarations)) Σ0.(declarations))
    (hlsc := mvp_lsc_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlsc_of := mvp_lsc_le_p _ _)
    (xo := mvp_xoko_x Σ0.(declarations) ue)
    Σ0 kn target md ik keys T wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0
    (mvp_xoko_x_sound Σ0 kn target md _ wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0 ue hue)
    wfΣt mtb hmtb ue hue.
End Consumers15.
