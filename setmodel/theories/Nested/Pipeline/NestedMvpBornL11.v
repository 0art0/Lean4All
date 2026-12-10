(* Distributed under the terms of the MIT license. *)
(** * Run 121 (D120-1): the born acceptance at the oracle with a delta step
    under a lift

    [mvp_cv_d10] (NestedMvpConvD10.v) extends the certified index oracle
    [mvp_cv_d9] additively: lowering after one certified delta step of a
    transparent constant under a lift.  This file propagates it to the
    acceptance, as NestedMvpBornL10.v and NestedMvpBornMt.v did for
    [mvp_cv_d9]:

    - the oracles [mvp_copy_dv10] (index oracle), [mvp_copy_cvy10] (lead
      and born-field oracle) and [mvp_copy_cv10] (oracle of the consumers),
      each above its run 120 counterpart and sound in every extension of a
      well-formed environment;
    - the acceptances [mvp_born_okb_gul12] (key check at the block of the
      share) and [mvp_born_okb_gul12b] (key check at the born block) at
      these oracles, implied by [mvp_born_okb_gul10] and
      [mvp_born_okb_gul10b];
    - [mvp_born_okb_gul13]: the run 120 acceptance [mvp_born_okb_gul11]
      first, the two new ones only when it fails (additive and lazy), with
      its inversion [mvp_born_okb_gul13_inv];
    - the consumer theorems at the new oracles
      ([born_ctor_idx_any_lv11], [born_ctor_typed_lv11],
      [born_ctor_any_typed_lv11] and their [_mt] forms at a reference
      block).

    No new typing rule, no new hypothesis: the consumers are the existing
    theorems instantiated at sound oracles. *)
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
  NestedMvpBornTyping NestedMvpBornIdx NestedMvpBornCtor NestedMvpBornOld NestedMvpBornLx NestedMvpBornKeyS NestedMvpLateG NestedMvpBornLeadGx NestedMvpInferP NestedMvpBornLp NestedMvpConvRup2 NestedMvpBornL10 NestedMvpBetaMt NestedMvpBornMt NestedMvpConvD10.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity.NestedMvpCopyArity MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS.NestedMvpBornN15.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN14.NestedMvpBornN13 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornLeadX.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnv.
From MetaRocq.PCUIC Require PCUICContextConversionTyp.
From MetaRocq.SetModel Require Import NestedMutualChecking NestedStagedTyping NestedInductiveRenaming NestedMvpTyping
  NestedMvpNorm NestedMvpNormPass NestedMvpNctConv NestedMvpXOracle.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section Oracles.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.

Definition mvp_copy_dv10 (D : global_declarations) : context -> Sort.t -> term -> term -> bool :=
  mvp_cv_d10 (lookup_global D) mvp_poly_inst D.

Lemma mvp_copy_dv10_of_dv9 D Γ s T B : mvp_copy_dv9 D Γ s T B -> mvp_copy_dv10 D Γ s T B.
Proof. exact (mvp_cv_d10_of_d9 (lookup_global D) mvp_poly_inst D Γ s T B). Qed.

Definition mvp_copy_cv10 (Σ : global_declarations) : context -> Sort.t -> term -> term -> bool :=
  mvp_cv_or (mvp_copy_cv Σ) (mvp_copy_dv10 Σ).

Definition mvp_copy_cvy10 {cf : checker_flags} (Σ : global_declarations) : context -> Sort.t -> term -> term -> bool :=
  mvp_cv_or (mvp_copy_cvy Σ) (mvp_copy_dv10 Σ).

Lemma mvp_copy_cvy10_of_cvy9 {cf : checker_flags} Σ Γ s T B : mvp_copy_cvy9 Σ Γ s T B -> mvp_copy_cvy10 Σ Γ s T B.
Proof.
  rw /mvp_copy_cvy9 /mvp_copy_cvy10 /mvp_cv_or. case: mvp_copy_cvy => //.
  exact (mvp_copy_dv10_of_dv9 Σ Γ s T B).
Qed.

Lemma mvp_cvy_le_cvy10 {cf : checker_flags} (Σ : global_declarations) : mvp_cvy_le Σ (mvp_copy_cvy10 Σ).
Proof. exact (mvp_cvy_le_or Σ _). Qed.

Lemma mvp_copy_dv10_sound {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} (Σ0 : global_env) {hup : mvp_up_sound (global_constraints Σ0)} (wfΣ0 : wf Σ0) φ :
  mvp_cv_sound (Σ0, φ) (mvp_copy_dv10 Σ0.(declarations)).
Proof.
  exact (mvp_cv_d10_sound (lookup_global Σ0.(declarations)) mvp_poly_inst (Σ0, φ) wfΣ0 (fun _ => eq_refl)
    (mvp_poly_inst_sound (Σ0, φ)) Σ0.(declarations)).
Qed.

Lemma mvp_cvx_sound_cv10 {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} (Σ0 : global_env) {hup : mvp_up_sound (global_constraints Σ0)} (wfΣ0 : wf Σ0) :
  mvp_cvx_sound Σ0 (mvp_copy_cv10 Σ0.(declarations)).
Proof. apply (mvp_cvx_sound_or Σ0 wfΣ0). exact (mvp_copy_dv10_sound Σ0 wfΣ0). Qed.

Lemma mvp_cvx_sound_cvy10 {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} (Σ0 : global_env) {hup : mvp_up_sound (global_constraints Σ0)} (wfΣ0 : wf Σ0) :
  mvp_cvx_sound Σ0 (mvp_copy_cvy10 Σ0.(declarations)).
Proof.
  intros φ. apply mvp_cv_or_sound.
  - exact (mvp_cvx_sound_at (mvp_cvx_sound := mvp_cvx_sound_copy_cvy Σ0 wfΣ0) φ).
  - exact (mvp_copy_dv10_sound Σ0 wfΣ0 φ).
Qed.
End Oracles.

Section Acc11.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (acb : option LevelSet.t -> mutual_inductive_body -> list nested_binder -> mvp_key -> mutual_inductive_body -> bool).

Local Abbreviation lic10 := (mvp_lic_p (mvp_copy_cvy10 Σ) Σ).
Local Abbreviation lsc10 := (mvp_lsc_p (mvp_copy_cvy10 Σ) Σ).
Local Abbreviation lic9 := (mvp_lic_p (mvp_copy_cvy9 Σ) Σ).
Local Abbreviation lsc9 := (mvp_lsc_p (mvp_copy_cvy9 Σ) Σ).

(** The acceptance at the run 121 oracles, for a key check [kb]. *)
Definition mvp_born_okb_gul12k (kb : mvp_bshared -> bool) (Lf : mvp_btab -> LevelSet.t) (b : mvp_bshared) : bool :=
  mvp_born_okb_gulx sb Σ kn target md acb (mvp_copy_dv10 Σ) lic10 lsc10 kb Lf
    (lookup_global Σ) mvp_poly_inst (mvp_copy_cvy10 Σ) b.

Definition mvp_born_okb_gul12 : (mvp_btab -> LevelSet.t) -> mvp_bshared -> bool :=
  mvp_born_okb_gul12k (mvp_born_keyb_shg sb Σ target md lic10 lsc10).

Definition mvp_born_okb_gul12b : (mvp_btab -> LevelSet.t) -> mvp_bshared -> bool :=
  mvp_born_okb_gul12k (mvp_born_keyb_bg sb Σ target md lic10 lsc10).

Lemma mvp_born_okb_gul12k_of (kb9 kb10 : mvp_bshared -> bool) Lf b :
  (kb9 b -> kb10 b) ->
  mvp_born_okb_gulx sb Σ kn target md acb (mvp_copy_dv9 Σ) lic9 lsc9 kb9 Lf
    (lookup_global Σ) mvp_poly_inst (mvp_copy_cvy9 Σ) b ->
  mvp_born_okb_gul12k kb10 Lf b.
Proof.
  rw /mvp_born_okb_gul12k => hk h.
  apply (mvp_born_okb_gulx_mono_cv _ _ _ _ _ _ _ _ _ _ (mvp_copy_dv10_of_dv9 Σ) (mvp_copy_cvy10_of_cvy9 Σ)).
  apply (mvp_born_okb_gulx_mono _ _ _ _
    (mvp_lic_p_mono_cv _ _ (mvp_copy_cvy10_of_cvy9 Σ) Σ) (mvp_lsc_p_mono_cv _ _ (mvp_copy_cvy10_of_cvy9 Σ) Σ)).
  exact (mvp_born_okb_gulx_kb sb Σ kn target md acb _ _ _ _ _ Lf _ _ _ b (fun _ => hk) h).
Qed.

Lemma mvp_born_okb_gul12_of_gul10 Lf b : mvp_born_okb_gul10 sb Σ kn target md acb Lf b -> mvp_born_okb_gul12 Lf b.
Proof.
  apply mvp_born_okb_gul12k_of.
  exact (mvp_born_keyb_mtg_mono sb Σ target md _ _ _ _
    (mvp_lic_p_mono_cv _ _ (mvp_copy_cvy10_of_cvy9 Σ) Σ) (mvp_lsc_p_mono_cv _ _ (mvp_copy_cvy10_of_cvy9 Σ) Σ) _ b).
Qed.

Lemma mvp_born_okb_gul12b_of_gul10b Lf b : mvp_born_okb_gul10b sb Σ kn target md acb Lf b -> mvp_born_okb_gul12b Lf b.
Proof.
  apply mvp_born_okb_gul12k_of.
  exact (mvp_born_keyb_bg_mono sb Σ target md _ _ _ _
    (mvp_lic_p_mono_cv _ _ (mvp_copy_cvy10_of_cvy9 Σ) Σ) (mvp_lsc_p_mono_cv _ _ (mvp_copy_cvy10_of_cvy9 Σ) Σ) b).
Qed.

(** Additive and lazy: the run 120 acceptance first, the acceptances at
    the new oracles only when it fails. *)
Definition mvp_born_okb_gul13 (Lf : mvp_btab -> LevelSet.t) (b : mvp_bshared) : bool :=
  if mvp_born_okb_gul11 sb Σ kn target md acb Lf b then true else
  if mvp_born_okb_gul12 Lf b then true else mvp_born_okb_gul12b Lf b.

Lemma mvp_born_okb_gul13_of_gul11 Lf b : mvp_born_okb_gul11 sb Σ kn target md acb Lf b -> mvp_born_okb_gul13 Lf b.
Proof. rw /mvp_born_okb_gul13. by move=> ->. Qed.

Lemma mvp_born_okb_gul13_of_gul12 Lf b : mvp_born_okb_gul12 Lf b -> mvp_born_okb_gul13 Lf b.
Proof. rw /mvp_born_okb_gul13. move=> ->. by destruct mvp_born_okb_gul11. Qed.

Lemma mvp_born_okb_gul13_of_gul12b Lf b : mvp_born_okb_gul12b Lf b -> mvp_born_okb_gul13 Lf b.
Proof. rw /mvp_born_okb_gul13. move=> ->. destruct mvp_born_okb_gul11; [done|]. by destruct mvp_born_okb_gul12. Qed.

(** An accepted table passes every conjunct of the acceptance at the new
    oracles, with the key check at one of the two blocks. *)
Lemma mvp_born_okb_gul13_inv Lf b : mvp_born_okb_gul13 Lf b ->
  {kb : mvp_bshared -> bool &
    (mvp_born_okb_gul12k kb Lf b = true) ×
    ((kb = mvp_born_keyb_shg sb Σ target md lic10 lsc10) + (kb = mvp_born_keyb_bg sb Σ target md lic10 lsc10))}.
Proof.
  rw /mvp_born_okb_gul13.
  destruct (mvp_born_okb_gul11 sb Σ kn target md acb Lf b) eqn:e11.
  - intros _. rw /mvp_born_okb_gul11 in e11.
    destruct (mvp_born_okb_gul10 sb Σ kn target md acb Lf b) eqn:e10.
    + eexists. split; [exact (mvp_born_okb_gul12_of_gul10 Lf b e10)|]. left. reflexivity.
    + eexists. split; [exact (mvp_born_okb_gul12b_of_gul10b Lf b e11)|]. right. reflexivity.
  - destruct (mvp_born_okb_gul12 Lf b) eqn:e12 => h.
    + eexists. split; [exact e12|]. left. reflexivity.
    + eexists. split; [exact h|]. right. reflexivity.
Qed.
End Acc11.

(** ** The consumer theorems at these oracles *)
Section Consumers11.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) {hup : mvp_up_sound (global_constraints Σ0)} {hpxs : mvp_px_sound hxf} (wfΣ0 : wf Σ0).

Definition born_ctor_idx_any_lv11 kn target md ik keys T :=
  born_ctor_idx_any (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv10 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0)
    (lic := mvp_lic_p (mvp_copy_cvy10 Σ0.(declarations)) Σ0.(declarations))
    (hlic := mvp_lic_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_p _ _ (mvp_cvy_le_cvy10 Σ0.(declarations)))
    (lsc := mvp_lsc_p (mvp_copy_cvy10 Σ0.(declarations)) Σ0.(declarations))
    (hlsc := mvp_lsc_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlsc_of := mvp_lsc_le_p _ _) Σ0 kn target md ik keys T wfΣ0.
Definition born_ctor_typed_lv11 kn target md ik keys T :=
  born_ctor_typed (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv10 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0)
    (lic := mvp_lic_p (mvp_copy_cvy10 Σ0.(declarations)) Σ0.(declarations))
    (hlic := mvp_lic_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_p _ _ (mvp_cvy_le_cvy10 Σ0.(declarations)))
    (lsc := mvp_lsc_p (mvp_copy_cvy10 Σ0.(declarations)) Σ0.(declarations))
    (hlsc := mvp_lsc_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlsc_of := mvp_lsc_le_p _ _) Σ0 kn target md ik keys T wfΣ0.
Definition born_ctor_any_typed_lv11 kn target md ik keys T :=
  born_ctor_any_typed (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv10 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0)
    (lic := mvp_lic_p (mvp_copy_cvy10 Σ0.(declarations)) Σ0.(declarations))
    (hlic := mvp_lic_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_p _ _ (mvp_cvy_le_cvy10 Σ0.(declarations)))
    (lsc := mvp_lsc_p (mvp_copy_cvy10 Σ0.(declarations)) Σ0.(declarations))
    (hlsc := mvp_lsc_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlsc_of := mvp_lsc_le_p _ _) Σ0 kn target md ik keys T wfΣ0.
Definition born_ctor_idx_any_lv11_mt kn target md ik keys T :=
  born_ctor_idx_any_mt (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv10 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0)
    (lic := mvp_lic_p (mvp_copy_cvy10 Σ0.(declarations)) Σ0.(declarations))
    (hlic := mvp_lic_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_p _ _ (mvp_cvy_le_cvy10 Σ0.(declarations)))
    (lsc := mvp_lsc_p (mvp_copy_cvy10 Σ0.(declarations)) Σ0.(declarations))
    (hlsc := mvp_lsc_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlsc_of := mvp_lsc_le_p _ _) Σ0 kn target md ik keys T wfΣ0.
Definition born_ctor_typed_lv11_mt kn target md ik keys T :=
  born_ctor_typed_mt (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv10 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0)
    (lic := mvp_lic_p (mvp_copy_cvy10 Σ0.(declarations)) Σ0.(declarations))
    (hlic := mvp_lic_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_p _ _ (mvp_cvy_le_cvy10 Σ0.(declarations)))
    (lsc := mvp_lsc_p (mvp_copy_cvy10 Σ0.(declarations)) Σ0.(declarations))
    (hlsc := mvp_lsc_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlsc_of := mvp_lsc_le_p _ _) Σ0 kn target md ik keys T wfΣ0.
Definition born_ctor_any_typed_lv11_mt kn target md ik keys T :=
  born_ctor_any_typed_mt (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv10 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0)
    (lic := mvp_lic_p (mvp_copy_cvy10 Σ0.(declarations)) Σ0.(declarations))
    (hlic := mvp_lic_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_p _ _ (mvp_cvy_le_cvy10 Σ0.(declarations)))
    (lsc := mvp_lsc_p (mvp_copy_cvy10 Σ0.(declarations)) Σ0.(declarations))
    (hlsc := mvp_lsc_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlsc_of := mvp_lsc_le_p _ _) Σ0 kn target md ik keys T wfΣ0.
End Consumers11.
