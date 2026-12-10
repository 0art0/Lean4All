(** * Run 120 (D119-2): the born acceptance at the raise oracle with sort
    equality through the oracle and lift composition

    [mvp_cv_d9] (NestedMvpConvRup2.v) extends the certified index oracle
    [mvp_cv_d8] additively.  This file propagates it to the acceptance:

    - the oracles [mvp_copy_dv9] (index oracle), [mvp_copy_cvy9] (lead and
      born-field oracle) and [mvp_copy_cv9] (oracle of the consumers), each
      above its run 116 counterpart and sound in every extension of a
      well-formed environment;
    - monotonicity of the checks of the acceptance in the oracles: the two
      checks [mvp_lic_p], [mvp_lsc_p] ([mvp_lic_p_mono_cv],
      [mvp_lsc_p_mono_cv]), the born-field check
      ([mvp_born_allb_n3u_mono_cv]), the cap in its index oracle
      ([mvp_copy_capb_lx_l_mono_icv]), the key check in its two checks
      ([mvp_born_keyb_mtg_mono]), the acceptance
      ([mvp_born_okb_gulx_mono_cv]);
    - the acceptance [mvp_born_okb_gul10] at these oracles, implied by
      [mvp_born_okb_gul9] ([mvp_born_okb_gul10_of_gul9]);
    - the consumer theorems at them ([born_ctor_idx_any_lv10],
      [born_ctor_typed_lv10], [born_ctor_any_typed_lv10]).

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
  NestedMvpBornTyping NestedMvpBornIdx NestedMvpBornCtor NestedMvpBornOld NestedMvpBornLx NestedMvpBornKeyS NestedMvpLateG NestedMvpBornLeadGx NestedMvpInferP NestedMvpBornLp NestedMvpConvRup2.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity.NestedMvpCopyArity MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS.NestedMvpBornN15.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN14.NestedMvpBornN13 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornLeadX.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

(** ** The oracles *)
Section Oracles.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.

Definition mvp_copy_dv9 (D : global_declarations) : context -> Sort.t -> term -> term -> bool :=
  mvp_cv_d9 (lookup_global D) mvp_poly_inst D.

Lemma mvp_copy_dv9_of_dv8 D Γ s T B : mvp_copy_dv8 D Γ s T B -> mvp_copy_dv9 D Γ s T B.
Proof. exact (mvp_cv_d9_of_d8 (lookup_global D) mvp_poly_inst D Γ s T B). Qed.

Definition mvp_copy_cv9 (Σ : global_declarations) : context -> Sort.t -> term -> term -> bool :=
  mvp_cv_or (mvp_copy_cv Σ) (mvp_copy_dv9 Σ).

Definition mvp_copy_cvy9 {cf : checker_flags} (Σ : global_declarations) : context -> Sort.t -> term -> term -> bool :=
  mvp_cv_or (mvp_copy_cvy Σ) (mvp_copy_dv9 Σ).

Lemma mvp_copy_cvy9_of_cvy8 {cf : checker_flags} {ft2 : mvp_ftab2} Σ Γ s T B : mvp_copy_cvy8 Σ Γ s T B -> mvp_copy_cvy9 Σ Γ s T B.
Proof.
  rw /mvp_copy_cvy8 /mvp_copy_cvy9 /mvp_cv_or. case: mvp_copy_cvy => //.
  exact (mvp_copy_dv9_of_dv8 Σ Γ s T B).
Qed.

Lemma mvp_cvy_le_cvy9 {cf : checker_flags} (Σ : global_declarations) : mvp_cvy_le Σ (mvp_copy_cvy9 Σ).
Proof. exact (mvp_cvy_le_or Σ _). Qed.

Lemma mvp_copy_dv9_sound {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} (Σ0 : global_env) {hup : mvp_up_sound (global_constraints Σ0)} (wfΣ0 : wf Σ0) φ :
  mvp_cv_sound (Σ0, φ) (mvp_copy_dv9 Σ0.(declarations)).
Proof.
  exact (mvp_cv_d9_sound (lookup_global Σ0.(declarations)) mvp_poly_inst (Σ0, φ) wfΣ0 (fun _ => eq_refl)
    (mvp_poly_inst_sound (Σ0, φ)) Σ0.(declarations)).
Qed.

Lemma mvp_cvx_sound_cv9 {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} (Σ0 : global_env) {hup : mvp_up_sound (global_constraints Σ0)} (wfΣ0 : wf Σ0) :
  mvp_cvx_sound Σ0 (mvp_copy_cv9 Σ0.(declarations)).
Proof. apply (mvp_cvx_sound_or Σ0 wfΣ0). exact (mvp_copy_dv9_sound Σ0 wfΣ0). Qed.

Lemma mvp_cvx_sound_cvy9 {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} (Σ0 : global_env) {hup : mvp_up_sound (global_constraints Σ0)} (wfΣ0 : wf Σ0) :
  mvp_cvx_sound Σ0 (mvp_copy_cvy9 Σ0.(declarations)).
Proof.
  intros φ. apply mvp_cv_or_sound.
  - exact (mvp_cvx_sound_at (mvp_cvx_sound := mvp_cvx_sound_copy_cvy Σ0 wfΣ0) φ).
  - exact (mvp_copy_dv9_sound Σ0 wfΣ0 φ).
Qed.
End Oracles.

(** ** Monotonicity in the oracles *)
Section MonoCv.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (cv1 cv2 : context -> Sort.t -> term -> term -> bool) (hcv : forall Γ s T B, cv1 Γ s T B -> cv2 Γ s T B).

Lemma mvp_lic_p_mono_cv Σ Γ ts Δ : mvp_lic_p cv1 Σ Γ ts Δ -> mvp_lic_p cv2 Σ Γ ts Δ.
Proof.
  rw /mvp_lic_p. destruct (mvp_lead_cvic cv1 Σ Γ ts Δ) eqn:e.
  - by rw (mvp_lead_cvic_mono cv1 cv2 hcv Σ Γ ts Δ e).
  - move=> h. rw (mvp_inst_check_cvpi_mono (lookup_global Σ) mvp_poly_inst cv1 cv2 hcv Γ ts Δ h).
    by case: mvp_lead_cvic.
Qed.

Lemma mvp_lsc_p_mono_cv Σ Γ T s : mvp_lsc_p cv1 Σ Γ T s -> mvp_lsc_p cv2 Σ Γ T s.
Proof.
  rw /mvp_lsc_p. case: mvp_lsc0 => //.
  destruct (mvp_infer_cvp (lookup_global Σ) mvp_poly_inst cv1 Γ T) as [T0|] eqn:e; [|done].
  by rw (mvp_infer_cvp_mono (lookup_global Σ) mvp_poly_inst cv1 cv2 hcv _ _ _ e).
Qed.

Lemma mvp_copy_indices_xb_mono_icv Σ ue k cmd :
  mvp_copy_indices_xb Σ cv1 ue k cmd -> mvp_copy_indices_xb Σ cv2 ue k cmd.
Proof.
  rw /mvp_copy_indices_xb. case: (mvp_copy_indices_wb _ (mvp_copy_cv Σ) _ _ _ _) => //.
  exact (mvp_copy_indices_wb_mono _ cv1 cv2 hcv ue Σ k cmd).
Qed.

Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Section Field.
Context (ik keys : list mvp_key) (mt : mutual_inductive_body) (norigs : nat).
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) (ue : option LevelSet.t).
Context (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder) (Tc : context).

Lemma mvp_born_ixcv_at_n3a_mono_cv q r :
  mvp_born_ixcv_at_n3a sb Σ target md ik keys mt norigs lk oki cv1 ue T C cmd k kc Tc q r ->
  mvp_born_ixcv_at_n3a sb Σ target md ik keys mt norigs lk oki cv2 ue T C cmd k kc Tc q r.
Proof.
  rw /mvp_born_ixcv_at_n3a. destruct r as [[[[T' ind'] k'] idx]|]; [|done].
  destruct (mvp_bcontainer Σ ind') as [[c' b]|]; [|done].
  rw /mvp_born_ixcvb_a. move=> /andP [/andP [h1 ->] ->].
  by rw (mvp_inst_check_cvi_mono lk oki cv1 cv2 hcv _ _ _ h1).
Qed.

Lemma mvp_born_fieldb_n3u_mono_cv q d :
  mvp_born_fieldb_n3u sb Σ target md ik keys mt norigs lk oki cv1 ue T C cmd k kc Tc q d ->
  mvp_born_fieldb_n3u sb Σ target md ik keys mt norigs lk oki cv2 ue T C cmd k kc Tc q d.
Proof.
  rw /mvp_born_fieldb_n3u. move=> /andP [/andP [h1 ->] ->].
  by rw (mvp_born_ixcv_at_n3a_mono_cv _ _ h1).
Qed.

Lemma mvp_born_fields_okb_n3u_mono_cv q F :
  mvp_born_fields_okb_n3u sb Σ target md ik keys mt norigs lk oki cv1 ue T C cmd k kc Tc q F ->
  mvp_born_fields_okb_n3u sb Σ target md ik keys mt norigs lk oki cv2 ue T C cmd k kc Tc q F.
Proof.
  induction F as [|d F IH] in q |- *; [done|]. cbn.
  move=> /andP [h1 h2]. apply/andP; split; [|exact (IH _ h2)].
  move: h1. case: (mvp_bixk_at_n2 _ _ _ _ _ _ _ _ _ _ _ _) => [r|] //.
  exact (mvp_born_fieldb_n3u_mono_cv q d).
Qed.
End Field.

Lemma mvp_born_allb_n3u_k_mono_cv ik keys mt norigs lk oki ue T k :
  mvp_born_allb_n3u_k sb Σ target md ik keys mt norigs lk oki cv1 ue T k ->
  mvp_born_allb_n3u_k sb Σ target md ik keys mt norigs lk oki cv2 ue T k.
Proof.
  rw /mvp_born_allb_n3u_k. destruct (mvp_container Σ k) as [cmd|]; [|done]. cbv zeta.
  move/forallb_forall => h. apply/forallb_forall => b hb.
  move/forallb_forall: (h b hb) => hc. apply/forallb_forall => c hcc.
  exact (mvp_born_fields_okb_n3u_mono_cv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hc c hcc)).
Qed.

Lemma mvp_born_allb_n3u_mono_cv lk oki ue b :
  mvp_born_allb_n3u sb Σ target md lk oki cv1 ue b -> mvp_born_allb_n3u sb Σ target md lk oki cv2 ue b.
Proof.
  rw /mvp_born_allb_n3u. move/forallb_forall => h. apply/forallb_forall => k hk.
  exact (mvp_born_allb_n3u_k_mono_cv _ _ _ _ _ _ _ _ _ (h k hk)).
Qed.

Context (acb : option LevelSet.t -> mutual_inductive_body -> list nested_binder -> mvp_key -> mutual_inductive_body -> bool).
Context (lic : context -> list term -> context -> bool) (lsc : context -> term -> Sort.t -> bool).

Lemma mvp_container_capb_atl_lx_mono_icv T ue k cmd mt caps :
  mvp_container_capb_atl_lx sb Σ target md acb cv1 lic lsc T ue k cmd mt caps ->
  mvp_container_capb_atl_lx sb Σ target md acb cv2 lic lsc T ue k cmd mt caps.
Proof.
  rw /mvp_container_capb_atl_lx.
  case: closedu_instance => //. case: acb => //. case: mvp_rec_ctors_okb_n3 => //.
  case: mvp_ctors_allb => //. case: mvp_lead_xb => //.
  destruct (mvp_copy_indices_xb Σ cv1 ue k cmd) eqn:e; [|done].
  by rw (mvp_copy_indices_xb_mono_icv Σ ue k cmd e).
Qed.

Lemma mvp_container_capb_lx_l_mono_icv L T k cmd mt caps :
  mvp_container_capb_lx_l sb Σ target md acb cv1 lic lsc L T k cmd mt caps ->
  mvp_container_capb_lx_l sb Σ target md acb cv2 lic lsc L T k cmd mt caps.
Proof.
  rw /mvp_container_capb_lx_l.
  destruct (mvp_container_capb_atl_lx sb Σ target md acb cv1 lic lsc T None k cmd mt caps) eqn:e.
  - by rw (mvp_container_capb_atl_lx_mono_icv _ _ _ _ _ _ e).
  - move=> h. rw (mvp_container_capb_atl_lx_mono_icv _ _ _ _ _ _ h). by case: mvp_container_capb_atl_lx.
Qed.

Lemma mvp_copy_capb_lx_l_mono_icv L b :
  mvp_copy_capb_lx_l sb Σ kn target md acb cv1 lic lsc L b -> mvp_copy_capb_lx_l sb Σ kn target md acb cv2 lic lsc L b.
Proof.
  rw /mvp_copy_capb_lx_l => /andP [/andP [/forallb_forall h h2] h3]. rw h2 h3 !andbT.
  apply/forallb_forall => e he. move: (h e he). destruct mvp_container; [|done].
  exact (mvp_container_capb_lx_l_mono_icv _ _ _ _ _ _).
Qed.
End MonoCv.

Section MonoAcc.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (acb : option LevelSet.t -> mutual_inductive_body -> list nested_binder -> mvp_key -> mutual_inductive_body -> bool).

(** The acceptance is monotone in its index oracle and in its born-field
    oracle. *)
Lemma mvp_born_okb_gulx_mono_cv (icv1 icv2 cv1 cv2 : context -> Sort.t -> term -> term -> bool)
  (hicv : forall Γ s T B, icv1 Γ s T B -> icv2 Γ s T B) (hcv : forall Γ s T B, cv1 Γ s T B -> cv2 Γ s T B)
  lic lsc kb Lf lk oki b :
  mvp_born_okb_gulx sb Σ kn target md acb icv1 lic lsc kb Lf lk oki cv1 b ->
  mvp_born_okb_gulx sb Σ kn target md acb icv2 lic lsc kb Lf lk oki cv2 b.
Proof.
  move=> /mvp_born_okb_gulx_inv [[h1 h2 h3 h4 h5] [h6 h7 h8]].
  rw /mvp_born_okb_gulx. cbv zeta.
  rw h1 (mvp_born_allb_n3u_mono_cv cv1 cv2 hcv _ _ _ _ _ _ _ _ h2) h3 h4 h5 h6
    (mvp_copy_capb_lx_l_mono_icv icv1 icv2 hicv _ _ _ _ _ _ _ _ _ _ h7). exact h8.
Qed.

(** The key check is monotone in its two checks. *)
Lemma mvp_born_keyb_mtg_mono (lic1 lic2 : context -> list term -> context -> bool) (lsc1 lsc2 : context -> term -> Sort.t -> bool)
  (hi : forall Γ ts Δ, lic1 Γ ts Δ -> lic2 Γ ts Δ) (hs : forall Γ T s, lsc1 Γ T s -> lsc2 Γ T s) mtc b :
  mvp_born_keyb_mtg sb Σ target md lic1 lsc1 mtc b -> mvp_born_keyb_mtg sb Σ target md lic2 lsc2 mtc b.
Proof.
  unfold mvp_born_keyb_mtg. move/forallb_forall => h. apply/forallb_forall => k hk.
  move: (h k hk). destruct (mvp_container Σ k) as [cmd|]; [|done]. cbv zeta.
  destruct (mvp_icontainer_nu cmd); [|done]. destruct (cmd.(ind_npars) =? #|k.2|); [|done].
  destruct (mvp_order_gb lsc1 _ Σ target k.1.1 k cmd) eqn:eo; [|done].
  rw (mvp_order_gb_mono lsc1 lsc2 hs _ Σ target k.1.1 k cmd eo).
  destruct (mvp_s2_key_okb Σ target mvp_ssw k cmd); [|done].
  exact (mvp_beta_key_okb_wylx_g_mono lic1 lic2 lsc1 lsc2 hi hs _ Σ target md _ _ _ _ k cmd).
Qed.

(** ** The acceptance at the run 120 oracles *)
Definition mvp_born_okb_gul10 (Lf : mvp_btab -> LevelSet.t) (b : mvp_bshared) : bool :=
  mvp_born_okb_gulx sb Σ kn target md acb (mvp_copy_dv9 Σ)
    (mvp_lic_p (mvp_copy_cvy9 Σ) Σ) (mvp_lsc_p (mvp_copy_cvy9 Σ) Σ)
    (mvp_born_keyb_shg sb Σ target md (mvp_lic_p (mvp_copy_cvy9 Σ) Σ) (mvp_lsc_p (mvp_copy_cvy9 Σ) Σ)) Lf
    (lookup_global Σ) mvp_poly_inst (mvp_copy_cvy9 Σ) b.

Lemma mvp_born_okb_gul10_of_gul9 Lf b : mvp_born_okb_gul9 sb Σ kn target md acb Lf b -> mvp_born_okb_gul10 Lf b.
Proof.
  rw /mvp_born_okb_gul9 /mvp_born_okb_gul10 => h.
  apply (mvp_born_okb_gulx_mono_cv _ _ _ _ (mvp_copy_dv9_of_dv8 Σ) (mvp_copy_cvy9_of_cvy8 Σ)).
  apply (mvp_born_okb_gulx_mono _ _ _ _
    (mvp_lic_p_mono_cv _ _ (mvp_copy_cvy9_of_cvy8 Σ) Σ) (mvp_lsc_p_mono_cv _ _ (mvp_copy_cvy9_of_cvy8 Σ) Σ)).
  refine (mvp_born_okb_gulx_kb sb Σ kn target md acb _ _ _ _ _ Lf _ _ _ b _ h).
  intros _. exact (mvp_born_keyb_mtg_mono _ _ _ _
    (mvp_lic_p_mono_cv _ _ (mvp_copy_cvy9_of_cvy8 Σ) Σ) (mvp_lsc_p_mono_cv _ _ (mvp_copy_cvy9_of_cvy8 Σ) Σ) _ b).
Qed.
End MonoAcc.

(** ** The consumer theorems at these oracles *)
Section Consumers10.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) {hup : mvp_up_sound (global_constraints Σ0)} {hpxs : mvp_px_sound hxf} (wfΣ0 : wf Σ0).

Definition born_ctor_idx_any_lv10 kn target md ik keys T :=
  born_ctor_idx_any (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv9 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv9 Σ0 wfΣ0)
    (lic := mvp_lic_p (mvp_copy_cvy9 Σ0.(declarations)) Σ0.(declarations))
    (hlic := mvp_lic_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy9 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_p _ _ (mvp_cvy_le_cvy9 Σ0.(declarations)))
    (lsc := mvp_lsc_p (mvp_copy_cvy9 Σ0.(declarations)) Σ0.(declarations))
    (hlsc := mvp_lsc_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy9 Σ0 wfΣ0))
    (hlsc_of := mvp_lsc_le_p _ _) Σ0 kn target md ik keys T wfΣ0.
Definition born_ctor_typed_lv10 kn target md ik keys T :=
  born_ctor_typed (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv9 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv9 Σ0 wfΣ0)
    (lic := mvp_lic_p (mvp_copy_cvy9 Σ0.(declarations)) Σ0.(declarations))
    (hlic := mvp_lic_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy9 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_p _ _ (mvp_cvy_le_cvy9 Σ0.(declarations)))
    (lsc := mvp_lsc_p (mvp_copy_cvy9 Σ0.(declarations)) Σ0.(declarations))
    (hlsc := mvp_lsc_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy9 Σ0 wfΣ0))
    (hlsc_of := mvp_lsc_le_p _ _) Σ0 kn target md ik keys T wfΣ0.
Definition born_ctor_any_typed_lv10 kn target md ik keys T :=
  born_ctor_any_typed (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv9 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv9 Σ0 wfΣ0)
    (lic := mvp_lic_p (mvp_copy_cvy9 Σ0.(declarations)) Σ0.(declarations))
    (hlic := mvp_lic_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy9 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_p _ _ (mvp_cvy_le_cvy9 Σ0.(declarations)))
    (lsc := mvp_lsc_p (mvp_copy_cvy9 Σ0.(declarations)) Σ0.(declarations))
    (hlsc := mvp_lsc_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy9 Σ0 wfΣ0))
    (hlsc_of := mvp_lsc_le_p _ _) Σ0 kn target md ik keys T wfΣ0.
End Consumers10.
