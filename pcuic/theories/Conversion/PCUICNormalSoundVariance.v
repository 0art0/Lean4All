(* Distributed under the terms of the MIT license. *)
(** * Deep comparison soundness: the nodes of cumulative blocks

    The second part of the soundness of the comparison of normal forms.  The
    comparison of two nodes of a movable block raises their arguments along
    the declared telescope, and the typing of the raised arguments reads the
    ERASED declaration (TO_REVIEW notes 150, 151.3 and 158): it needs the two
    open assumptions, so this part and its two conclusions
    [normal_derivation_comparison_sound] and [deep_normal_comparison_sound]
    take them as hypotheses.  The first part, [PCUICNormalSound], uses
    neither. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICClosedTyp
  PCUICConversionBoundary PCUICContextConversionTyp PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICProofSubstitution
  PCUICInstTyp PCUICInstDef PCUICLiftSubst PCUICSigmaCalculus
  PCUICWeakeningTyp PCUICCtxInst PCUICAnnotatedProjection
  PCUICProjectionConversion PCUICRenameDef PCUICRenameTyp
  PCUICAnnotatedBeta PCUICSubstCongr
  PCUICContextSubst PCUICSubslet PCUICCaseInstantiation PCUICIrrelevantIota
  PCUICTelescopeWf PCUICAnnotatedSpine PCUICGuardObligations PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalFormEquality PCUICNormalInjectivity.
From Stdlib Require Import ssreflect ssrbool.

(** These existing proofs concern the typing-certified relation.
    Computational normalization is defined independently in [PCUICDeepNormal]. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate.
From MetaRocq.PCUIC.Conversion Require Import PCUICIndCommutation PCUICIndMovable.
From MetaRocq.PCUIC Require PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC Require Import PCUICEraseAnnotations PCUICLiftTower.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound PCUICChainCollapse
  PCUICErasedRaise PCUICTowerNormal.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Ltac peel_absurd :=
  match goal with hu : is_up (tUp _ _ _) = false |- _ => discriminate hu end.

Ltac neutral_intro_absurd :=
  match goal with H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
    pose proof (normal_derivation_neutral_nf _ _ H) as hf;
    cbn [neutral_nf_property neutral_nf] in hf; discriminate hf end.

Section VarianceForms.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

(** The properties of the first part, at the environment of this section. *)
Local Notation certified_neutral_whne_property := (PCUICNormalSound.certified_neutral_whne_property (Σ := Σ)).
Local Notation argsV_sound := (PCUICNormalSound.argsV_sound (Σ := Σ)).
Local Notation lam_body_sound := (PCUICNormalSound.lam_body_sound (Σ := Σ)).
Local Notation args_el_sound := (PCUICNormalSound.args_el_sound (Σ := Σ)).
Local Notation argsV_of_property := (PCUICNormalSound.argsV_of_property (Σ := Σ)).
Local Notation indV_inv_property := (PCUICNormalSound.indV_inv_property (Σ := Σ)).
Local Notation sort_inst_common_lower := (PCUICNormalSound.sort_inst_common_lower (Σ := Σ)).

(** Two nodes with equal forms, under a common lift. *)
(** The typing level core of the comparison of two nodes: it mentions no
    normalization derivation, so both soundness proofs use it. *)
Lemma indV_upper_core Γ i u u' args args' mdecl idecl v sl sl' U :
  declared_inductive Σ i mdecl idecl ->
  ind_var i mdecl idecl = Some v ->
  typing Σ Γ (tInd i u args) (tSort sl) ->
  typing Σ Γ (tInd i u' args') (tSort sl') ->
  normal_form_eqb Σ (masked_instance v u) (masked_instance v u') = true ->
  (forall uJ,
    (forall l : sort, leq_sort Σ (subst_instance_sort u l) (subst_instance_sort uJ l)) ->
    (forall l : sort, leq_sort Σ (subst_instance_sort u' l) (subst_instance_sort uJ l)) ->
    ctx_inst (typing Σ) Γ
      (raise_args u uJ (List.rev (ind_params mdecl ,,, ind_indices idecl)) args)
      (List.rev (ind_telescope mdecl idecl uJ)) ->
    ctx_inst (typing Σ) Γ
      (raise_args u' uJ (List.rev (ind_params mdecl ,,, ind_indices idecl)) args')
      (List.rev (ind_telescope mdecl idecl uJ)) ->
    All2 (fun x y => forall T, typing Σ Γ x T -> convSpec0 typing Σ Γ x y T)
      (raise_args u uJ (List.rev (ind_params mdecl ,,, ind_indices idecl)) args)
      (raise_args u' uJ (List.rev (ind_params mdecl ,,, ind_indices idecl)) args')) ->
  wf_sort Σ U ->
  leq_sort Σ (subst_instance_sort u idecl.(ind_sort)) U ->
  leq_sort Σ (subst_instance_sort u' idecl.(ind_sort)) U ->
  convSpec0 typing Σ Γ (tUp (subst_instance_sort u idecl.(ind_sort)) U (tInd i u args))
    (tUp (subst_instance_sort u' idecl.(ind_sort)) U (tInd i u' args')) (tSort U).
Proof.
  intros hd hv tI tI' em hwalk wU lU lU'.
  destruct (ind_var_some _ _ _ _ hv) as [hmov hvar].
  pose proof (typing_wf_local tI) as wfΓ.
  pose proof (ind_typing_consistent wfΣ _ _ _ _ _ _ _ hd tI) as hu.
  pose proof (ind_typing_consistent wfΣ _ _ _ _ _ _ _ hd tI') as hu'.
  pose proof (declared_variance_length i u v mdecl idecl hd hvar hu) as hlv.
  pose proof (masked_instance_eqb_cmp v u u' hlv em) as hc.
  pose proof (cmp_variance_length _ _ _ _ hc) as hlen.
  set (uJ := join_instance u u').
  assert (huJ : consistent_instance_ext Σ (ind_universes mdecl) uJ)
    by (apply consistent_instance_ext_join; assumption).
  assert (hleq : forall l : sort,
    leq_sort Σ (subst_instance_sort u l) (subst_instance_sort uJ l))
    by (intro l; apply leq_sort_join_l; exact hlen).
  assert (hleq' : forall l : sort,
    leq_sort Σ (subst_instance_sort u' l) (subst_instance_sort uJ l))
    by (intro l; apply leq_sort_join_r; exact hlen).
  pose proof (ind_tel_sort_entries Γ i uJ mdecl idecl wfΓ hd huJ) as hwf.
  assert (ca : ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u))).
  { destruct (typing_ind_args tI i u args eq_refl) as [md' [id' [hd' [_ hi]]]].
    pose proof hd as hdg. pose proof hd' as hdg'.
    unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
    destruct (declared_inductive_inj hdg hdg') as [? ?]. subst md' id'. exact hi. }
  assert (ca' : ctx_inst (typing Σ) Γ args' (List.rev (ind_telescope mdecl idecl u'))).
  { destruct (typing_ind_args tI' i u' args' eq_refl) as [md' [id' [hd' [_ hi]]]].
    pose proof hd as hdg. pose proof hd' as hdg'.
    unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
    destruct (declared_inductive_inj hdg hdg') as [? ?]. subst md' id'. exact hi. }
  eapply (conv_Ind_irr_upper wfΣ hNorm hInj Γ i u u' args args' mdecl idecl v U); try eassumption.
  eapply conv_ctx_inst_of_pairs_plain.
  - exact (raise_args_ind_to wfΣ hNorm hInj Γ i u uJ args mdecl idecl wfΓ hd hmov hleq huJ ca).
  - exact (hwalk uJ hleq hleq'
      (raise_args_ind_to wfΣ hNorm hInj Γ i u uJ args mdecl idecl wfΓ hd hmov hleq huJ ca)
      (raise_args_ind_to wfΣ hNorm hInj Γ i u' uJ args' mdecl idecl wfΓ hd hmov hleq' huJ ca')).
Qed.

(** The typing level core of reading a node under a lift. *)
Lemma indV_side_core Γ A i u args mdecl idecl sl S0 :
  declared_inductive Σ i mdecl idecl ->
  typing Σ Γ A (tSort S0) ->
  typing Σ Γ (tInd i u args) (tSort sl) ->
  eq_sort Σ sl (subst_instance_sort u idecl.(ind_sort)) ->
  wf_sort Σ S0 ->
  leq_sort Σ sl S0 ->
  convSpec0 typing Σ Γ A (tUp sl S0 (tInd i u args)) (tSort S0) ->
  forall U, wf_sort Σ U -> leq_sort Σ S0 U ->
    convSpec0 typing Σ Γ (tUp S0 U A)
      (tUp (subst_instance_sort u idecl.(ind_sort)) U (tInd i u args)) (tSort U).
Proof.
  intros hd tA tI esl wS lsl cAI U wU lU.
  pose proof (typing_closed_context tA) as hcl.
  pose proof (typing_wf_sort wfΣ tI) as wsl.
  pose proof (ind_typing_consistent wfΣ _ _ _ _ _ _ _ hd tI) as hu.
  pose proof (conv_boundary_ind_telescope (typing_wf_local tI) hd hu).2 as wI.
  assert (lI : leq_sort Σ (subst_instance_sort u (ind_sort idecl)) S0).
  { transitivity sl; [apply eq_leq_sort; symmetry; exact esl|exact lsl]. }
  assert (lslU : leq_sort Σ sl U) by (transitivity S0; assumption).
  assert (lIU : leq_sort Σ (subst_instance_sort u (ind_sort idecl)) U)
    by (transitivity S0; assumption).
  eapply conv_Trans; [exact hcl| |].
  { exact (conv_Up typing Σ Γ _ _ S0 U S0 U wS wU wS wU ltac:(reflexivity)
      ltac:(reflexivity) lU lU cAI). }
  eapply conv_Trans; [exact hcl| |].
  { exact (conv_up_up typing Σ Γ _ sl S0 U tI wS wU lsl lU). }
  exact (conv_Up typing Σ Γ _ _ sl U _ U wsl wU wI wU esl ltac:(reflexivity)
    lslU lIU (conv_Refl typing Σ Γ _ _ tI)).
Qed.

Lemma indV_upper Γ Δ i u u' args args' mdecl idecl v nargs nargs' sl sl' U :
  normal_ctx_bridge Σ Γ Δ ->
  declared_inductive Σ i mdecl idecl ->
  ind_var i mdecl idecl = Some v ->
  typing Σ Γ (tInd i u args) (tSort sl) ->
  typing Σ Δ (tInd i u' args') (tSort sl') ->
  deep_args Σ Γ args (List.rev (ind_telescope mdecl idecl u)) nargs ->
  deep_args Σ Δ args' (List.rev (ind_telescope mdecl idecl u')) nargs' ->
  normal_form_eqb Σ (masked_instance v u) (masked_instance v u') = true ->
  normal_form_eqb Σ (el_args u (ind_declared_telescope mdecl idecl) nargs)
    (el_args u' (ind_declared_telescope mdecl idecl) nargs') = true ->
  argsV_sound (el_args u (ind_declared_telescope mdecl idecl) nargs) ->
  wf_sort Σ U ->
  leq_sort Σ (subst_instance_sort u idecl.(ind_sort)) U ->
  leq_sort Σ (subst_instance_sort u' idecl.(ind_sort)) U ->
  convSpec0 typing Σ Γ (tUp (subst_instance_sort u idecl.(ind_sort)) U (tInd i u args))
    (tUp (subst_instance_sort u' idecl.(ind_sort)) U (tInd i u' args')) (tSort U).
Proof.
  intros hbr hd hv tI tI' ha ha' em ea hV wU lU lU'.
  destruct (ind_var_some _ _ _ _ hv) as [hmov hvar].
  pose proof (typing_wf_local tI) as wfΓ.
  pose proof (ind_typing_consistent wfΣ _ _ _ _ _ _ _ hd tI) as hu.
  pose proof (ind_typing_consistent wfΣ _ _ _ _ _ _ _ hd tI') as hu'.
  pose proof (declared_variance_length i u v mdecl idecl hd hvar hu) as hlv.
  pose proof (masked_instance_eqb_cmp v u u' hlv em) as hc.
  pose proof (cmp_variance_length _ _ _ _ hc) as hlen.
  set (uJ := join_instance u u').
  assert (huJ : consistent_instance_ext Σ (ind_universes mdecl) uJ)
    by (apply consistent_instance_ext_join; assumption).
  assert (hleq : forall l : sort,
    leq_sort Σ (subst_instance_sort u l) (subst_instance_sort uJ l))
    by (intro l; apply leq_sort_join_l; exact hlen).
  assert (hleq' : forall l : sort,
    leq_sort Σ (subst_instance_sort u' l) (subst_instance_sort uJ l))
    by (intro l; apply leq_sort_join_r; exact hlen).
  pose proof (ind_tel_sort_entries Γ i uJ mdecl idecl wfΓ hd huJ) as hwf.
  pose proof (normal_derivation_typing Σ _ ha) as ca.
  pose proof (normal_ctx_bridge_ctx_inst wfΣ hbr (normal_derivation_typing Σ _ ha')) as ca'.
  eapply (conv_Ind_irr_upper wfΣ hNorm hInj Γ i u u' args args' mdecl idecl v U); try eassumption.
  eapply conv_ctx_inst_of_pairs_plain.
  - exact (raise_args_ind_to wfΣ hNorm hInj Γ i u uJ args mdecl idecl wfΓ hd hmov hleq huJ ca).
  - unfold ind_telescope in ha, ha'. rewrite PCUICUnivSubst.rev_subst_instance in ha.
    rewrite PCUICUnivSubst.rev_subst_instance in ha'.
    rewrite -(subst_telescope_empty 0 (subst_instance u _)) in ha.
    rewrite -(subst_telescope_empty 0 (subst_instance u' _)) in ha'.
    pose proof (raise_args_ind_to wfΣ hNorm hInj Γ i u uJ args mdecl idecl wfΓ hd hmov hleq huJ ca) as hcJ.
    pose proof (raise_args_ind_to wfΣ hNorm hInj Γ i u' uJ args' mdecl idecl wfΓ hd hmov hleq' huJ ca') as hcJ'.
    unfold ind_telescope in hcJ, hcJ'.
    rewrite PCUICUnivSubst.rev_subst_instance in hcJ.
    rewrite PCUICUnivSubst.rev_subst_instance in hcJ'.
    rewrite -(subst_telescope_empty 0 (subst_instance uJ _)) in hcJ.
    rewrite -(subst_telescope_empty 0 (subst_instance uJ _)) in hcJ'.
    exact (indV_args_walk wfΣ hNorm hInj u u' uJ hleq hleq' _ [] [] [] [] [] Γ Δ args args' nargs nargs'
      hbr (ind_movable_tel _ _ _ hmov) (walk_inv_nil u u' uJ Γ Δ) hcJ hcJ' ha ha' ea hV).
Qed.

(** One node form, read under any lift. *)
Lemma deep_type_indV_side Γ A i s m a S0 :
  deep_type Σ Γ A (nfIndV i s m a) S0 ->
  ∑ u args mdecl idecl v nargs sl,
    declared_inductive Σ i mdecl idecl ×
    (ind_var i mdecl idecl = Some v) ×
    (m = masked_instance v u) ×
    (a = el_args u (ind_declared_telescope mdecl idecl) nargs) ×
    deep_args Σ Γ args (List.rev (ind_telescope mdecl idecl u)) nargs ×
    typing Σ Γ (tInd i u args) (tSort sl) ×
    eq_sort Σ S0 s ×
    wf_sort Σ S0 ×
    leq_sort Σ (subst_instance_sort u idecl.(ind_sort)) S0 ×
    (forall U, wf_sort Σ U -> leq_sort Σ S0 U ->
      convSpec0 typing Σ Γ (tUp S0 U A)
        (tUp (subst_instance_sort u idecl.(ind_sort)) U (tInd i u args)) (tSort U)).
Proof.
  intro hA.
  destruct (deep_type_reduction_certificate Σ Γ A _ S0 hA) as [A' [hRed hw]].
  destruct (normal_derivation_atom_sound wfΣ _ hRed) as [tA cA].
  destruct (certified_indV_inv wfΣ _ hw i s m a eq_refl)
    as (u & args & mdecl & idecl & v & nargs & sl & hd & hv & em & ea & hargs & tI
        & esl & wS & lsl & es & c).
  exists u, args, mdecl, idecl, v, nargs, sl.
  split; [exact hd|]. split; [exact hv|]. split; [exact em|]. split; [exact ea|].
  split; [exact hargs|]. split; [exact tI|]. split; [exact es|]. split; [exact wS|].
  assert (lI : leq_sort Σ (subst_instance_sort u (ind_sort idecl)) S0).
  { transitivity sl; [apply eq_leq_sort; symmetry; exact esl|exact lsl]. }
  split; [exact lI|].
  intros U wU lU.
  pose proof (typing_closed_context tA) as hcl.
  pose proof (typing_wf_sort wfΣ tI) as wsl.
  pose proof (ind_typing_consistent wfΣ _ _ _ _ _ _ _ hd tI) as hu.
  pose proof (conv_boundary_ind_telescope (typing_wf_local tI) hd hu).2 as wI.
  assert (cAI : convSpec0 typing Σ Γ A (tUp sl S0 (tInd i u args)) (tSort S0))
    by (eapply conv_Trans; [exact hcl|exact cA|exact c]).
  assert (lslU : leq_sort Σ sl U) by (transitivity S0; assumption).
  assert (lIU : leq_sort Σ (subst_instance_sort u (ind_sort idecl)) U)
    by (transitivity S0; assumption).
  eapply conv_Trans; [exact hcl| |].
  { exact (conv_Up typing Σ Γ _ _ S0 U S0 U wS wU wS wU ltac:(reflexivity)
      ltac:(reflexivity) lU lU cAI). }
  eapply conv_Trans; [exact hcl| |].
  { exact (conv_up_up typing Σ Γ _ sl S0 U tI wS wU lsl lU). }
  exact (conv_Up typing Σ Γ _ _ sl U _ U wsl wU wI wU esl ltac:(reflexivity)
    lslU lIU (conv_Refl typing Σ Γ _ _ tI)).
Qed.

Lemma indV_two_sides Γ Δ A B i s s' m m' a a' S0 S1 U :
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A (nfIndV i s m a) S0 ->
  deep_type Σ Δ B (nfIndV i s' m' a') S1 ->
  normal_form_eqb Σ m m' = true ->
  normal_form_eqb Σ a a' = true ->
  argsV_sound a ->
  (∑ c, leq_sort Σ c S0 × leq_sort Σ c S1) ×
  (wf_sort Σ U -> leq_sort Σ S0 U -> leq_sort Σ S1 U ->
   convSpec0 typing Σ Γ (tUp S0 U A) (tUp S1 U B) (tSort U)).
Proof.
  intros hbr hA hB em ea hV.
  destruct (deep_type_indV_side _ _ _ _ _ _ _ hA)
    as (u & args & md & id & v & nargs & sl & hd & hv & -> & -> & hargs & tI
        & es & wS & lI & cU).
  destruct (deep_type_indV_side _ _ _ _ _ _ _ hB)
    as (u' & args' & md' & id' & v' & nargs' & sl' & hd' & hv' & -> & -> & hargs' & tI'
        & es' & wS' & lI' & cU').
  pose proof hd as hdg. pose proof hd' as hdg'.
  unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
  destruct (declared_inductive_inj hdg hdg') as [hmd hid]. subst md' id'.
  assert (v' = v) as -> by congruence.
  split.
  - destruct (sort_inst_common_lower (ind_sort id) u u') as [c [l1 l2]].
    exists c. split; [transitivity (subst_instance_sort u (ind_sort id))|
      transitivity (subst_instance_sort u' (ind_sort id))]; assumption.
  - intros wU lU lU'.
    pose proof (typing_closed_context tI) as hcl.
    eapply conv_Trans; [exact hcl|exact (cU U wU lU)|].
    eapply conv_Trans; [exact hcl|
      |apply conv_Sym; exact (normal_ctx_bridge_conv wfΣ hbr (cU' U wU lU'))].
    eapply (indV_upper Γ Δ); try eassumption.
    + transitivity S0; assumption.
    + transitivity S1; assumption.
Qed.

Definition up_core_property (j : normalization_judgment) : Type :=
  match j with
  | nj_type _ _ n _ | nj_type_whnf _ _ n _ =>
      forall i s m a, nf_strip_up n = nfIndV i s m a -> n = nfIndV i s m a
  | _ => unit
  end.

(** No type form is a stuck lift over a node of a variance block: the lift
    is absorbed by the node form. *)
Lemma certified_up_core j (h : certified_derivation Σ j) : up_core_property j.
Proof.
  induction h; cbn [up_core_property] in *; try exact tt; try assumption;
    intros iX sX mX aX eX; try (cbn in eX; discriminate eX); try exact eX.
  - pose proof (normal_derivation_neutral_nf Σ _ h2) as hf.
    cbn [neutral_nf_property] in hf. destruct nA; cbn in hf, eX |- *; congruence.
  - destruct nA; cbn in eX |- *; try discriminate eX; try exact eX.
    pose proof (IHh _ _ _ _ eX) as hh. discriminate hh.
Qed.

Theorem deep_type_indV_both i s m a :
  argsV_sound a -> DeepTypeBothAt Σ (nfIndV i s m a).
Proof.
  intro hV. split.
  - intros Γ Δ A B m' S0 S1 hbr hA hB e.
    destruct m'; cbn [normal_form_eqb] in e; try discriminate e.
    apply andb_true_iff in e as [e ea]. apply andb_true_iff in e as [e em].
    apply andb_true_iff in e as [ei es].
    apply eqb_eq in ei. subst.
    pose proof (deep_type_has_type Σ _ _ _ _ hA) as tA.
    pose proof (normal_ctx_bridge_typing wfΣ hbr (deep_type_has_type Σ _ _ _ _ hB)) as tB.
    pose proof (typing_wf_sort wfΣ tA) as wS.
    assert (eS : eq_sort Σ S1 S0).
    { destruct (deep_type_indV_side _ _ _ _ _ _ _ hA)
        as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & e0 & _).
      destruct (deep_type_indV_side _ _ _ _ _ _ _ hB)
        as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & e1 & _).
      apply normal_sort_eqb_spec in es.
      etransitivity; [exact e1|]. etransitivity; [symmetry; exact es|].
      symmetry. exact e0. }
    destruct (indV_two_sides Γ Δ A B _ _ _ _ _ _ _ S0 S1 S0 hbr hA hB em ea hV) as [_ c].
    specialize (c wS ltac:(reflexivity) ltac:(apply eq_leq_sort; exact eS)).
    pose proof (typing_closed_context tA) as hcl.
    eapply conv_Trans; [exact hcl|
      apply conv_Sym; exact (conv_up_refl typing Σ Γ A S0 S0 tA wS ltac:(reflexivity))|].
    eapply conv_Trans; [exact hcl|exact c|].
    exact (conv_up_refl typing Σ Γ B S1 S0 tB wS eS).
  - intros Γ Δ A B m' S0 S1 hbr hA hB e.
    destruct (el_gen_indV_inv _ _ _ _ _ _ _ _ _ e) as (s2 & m2 & a2 & est & em & ea).
    pose proof (certified_up_core _ hB _ _ _ _ est) as ->.
    split.
    + exact (indV_two_sides Γ Δ A B _ _ _ _ _ _ _ S0 S1 S0 hbr hA hB em ea hV).1.
    + intros U wU lU lU'.
      exact ((indV_two_sides Γ Δ A B _ _ _ _ _ _ _ S0 S1 U hbr hA hB em ea hV).2 wU lU lU').
Qed.

(** *** The node as a term *)

Lemma deep_normal_whnf_indV_shape Γ t A nA S0 i s m a :
  deep_normal_whnf Σ Γ t (nfIndV i s m a) A nA S0 ->
  ∑ S1 U,
    raises Σ Γ (tSort S1) A ×
    deep_normal_whnf Σ Γ t (nfIndV i s m a) (tSort S1) (nfSort S1) U.
Proof.
  intro h0.
  destruct (deep_normal_whnf_peel Σ _ _ _ _ _ _ h0 I)
    as (Ar & nAr & sr & hr & h & hu). clear h0.
  pose proof h as hw.
  unfold deep_normal_whnf in h. dependent destruction h; try discriminate; try nf_up_absurd.
  all: try peel_absurd.
  all: try ctor_mask_absurd.
  all: try neutral_intro_absurd.
  all: try ctor_mask_absurd.
  all: do 2 eexists; split; [eassumption|exact hw].
Qed.

Lemma deep_normal_indV_reduction_certificate Γ t A nA S0 i s m a :
  deep_normal Σ Γ t (nfIndV i s m a) A nA S0 ->
  ∑ t' A' S1 U,
    deep_red_type Σ Γ A A' S0 ×
    deep_red_term Σ Γ t t' A' S0 ×
    whnf Σ Γ t' ×
    raises Σ Γ (tSort S1) A' ×
    deep_normal_whnf Σ Γ t' (nfIndV i s m a) (tSort S1) (nfSort S1) U.
Proof.
  intro h. unfold deep_normal in h. depelim h; try discriminate; try nf_up_absurd.
  assert (hwt : whnf Σ Γ t').
  { clear -h2. unfold deep_red_term in h2. depelim h2. assumption. }
  destruct (deep_normal_whnf_indV_shape Γ t' A' nA S0 i s m a h3)
    as [S1 [U [hr hw]]].
  exists t', A', S1, U.
  repeat split; assumption.
Qed.

Theorem deep_normal_indV_context_comparison i s m a :
  argsV_sound a -> DeepNormalContextComparisonAt Σ (nfIndV i s m a).
Proof.
  intros hV Γ Δ t w A B m' nA mA s0 s0' T hm ht hw e hT.
  pose proof (deep_type_indV_both i s m a hV).1 as hUp.
  destruct m'; cbn [normal_form_eqb] in e; try discriminate.
  destruct (deep_normal_indV_reduction_certificate Γ t A nA s0 _ _ _ _ ht)
    as [t' [TL [S0 [U [hrA [hrT [hwt [hrS hW]]]]]]]].
  destruct (deep_normal_indV_reduction_certificate Δ w B mA s0' _ _ _ _ hw)
    as [w' [TR [S1 [U' [hrB [hrW [hww [hrS' hW']]]]]]]].
  pose proof (deep_type_whnf_to_type Σ Γ _ _ S0 hwt (sort_typed_whnf_is_type hW)) as hA.
  pose proof (deep_type_whnf_to_type Σ Δ _ _ S1 hww (sort_typed_whnf_is_type hW')) as hB.
  pose proof (hUp Γ Δ _ _ _ S0 S1 hm hA hB e) as cUp.
  exact (deep_normal_context_conversion_of_reducts wfΣ Γ Δ t w _ _ TL TR T s0 s0'
    hm hrT hrW (raises_conv hrS cUp) hT).
Qed.



(** *** The comparison theorem, with the type reading of sort typed terms *)

Lemma both_el n : DeepTypeBothAt Σ n -> DeepTypeElUpperAt Σ n.
Proof. exact snd. Qed.

Definition indV_args_sound (n : normal_form) : Type :=
  match n with
  | nfIndV _ _ _ a => argsV_sound a
  | _ => unit
  end.

Definition normal_comparison_full_property (j : normalization_judgment) : Type :=
  match j with
  | nj_type _ _ n _ | nj_type_whnf _ _ n _ => DeepTypeBothAt Σ n × indV_args_sound n
  | nj_normal _ _ n _ _ _ | nj_normal_whnf _ _ n _ _ _ =>
      DeepNormalContextComparisonAt Σ n × (DeepTypeElUpperAt Σ n × lam_body_sound n)
  | nj_neutral _ _ n _ _ => DeepNeutralContextComparisonAt Σ n
  | nj_args _ _ _ n => args_comparison_sound Σ n × args_el_sound n
  | nj_prims _ _ _ _ _ n => args_comparison_sound Σ n
  | nj_spine _ _ _ _ n _ => spine_comparison_sound Σ n
  | nj_context _ _ n => context_comparison_sound Σ n
  | nj_branches _ _ _ _ _ _ _ _ n => branches_comparison_sound Σ n
  | nj_mfix _ _ _ n => mfix_comparison_sound Σ n
  | _ => unit
  end.

Ltac argsV_from_args :=
  match goal with
  | H : certified_derivation _ (nj_args _ _ _ ?n) |- argsV_sound (el_args _ _ ?n) =>
      let hh := fresh "hh" in
      pose proof (certified_argsV _ H) as hh; cbn [argsV_of_property] in hh;
      apply hh; assumption
  end.

(** A constructor of a cumulative block (TO_REVIEW note 132).  Its form holds
    the tagged masked instance, the form of its node type compared up to
    lifts, and the forms of its fields. *)
Lemma args_comparison_sound_skipn k n :
  args_comparison_sound Σ n -> args_comparison_sound Σ (nf_skipn k n).
Proof.
  induction k in n |- *; cbn [nf_skipn]; [exact id|].
  destruct n; try exact id.
  cbn [args_comparison_sound]. intros [_ h]. exact (IHk _ h).
Qed.

Lemma deep_args_skipn Γ k : forall args Ξ n,
  deep_args Σ Γ args Ξ n ->
  ∑ Ξ', deep_args Σ Γ (skipn k args) Ξ' (nf_skipn k n).
Proof.
  induction k; intros args Ξ n h.
  - exists Ξ. exact h.
  - destruct args as [|a rest].
    + pose proof (deep_args_nil_form Σ Γ Ξ n h) as ->. exists Ξ. exact h.
    + destruct (deep_args_cons_inv Σ Γ a rest Ξ n h)
        as [na [nrest [A [nA [sa [Θ [-> [_ [_ hrest]]]]]]]]].
      cbn [nf_skipn skipn]. exact (IHk _ _ _ hrest).
Qed.

Lemma nf_eqb_nil_shape phi y : normal_form_eqb phi nfNil y = true -> y = nfNil.
Proof. destruct y; try discriminate; reflexivity. Qed.

Lemma nf_eqb_cons_nil_shape phi X m :
  normal_form_eqb phi (nfCons nfNil X) m = true ->
  ∑ X', (m = nfCons nfNil X') × (normal_form_eqb phi X X' = true).
Proof.
  destruct m; try discriminate. cbn [normal_form_eqb]. intro h.
  apply andb_true_iff in h as [h1 h2].
  destruct m1; try discriminate h1. eexists; split; [reflexivity|exact h2].
Qed.

Lemma nf_eqb_el_shape phi s n y :
  normal_form_eqb phi (nfEl s n) y = true ->
  ∑ s' n', (y = nfEl s' n') × (normal_type_el_eqb phi s n s' n' = true).
Proof.
  destruct y; try discriminate. cbn [normal_form_eqb]. intro h.
  do 2 eexists; split; [reflexivity|exact h].
Qed.

Lemma nf_eqb_cons_el_shape phi s n f m :
  normal_form_eqb phi (nfCons (nfEl s n) f) m = true ->
  ∑ s' n' f', (m = nfCons (nfEl s' n') f') ×
    (normal_type_el_eqb phi s n s' n' = true) × (normal_form_eqb phi f f' = true).
Proof.
  destruct m; try discriminate. cbn [normal_form_eqb]. intro h.
  apply andb_true_iff in h as [h1 h2].
  destruct (nf_eqb_el_shape _ _ _ _ h1) as [s' [n' [-> h1']]].
  do 3 eexists; split; [reflexivity|split; assumption].
Qed.

Lemma deep_normal_whnf_constructV_shape Γ t A nA s i k X Y :
  deep_normal_whnf Σ Γ t (nfConstruct i k (nfCons nfNil X) Y) A nA s ->
  ∑ u args mdecl idecl cdecl vr nargs nT sT,
    (t = tConstruct i k u args) ×
    declared_constructor Σ (i, k) mdecl idecl cdecl ×
    (ind_var i mdecl idecl = Some vr) ×
    (X = masked_instance vr u) ×
    (Y = nfCons (nfEl sT nT) (nf_skipn mdecl.(ind_npars) nargs)) ×
    deep_args Σ Γ args (List.rev (cstr_telescope i mdecl cdecl u)) nargs ×
    deep_type Σ Γ (cstr_node_type i mdecl cdecl u args) nT sT.
Proof.
  intro h0.
  destruct (deep_normal_whnf_peel Σ _ _ _ _ _ _ h0 I)
    as (Ar & nAr & sr & hr & h & hu). clear h0 hr.
  unfold deep_normal_whnf in h. dependent destruction h; try discriminate; try nf_up_absurd.
  all: try peel_absurd.
  all: try neutral_intro_absurd.
  all: try (exfalso; match goal with
    | H : nfConstruct _ _ (normal_instance ?u) _ = _ |- _ => destruct u; discriminate H
    | H : _ = nfConstruct _ _ (normal_instance ?u) _ |- _ => destruct u; discriminate H
    end).
  unfold ctor_mask in *.
  match goal with H : nfConstruct _ _ _ _ = nfConstruct _ _ _ _ |- _ =>
    injection H; intros; subst end.
  do 9 eexists.
  refine (eq_refl, (_, (_, (eq_refl, (eq_refl, (_, _)))))); eassumption.
Qed.

Lemma deep_normal_constructV_certificate Γ t A nA s i k X Y :
  deep_normal Σ Γ t (nfConstruct i k (nfCons nfNil X) Y) A nA s ->
  ∑ u args mdecl idecl cdecl vr nargs nT sT T,
    deep_red_term Σ Γ t (tConstruct i k u args) T s ×
    typing Σ Γ (tConstruct i k u args) T ×
    declared_constructor Σ (i, k) mdecl idecl cdecl ×
    (ind_var i mdecl idecl = Some vr) ×
    (X = masked_instance vr u) ×
    (Y = nfCons (nfEl sT nT) (nf_skipn mdecl.(ind_npars) nargs)) ×
    deep_args Σ Γ args (List.rev (cstr_telescope i mdecl cdecl u)) nargs ×
    deep_type Σ Γ (cstr_node_type i mdecl cdecl u args) nT sT.
Proof.
  intro h. unfold deep_normal in h. depelim h; try discriminate; try nf_up_absurd.
  destruct (deep_normal_whnf_constructV_shape Γ t' A' nA s i k X Y h3)
    as (u & args & md & id & cd & vr & nargs & nT & sT & et & hd & hv & eX & eY & ha & hN).
  subst t'. exists u, args, md, id, cd, vr, nargs, nT, sT, A'.
  exact (h2, (normal_derivation_typing Σ _ h3, (hd, (hv, (eX, (eY, (ha, hN))))))).
Qed.

Lemma constructor_args_npars Γ i k u args md id cd :
  declared_constructor Σ (i, k) md id cd ->
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope i md cd u)) ->
  md.(ind_npars) <= #|args|.
Proof.
  intros hd ca.
  pose proof (ctx_inst_length ca) as hl.
  rewrite context_assumptions_rev in hl. unfold cstr_telescope in hl.
  rewrite context_assumptions_app !context_assumptions_subst_instance in hl.
  destruct hd as [[hdm _] _].
  pose proof (onNpars (PCUICWeakeningEnvTyp.on_declared_minductive wfΣ hdm)) as hn.
  lia.
Qed.

Theorem deep_normal_constructV_context_comparison i k X sT nT nf :
  DeepTypeElUpperAt Σ nT ->
  args_comparison_sound Σ nf ->
  DeepNormalContextComparisonAt Σ
    (nfConstruct i k (nfCons nfNil X) (nfCons (nfEl sT nT) nf)).
Proof.
  intros hEl hat Γ Δ t w A B m nA mA s s' T hm ht hw e hT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  apply andb_true_iff in e as [e0 eArgs].
  apply andb_true_iff in e0 as [e1 eInst].
  apply andb_true_iff in e1 as [ei ek].
  apply eqb_eq in ei. apply Nat.eqb_eq in ek. subst name constructor.
  destruct (nf_eqb_cons_nil_shape _ _ _ eInst) as [X' [-> eMask]].
  destruct (nf_eqb_cons_el_shape _ _ _ _ _ eArgs) as [sT' [nT' [nf' [-> [eEl eF]]]]].
  destruct (deep_normal_constructV_certificate _ _ _ _ _ _ _ _ _ ht)
    as (u & args & md & id & cd & vr & nargs & nT0 & sT0 & TL & hrT & htL & hd & hv
        & eX & eY & ha & hN).
  destruct (deep_normal_constructV_certificate _ _ _ _ _ _ _ _ _ hw)
    as (u' & args' & md' & id' & cd' & vr' & nargs' & nT0' & sT0' & TR & hrW & htR & hd' & hv'
        & eX' & eY' & hb & hN').
  injection eY as eY1 eY2 eY3. injection eY' as eY1' eY2' eY3'.
  subst sT0 nT0 nf sT0' nT0' nf' X X'.
  pose proof hd as hdg. pose proof hd' as hdg'.
  unshelve eapply declared_constructor_to_gen in hdg, hdg'; tea.
  destruct (declared_constructor_inj hdg hdg') as [eMd [eId eCd]].
  subst md' id' cd'. clear hdg hdg'.
  assert (vr' = vr) as -> by congruence.
  destruct (ind_var_some _ _ _ _ hv) as [hmov hvar].
  destruct (typing_construct_origin htL i k u args eq_refl) as [md1 [id1 [cd1 [hd1 cu]]]].
  destruct (typing_construct_origin htR i k u' args' eq_refl) as [md2 [id2 [cd2 [hd2 cu']]]].
  pose proof hd as hdg. pose proof hd1 as hdg1. pose proof hd2 as hdg2.
  unshelve eapply declared_constructor_to_gen in hdg, hdg1, hdg2; tea.
  destruct (declared_constructor_inj hdg hdg1) as [eMd [eId eCd]]. subst md1 id1 cd1.
  destruct (declared_constructor_inj hdg hdg2) as [eMd [eId eCd]]. subst md2 id2 cd2.
  clear hdg hdg1 hdg2.
  pose proof (declared_variance_length i u vr md id (proj1 hd) hvar cu) as hlv.
  pose proof (masked_instance_eqb_cmp vr u u' hlv eMask) as hc.
  pose proof (deep_type_el_upper_chain wfΣ nT hEl Γ Δ _ _ nT' sT sT' hm hN hN' eEl) as ch.
  pose proof (normal_derivation_typing Σ _ ha) as ca. cbn in ca.
  pose proof (normal_derivation_typing Σ _ hb) as cb0. cbn in cb0.
  pose proof (normal_ctx_bridge_ctx_inst wfΣ hm cb0) as cb.
  pose proof (typing_wf_local htL) as wfΓ.
  pose proof (type_Construct Σ Γ i k u args md id cd wfΓ hd cu ca) as tL.
  pose proof (type_Construct Σ Γ i k u' args' md id cd wfΓ hd cu' cb) as tR.
  pose proof (type_chain_with_sortings ch (chain_target_sortings_of wfΣ ch) _ tL) as tLR.
  destruct (deep_args_skipn Γ md.(ind_npars) _ _ _ ha) as [Ξ1 ha1].
  destruct (deep_args_skipn Δ md.(ind_npars) _ _ _ hb) as [Ξ2 hb1].
  pose proof (deep_args_sound_pairwise Σ Γ Δ _ _ _ _ _ _ ha1 hb1 eF hat) as hp.
  assert (hp' : All2 (fun a b => forall T, typing Σ Γ a T -> convSpec0 typing Σ Γ a b T)
    (skipn md.(ind_npars) args) (skipn md.(ind_npars) args')).
  { eapply All2_impl; [exact hp|].
    intros a b p T0 h. exact (normal_sound_arg_pair_sound Γ Δ a b T0 hm p h). }
  pose proof (constructor_args_npars _ _ _ _ _ _ _ _ hd ca) as hlen.
  pose proof (constructor_args_npars _ _ _ _ _ _ _ _ hd cb) as hlen'.
  assert (hc0 : convSpec0 typing Σ Γ (tConstruct i k u args) (tConstruct i k u' args')
    (cstr_node_type i md cd u' args')).
  { clear -wfΣ wfΓ hd hvar cu cu' hc tLR tR ca hp' hlen hlen'.
    revert tLR tR. generalize (cstr_node_type i md cd u' args') as N. intros N tLR tR.
    pose proof (firstn_skipn md.(ind_npars) args) as ea.
    pose proof (firstn_skipn md.(ind_npars) args') as ea'.
    assert (hl : #|firstn md.(ind_npars) args| = md.(ind_npars))
      by (rewrite firstn_length_le; [exact hlen|reflexivity]).
    assert (hl' : #|firstn md.(ind_npars) args'| = md.(ind_npars))
      by (rewrite firstn_length_le; [exact hlen'|reflexivity]).
    revert hp' hl hl' ea ea'.
    generalize (firstn md.(ind_npars) args) as pars, (skipn md.(ind_npars) args) as fields,
      (firstn md.(ind_npars) args') as pars', (skipn md.(ind_npars) args') as fields'.
    intros pars fields pars' fields' hp' hl hl' ea ea'. subst args args'.
    eapply conv_Construct_irr;
      [exact wfΓ|exact hd|exact hvar|exact cu|exact cu'|exact hc|exact hl|exact hl'
      |exact tLR|exact tR|].
    eapply conv_ctx_inst_of_pairs_plain; [exact ca|].
    apply All2_app; [|exact hp'].
    apply All2_same. intros x T0 h. exact (conv_Refl typing Σ Γ x T0 h). }
  pose proof (conversion_along_conv_path Γ _ _ _ TL
    (typing_unique_path wfΣ Γ _ _ TL tLR htL) hc0) as hcL.
  exact (deep_normal_context_conversion_of_reducts wfΣ Γ Δ t w
    (tConstruct i k u args) (tConstruct i k u' args') TL TR T s s'
    hm hrT hrW hcL hT).
Qed.

Ltac full_extra :=
  first
  [ exact tt
  | assumption
  | cbn [indV_args_sound args_el_sound]; exact tt
  | cbn [indV_args_sound]; argsV_from_args
  | cbn [args_el_sound]; refine ((_, _), _); assumption
  | match goal with
    | H : certified_derivation _ (nj_neutral _ _ ?n _ _) |- indV_args_sound ?n =>
        let hf := fresh "hf" in
        pose proof (normal_derivation_neutral_nf _ _ H) as hf;
        cbn [neutral_nf_property] in hf; destruct n; try exact tt; discriminate hf
    end
  | match goal with
    | |- indV_args_sound (nf_up _ _ ?n) =>
        destruct n; cbn [nf_up indV_args_sound] in *; first [exact tt|assumption]
    end
  | apply el_upper_not_type; reflexivity
  | match goal with
    | |- DeepTypeElUpperAt _ (nfSort ?s) =>
        exact (snd (snd (snd (sound_form_context_sound wfΣ (nfSort s)
          (@sf_atom cf gc Σ (nfSort s) (tSort s) eq_refl))) eq_refl))
    end
  | apply both_el; eapply deep_type_indV_both; argsV_from_args
  | match goal with
    | H : certified_derivation _ (nj_neutral _ _ ?n _ _) |- DeepTypeElUpperAt _ ?n =>
        apply both_el; eapply (deep_type_of_neutral_both wfΣ);
          [exact (normal_derivation_neutral_nf Σ _ H)|assumption]
    end
  | match goal with
    | |- DeepTypeElUpperAt _ (nf_up _ _ ?n) =>
        destruct n; cbn [nf_up indV_args_sound] in *; apply both_el;
        first [eapply deep_type_indV_both; assumption
              |eapply (deep_type_up_both wfΣ); assumption]
    end
  | apply both_el;
    solve [eauto 7 using deep_type_product_both, deep_type_ind_args_both] ].

Ltac lam_extra :=
  first
  [ assumption
  | exact tt
  | cbn [lam_body_sound]; exact tt
  | cbn [lam_body_sound]; split; assumption
  | match goal with
    | H : certified_derivation _ (nj_neutral _ _ ?n _ _) |- lam_body_sound ?n =>
        let hf := fresh "hf" in
        pose proof (normal_derivation_neutral_nf _ _ H) as hf;
        cbn [neutral_nf_property] in hf; destruct n; try exact tt; discriminate hf
    end
  | match goal with
    | |- lam_body_sound (nf_up _ _ ?n) => destruct n; exact tt
    end
  | idtac ].

Lemma normal_derivation_comparison_sound_full j
    (h : certified_derivation Σ j) : normal_comparison_full_property j.
Proof.
  induction h; cbn [normal_comparison_full_property] in *; try exact tt; try assumption.
  all: repeat match goal with
    | H : DeepTypeBothAt _ _ × indV_args_sound _ |- _ =>
        let E := fresh "E" in destruct H as [H E]
    | H : DeepNormalContextComparisonAt _ _ × (DeepTypeElUpperAt _ _ × lam_body_sound _) |- _ =>
        let E := fresh "E" in let L := fresh "L" in destruct H as [H [E L]]
    | H : args_comparison_sound _ _ × args_el_sound _ |- _ =>
        let E := fresh "E" in destruct H as [H E]
    end.
  all: try solve [cbn [mfix_comparison_sound]; refine (_, (_, _)); assumption].
  all: try solve [first [eapply (deep_neutral_case_context_comparison wfΣ)
    | eapply (deep_neutral_case_irrel_context_comparison wfΣ)
    | eapply (deep_neutral_case_empty_context_comparison wfΣ)]; eassumption].
  all: repeat match goal with H : DeepTypeBothAt _ _ |- _ => destruct H end.
  all: try match goal with
    | |- DeepTypeBothAt _ _ × _ => split; [|full_extra]
    | |- DeepNormalContextComparisonAt _ _ × _ => split; [|split; [full_extra|lam_extra]]
    | |- args_comparison_sound _ _ × _ => split; [|full_extra]
    end.
  all: try solve [eapply deep_type_indV_both; argsV_from_args].
  all: try solve [eapply deep_normal_indV_context_comparison; argsV_from_args].
  all: try solve [unfold ctor_mask; eapply deep_normal_constructV_context_comparison;
    [assumption|apply args_comparison_sound_skipn; assumption]].
  all: try match goal with
    | |- DeepTypeBothAt _ (nf_up _ _ ?n) =>
        solve [destruct n; cbn [nf_up indV_args_sound] in *;
          first [eapply deep_type_indV_both; assumption
                |eapply (deep_type_up_both wfΣ); assumption]]
    | |- DeepNormalContextComparisonAt _ (nf_up _ _ ?n) =>
        solve [destruct n; cbn [nf_up indV_args_sound] in *;
          first [eapply deep_normal_indV_context_comparison; assumption
                |eapply (deep_normal_up_context_comparison wfΣ); assumption]]
    end.
  all: try solve [eauto 7 using
    deep_type_product_both,
    deep_type_ind_args_both,
    deep_type_of_neutral_both,
    deep_normal_proof_context_comparison,
    deep_normal_product_context_comparison,
    deep_normal_lambda_context_comparison_step,
    deep_normal_ind_args_context_comparison,
    deep_normal_construct_nonrecord_context_comparison,
    deep_normal_record_context_comparison,
    deep_normal_cofix_context_comparison,
    deep_normal_prim_scalar_context_comparison,
    deep_normal_prim_array_context_comparison,
    deep_normal_of_neutral_context_sound,
    deep_neutral_rel_context_comparison,
    deep_neutral_const_context_comparison,
    deep_neutral_app_context_comparison_step,
    deep_neutral_proj_context_comparison,
    deep_neutral_case_context_comparison,
    deep_neutral_case_irrel_context_comparison,
    deep_neutral_case_empty_context_comparison,
    deep_neutral_fix_context_comparison].
  all: try solve [cbn [spine_comparison_sound args_comparison_sound
      context_comparison_sound branches_comparison_sound mfix_comparison_sound];
    repeat split; assumption].
  - pose proof (sound_form_context_sound wfΣ (nfSort s)
      (@sf_atom cf gc Σ (nfSort s) (tSort s) eq_refl)) as hs.
    exact (snd (snd hs) eq_refl).
  - eapply (deep_type_of_neutral_both wfΣ);
      [exact (normal_derivation_neutral_nf Σ _ h2)|exact IHh2].
  - pose proof (sound_form_context_sound wfΣ (nfSort s)
      (@sf_atom cf gc Σ (nfSort s) (tSort s) eq_refl)) as hs.
    exact (fst (snd hs)).
  - eapply (deep_normal_of_neutral_context_sound wfΣ);
      [exact (normal_derivation_neutral_nf Σ _ h2)|exact IHh2].
  - eapply (deep_neutral_case_empty_context_comparison wfΣ); eauto.
    split; assumption.
  - cbn [spine_comparison_sound].
    refine (_, (_, (IHh3, IHh7))); first [assumption | split; assumption].
Qed.

End VarianceForms.
(* END-VARIANCE-BLOCK *)
Definition normal_comparison_property {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (j : normalization_judgment) : Type :=
  match j with
  | nj_type _ _ n _ | nj_type_whnf _ _ n _ => DeepTypeBothAt Σ n
  | nj_normal _ _ n _ _ _ | nj_normal_whnf _ _ n _ _ _ =>
      DeepNormalContextComparisonAt Σ n
  | nj_neutral _ _ n _ _ => DeepNeutralContextComparisonAt Σ n
  | nj_args _ _ _ n => args_comparison_sound Σ n
  | nj_prims _ _ _ _ _ n => args_comparison_sound Σ n
  | nj_spine _ _ _ _ n _ => spine_comparison_sound Σ n
  | nj_context _ _ n => context_comparison_sound Σ n
  | nj_branches _ _ _ _ _ _ _ _ n => branches_comparison_sound Σ n
  | nj_mfix _ _ _ n => mfix_comparison_sound Σ n
  | _ => unit
  end.

Lemma normal_derivation_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) j
    (h : certified_derivation Σ j) : normal_comparison_property Σ j.
Proof.
  pose proof (normal_derivation_comparison_sound_full wfΣ hNorm hInj j h) as hf.
  destruct j; cbn [normal_comparison_property normal_comparison_full_property] in *;
    try exact tt; try exact hf; exact (fst hf).
Qed.

(** Deep comparison soundness, unrestricted: both terms normalized at the
    same assigned type, and the finite comparison of their forms is enough
    for declarative conversion. *)
Theorem deep_normal_comparison_sound
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
    Γ t u A n m nA mA s s' :
  deep_normal Σ Γ t n A nA s ->
  deep_normal Σ Γ u m A mA s' ->
  normal_form_eqb Σ n m = true ->
  convSpec0 typing Σ Γ  t u A.
Proof.
  intros ht hu e.
  pose proof (normal_derivation_comparison_sound wfΣ hNorm hInj _ ht) as hs.
  pose proof (normal_derivation_typing Σ _ ht) as hT.
  exact (hs Γ Γ t u A A m nA mA s s' A
    (normal_ctx_bridge_refl (typing_wf_local hT)) ht hu e hT).
Qed.

End AbstractPositivity.

Set Default Goal Selector "!".
