(* Distributed under the terms of the MIT license. *)
(** Comparison of recursive blocks and application spines using reduction
    witnesses for bodies and arguments. Normal forms are unrestricted. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICEquality PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalSound PCUICNormalComplete PCUICNormalInjectivity
  PCUICNormalContextComplete PCUICNormalReductionComplete PCUICNormalFormEquality.
From Stdlib Require Import ssreflect ssrbool.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition spine_entry_reduction_congruence {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (Γ : context) (a b : app_annot) : Type :=
  eq_binder_annot a.(aa_name) b.(aa_name) ×
  a.(aa_dom) = b.(aa_dom) × a.(aa_cod) = b.(aa_cod) ×
  a.(aa_sdom) = b.(aa_sdom) × a.(aa_scod) = b.(aa_scod) ×
  whred_joinable (Σ := Σ) Γ a.(aa_arg) b.(aa_arg).

Definition mfix_entry_reduction_congruence {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (Γ Ξ : context) (d d' : def sort term) : Type :=
  eq_binder_annot d.(dname) d'.(dname) ×
  d.(dtype) = d'.(dtype) × d.(dsort) = d'.(dsort) × d.(rarg) = d'.(rarg) ×
  whred_joinable (Σ := Σ) (Γ ,,, Ξ) d.(dbody) d'.(dbody).

Lemma reduction_mfix_context_alpha {cf : checker_flags} {gc : GuardChecker} {Σ Γ Ξ defs defs'} :
  All2 (mfix_entry_reduction_congruence Σ Γ Ξ) defs defs' ->
  eq_context_upto_names (fix_context defs) (fix_context defs').
Proof.
  intro agreement. unfold fix_context. apply All2_rev. apply All2_mapi.
  eapply All2_impl; [exact agreement|].
  intros d d' [names [types [sorts [args bodies]]]] i.
  rw -types -sorts. constructor. exact names.
Qed.

Section FixCongruenceComparison.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

Theorem spine_reduction_congruence_comparison {Γ args args'}
    (agreement : All2 (spine_entry_reduction_congruence Σ Γ) args args') :
  forall h g T U n m V W,
    deep_spine Σ Γ h T args n V -> deep_spine Σ Γ g U args' m W ->
    normal_form_eqb Σ n m = true.
Proof.
  induction agreement; intros h g T U n m V W left right.
  - unfold deep_spine in left, right. depelim left. depelim right.
    apply normal_form_eqb_refl.
  - destruct r as [names [domains [codomains [domSort [codSort arguments]]]]].
    destruct x as [na sa sb A B a]. destruct y as [na' sa' sb' A' B' b].
    cbn in *. subst A' B' sa' sb'.
    unfold deep_spine in left, right. depelim left. depelim right.
    pose proof (deep_type_unique wfΣ hNorm hInj left1 right1).1 as edom.
    assert (alpha : eq_context_upto_names (Γ ,, vass na sa A) (Γ ,, vass na' sa A)).
    { constructor; [constructor; exact names|reflexivity]. }
    pose proof (deep_type_alpha_unique wfΣ hNorm hInj alpha left2 right2).1 as ecod.
    pose proof (deep_normal_joinable_comparison wfΣ hNorm hInj
      arguments whred_joinable_refl left3 right3).1 as earg.
    pose proof (IHagreement _ _ _ _ _ _ _ _ left7 right7) as erest.
    cbn [normal_form_eqb]. unfold eq_binder_annot in names.
    now rw names !eqb_refl ?normal_sort_eqb_refl
      (normal_form_eqb_el _ _ _ _ _ edom (normal_sort_eqb_refl _ _))
      (normal_form_eqb_el _ _ _ _ _ ecod (normal_sort_eqb_refl _ _)) earg erest.
Qed.

Theorem mfix_reduction_congruence_comparison {Γ Ξ Ξ' defs defs' n m} :
  eq_context_upto_names Ξ Ξ' ->
  All2 (mfix_entry_reduction_congruence Σ Γ Ξ) defs defs' ->
  deep_mfix Σ Γ Ξ defs n -> deep_mfix Σ Γ Ξ' defs' m ->
  normal_form_eqb Σ n m = true.
Proof.
  intros contexts agreement. induction agreement in n, m |- *; intros left right.
  - unfold deep_mfix in left, right. depelim left. depelim right.
    apply normal_form_eqb_refl.
  - destruct r as [names [types [sorts [args bodies]]]].
    destruct x as [na A body arg s]. destruct y as [na' A' body' arg' s'].
    cbn in *. subst A' arg' s'.
    unfold deep_mfix in left, right. depelim left. depelim right.
    pose proof (deep_type_unique wfΣ hNorm hInj left1 right1).1 as ety.
    assert (extended : eq_context_upto_names (Γ ,,, Ξ') (Γ ,,, Ξ)).
    { apply All2_app; [now symmetry|reflexivity]. }
    pose proof (typing_wf_local (deep_normal_soundness Σ _ _ _ _ _ _ left2)) as wfLeft.
    rw -(All2_length contexts) in right2.
    pose proof (deep_normal_alpha (wfΣ := wfΣ) wfLeft extended right2) as moved.
    pose proof (deep_normal_joinable_comparison wfΣ hNorm hInj
      bodies whred_joinable_refl left2 moved).1 as eb.
    pose proof (IHagreement _ _ left3 right3) as erest.
    cbn [normal_form_eqb]. unfold eq_binder_annot in names.
    now rw names !eqb_refl
      (normal_form_eqb_el _ _ _ _ _ ety (normal_sort_eqb_refl _ _)) eb erest.
Qed.

Theorem neutral_fix_reduction_congruence_comparison
    {Γ defs defs' idx args args' n m A B s s'} :
  All2 (mfix_entry_reduction_congruence Σ Γ (fix_context defs)) defs defs' ->
  All2 (spine_entry_reduction_congruence Σ Γ) args args' ->
  deep_neutral Σ Γ (mkApps (tFix defs idx) args) n A s ->
  deep_neutral Σ Γ (mkApps (tFix defs' idx) args') m B s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros blocks spines left right.
  destruct (normal_derivation_neutral_fix_form _ left _ _ _ eq_refl)
    as (nds & nargs & ->).
  destruct (normal_derivation_neutral_fix_form _ right _ _ _ eq_refl)
    as (mds & margs & ->).
  destruct (normal_derivation_neutral_fix_inv left)
    as (mf & decl & ar & T & node & declared & typed & guard & types & bodies & check & obligations & block & spine).
  destruct (normal_derivation_neutral_fix_inv right)
    as (mf' & decl' & ar' & T' & node' & declared' & typed' & guard' & types' & bodies' & check' & obligations' & block' & spine').
  apply mkApps_notApp_inj in node as [head arguments]; [|reflexivity|reflexivity].
  apply mkApps_notApp_inj in node' as [head' arguments']; [|reflexivity|reflexivity].
  noconf head. noconf head'. subst ar ar'.
  pose proof (mfix_reduction_congruence_comparison
    (reduction_mfix_context_alpha blocks) blocks block block') as eblocks.
  pose proof (spine_reduction_congruence_comparison spines
    _ _ _ _ _ _ _ _ spine spine') as eargs.
  cbn [normal_form_eqb]. now rw eqb_refl eblocks eargs.
Qed.
(** Cofixpoint forms use the same block and spine walks. Their source terms
    are weak-head values, so the certified reduction prefix is the identity. *)
Theorem normal_cofix_reduction_congruence_comparison
    {Γ defs defs' idx args args' nds mds nargs margs A B nA mA s s'} :
  All2 (mfix_entry_reduction_congruence Σ Γ (fix_context defs)) defs defs' ->
  All2 (spine_entry_reduction_congruence Σ Γ) args args' ->
  deep_normal Σ Γ (mkApps (tCoFix defs idx) args)
    (nfCoFix idx nds nargs) A nA s ->
  deep_normal Σ Γ (mkApps (tCoFix defs' idx) args')
    (nfCoFix idx mds margs) B mA s' ->
  normal_form_eqb Σ (nfCoFix idx nds nargs) (nfCoFix idx mds margs) = true.
Proof.
  intros blocks spines left right.
  destruct (deep_normal_cofix_certificate left)
    as (mf & decl & ar & T & TL & reduced & declared & typed & guard & types & bodies & check & block & spine).
  destruct (deep_normal_cofix_certificate right)
    as (mf' & decl' & ar' & T' & TR & reduced' & declared' & typed' & guard' & types' & bodies' & check' & block' & spine').
  pose proof (whnf_whred_identity wfΣ hNorm hInj
    (dn_whnf_cofix_app Σ Γ defs idx args) (deep_red_term_parts reduced).1) as node.
  pose proof (whnf_whred_identity wfΣ hNorm hInj
    (dn_whnf_cofix_app Σ Γ defs' idx args') (deep_red_term_parts reduced').1) as node'.
  apply mkApps_notApp_inj in node as [head arguments]; [|reflexivity|reflexivity].
  apply mkApps_notApp_inj in node' as [head' arguments']; [|reflexivity|reflexivity].
  noconf head. noconf head'. subst ar ar'.
  pose proof (mfix_reduction_congruence_comparison
    (reduction_mfix_context_alpha blocks) blocks block block') as eblocks.
  pose proof (spine_reduction_congruence_comparison spines
    _ _ _ _ _ _ _ _ spine spine') as eargs.
  cbn [normal_form_eqb]. now rw eqb_refl eblocks eargs.
Qed.
End FixCongruenceComparison.

End AbstractPositivity.

Set Default Goal Selector "!".
