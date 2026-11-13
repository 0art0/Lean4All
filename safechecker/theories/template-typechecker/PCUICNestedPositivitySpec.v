(* Distributed under the terms of the MIT license. *)

(** Typed positivity reduction and staged environments; the syntactic part
    is in [PCUICNestedPositivitySyntax], re-exported here. *)
From MetaRocq.SafeChecker Require Export PCUICNestedPositivitySyntax.

(** * PCUICPositivityTypedReduction *)

(** Positivity's cache-independent steps, on typed subjects, are computational
    head steps. This is the termination bridge; it does not enlarge positivity
    with the extra reductions supported by conversion. *)
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality PCUICTyping
  PCUICCumulativitySpec PCUICCases PCUICGlobalEnv PCUICPositivityReduction
  PCUICAnnotatedSpine PCUICAnnotatedProjection PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComplete PCUICComputationalNormalSound PCUICComputationalNormalCertification.
From MetaRocq.PCUIC.Conversion Require Import PCUICFixArgumentRelevance.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations
  PCUICCertifiedComparisonOrder TemplateConversionHeadRanks.
From Stdlib Require Import Lia.
From Stdlib Require ssreflect ssrbool.
From MetaRocq.PCUIC Require PCUICTelescopeWf.
From MetaRocq.SafeChecker Require TemplateConversionEnvironmentModel.

Module PCUICPositivityTypedReduction.
Import ssreflect ssrbool.
From MetaRocq.SafeChecker Require TemplateConversionSimulations.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.PCUIC Require PCUICConversionChain.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module D := PCUICDeepNormal.
Module C := TypingCertificates.
Import TemplateConversionFoundations.TemplateConversionHeadReduction
  TemplateConversionFoundations.TemplateConversionCase.

Lemma positivity_extended_subst_alpha Γ Δ n : eq_context_upto_names Γ Δ ->
  extended_subst Γ n = extended_subst Δ n.
Proof.
  intro alpha. induction alpha as [|d d' Γ Δ decl tail ih] in n |- *; [reflexivity|].
  destruct decl; cbn; rw ?ih; try reflexivity.
  now rw (eq_context_upto_names_context_assumptions _ _ tail).
Qed.

Lemma positivity_expand_lets_alpha Γ Δ t : eq_context_upto_names Γ Δ ->
  expand_lets Γ t = expand_lets Δ t.
Proof.
  intro alpha. unfold expand_lets, expand_lets_k.
  rw (positivity_extended_subst_alpha _ _ 0 alpha)
    (eq_context_upto_names_context_assumptions _ _ alpha) (All2_length alpha).
  reflexivity.
Qed.

Lemma positivity_iota_alpha ind md cd npar p args br :
  eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cd) ->
  positivity_iota_red ind md cd npar p args br = iota_red npar p args br.
Proof.
  intro alpha. unfold positivity_iota_red, iota_red,
    pre_case_branch_context_gen, inst_case_branch_context.
  f_equal. symmetry. apply positivity_expand_lets_alpha.
  exact (inst_case_context_alpha _ _ _ _ alpha).
Qed.

Section Typed.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : C.DeepNormalizationIn Σ).

Lemma positivity_typed_branch_context Γ ci p c brs T md id cd k br
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (constructor : nth_error id.(ind_ctors) k = Some cd)
  (branch : nth_error brs k = Some br) :
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd).
Proof.
  destruct (ComputationalSoundness.annotated_case_parts typed)
    as [ps [md' [id' [declared' [hp [hc [side branches]]]]]]].
  pose proof declared as d. unshelve eapply declared_inductive_to_gen in d; tea.
  pose proof declared' as d'. unshelve eapply declared_inductive_to_gen in d'; tea.
  destruct (declared_inductive_inj d d') as [<- <-].
  destruct branches as [local fields].
  pose proof (All2i_nth_error fields constructor branch) as selected.
  exact selected.1.
Qed.

Lemma positivity_spine_argument Γ f args T n a :
  typing Σ Γ (mkApps f args) T -> nth_error args n = Some a ->
  typing Σ Γ a.(aa_arg) a.(aa_dom) × typing Σ Γ a.(aa_dom) (tSort a.(aa_sdom)).
Proof.
  induction args as [|b args ih] in f, T, n |- *; [intros typed selected; destruct n; discriminate selected|].
  intros typed selected. cbn in typed. destruct n.
  - injection selected as <-. destruct (annotated_mkApps_head typed) as [U head].
    destruct (annotated_app_inversion head) as [domain [codomain [function argument]]].
    split; [exact argument|].
    destruct domain.2 as [s [sorted [[equal relevance]]]]. cbn in equal. now subst s.
  - exact (ih _ _ _ typed selected).
Qed.

Lemma positivity_fix_relevance Γ defs idx args T narg fn a :
  typing Σ Γ (mkApps (tFix defs idx) args) T ->
  fix_recursive_relevance defs idx = Some Relevant ->
  unfold_fix defs idx = Some (narg, fn) -> nth_error args narg = Some a ->
  isSortRel a.(aa_sdom) Relevant.
Proof.
  intros typed relevant unfolded selected.
  destruct (positivity_spine_argument _ _ _ _ _ _ typed selected) as [argument sorted].
  unfold unfold_fix in unfolded. destruct (nth_error defs idx) as [d|] eqn:declared; [|discriminate].
  injection unfolded as <- _.
  destruct (fix_argument_binder wfΣ hInj hNorm typed declared selected argument sorted)
    as [na [binder relevance]].
  unfold fix_recursive_relevance in relevant. rw declared /= in relevant.
  destruct (telescope_binder (rarg d) (dtype d)) as [na'|] eqn:raw; cbn in relevant; [|discriminate].
  injection binder as <-.
  injection relevant as relevant. congruence.
Qed.
Lemma typed_up_inductive {Γ s s' A i u args} : typing Σ Γ (tUp s s' A) (tInd i u args) -> False.
Proof.
  intro typed. eapply TemplateConversionSimulations.TemplateConversionSimulation.typed_lift_not_inductive;
    [eassumption..|exact typed|apply PCUICConversionChain.chain_nil].
Qed.
Lemma typed_up_product {Γ s s' A na sa sb B C} : typing Σ Γ (tUp s s' A) (tProd na sa sb B C) -> False.
Proof.
  intro typed. eapply TemplateConversionSimulations.TemplateConversionSimulation.typed_lift_not_product;
    [eassumption..|exact typed].
Qed.
(** A typed arity lift is not at an inductive type, and when it is applied
    its stored arity is a product ending at a sort, which the reduction reads
    as it stands (TO_REVIEW notes 101, 103). *)
Lemma typed_upA_inductive {Γ T s' f i u args} : typing Σ Γ (tUpA T s' f) (tInd i u args) -> False.
Proof.
  intro typed. change (tUpA T s' f) with (mkApps (tUpA T s' f) []) in typed.
  eapply TemplateConversionSimulations.TemplateConversionSimulation.typed_arity_lift_spine_not_inductive;
    [eassumption..|exact typed|apply PCUICConversionChain.chain_nil].
Qed.
Lemma typed_upA_arity {Γ T s' f X} :
  typing Σ Γ (tUpA T s' f) X ->
  ∑ na0 sA0 sB0 A0 B0 s0,
    (T = tProd na0 sA0 sB0 A0 B0) × ((arity_concl B0 = Some s0) ×
    ((arity_core T = T) × ((arity_pushable T = true) × typing Σ Γ f T))).
Proof.
  intro typed.
  destruct (ComputationalSoundness.inversion_tUpA_parts typed)
    as (na0 & sA0 & sB0 & A0 & B0 & s0 & sT & sU & eP & hg & hT & concl0 & rest).
  exists na0, sA0, sB0, A0, B0, s0. split; [exact eP|]. split; [exact concl0|].
  assert (core0 : arity_core T = T).
  { rw eP. exact (arity_core_arity (tProd na0 sA0 sB0 A0 B0) s0 concl0). }
  split; [exact core0|]. split; [|exact hg].
  unfold arity_pushable. rw core0. rw eP.
  change (match arity_concl B0 with Some _ => true | None => false end = true).
  now rw concl0.
Qed.
(** The values an arity lift waits for are computational weak head normal
    forms (TO_REVIEW note 98). *)
Lemma pos_lift_value_whnf Γ f : pos_lift_value f = true -> D.whnf Σ Γ f.
Proof.
  induction f; intro v.
  all: try (destruct (pos_lift_value_fix_inv _ v I) as [mfix0 [idx0 [args0 [d0 [[shape nth] short]]]]];
    rw shape; apply D.dn_whnf_ne; eapply D.dn_whne_fix_short;
    [unfold unfold_fix; rw nth; reflexivity|];
    apply (proj2 (nth_error_None _ _)); rw length_map; exact short).
  - apply D.dn_whnf_lambda.
  - apply D.dn_whnf_upA. cbn [pos_lift_value] in v. exact (IHf2 v).
Qed.

Lemma pos_cofix_value_whnf Γ f : pos_cofix_value f = true -> D.whnf Σ Γ f.
Proof.
  induction f; intro v.
  all: try (destruct (pos_cofix_value_cases _ v) as [hc|[T0 [r0 [g0 [shape _]]]]];
    [|discriminate shape];
    destruct (head_cofix_inv _ hc) as [mfix0 [idx0 [args0 shape]]];
    rw shape; apply D.dn_whnf_cofix_app).
  apply D.dn_whnf_upA. cbn [pos_cofix_value] in v. exact (IHf2 v).
Qed.

Lemma positivity_step_computational Γ t u (step : positivity_step Σ Γ t u) :
  forall T, typing Σ Γ t T -> D.whred1 Σ Γ t u.
Proof.
  induction step; intros result_type typed.
  - apply D.dn_beta.
  - apply D.dn_zeta.
  - eapply D.dn_delta; [apply declared_constant_from_gen; exact e|exact e0].
  - assert (declared : declared_inductive Σ ci.(ci_ind) mdecl idecl).
    { apply declared_inductive_from_gen. exact (lookup_inductive_declared _ _ _ _ e). }
    pose proof (positivity_typed_branch_context _ _ _ _ _ _ _ _ _ _ _ typed declared e1 e2) as alpha.
    rw (positivity_iota_alpha _ _ _ _ _ _ _ alpha).
    eapply D.dn_iota; [exact declared|exact e0|exact e2| |].
    + rw (eq_context_upto_names_context_assumptions _ _ alpha) cstr_branch_context_assumptions.
      exact e3.
    + pose proof (template_iota_instance_agreement wfΣ hInj hNorm typed) as instances.
      rw (template_universes_masked_eqb wfΣ _ _ _ _ _ declared) in instances. now injection instances.
  - eapply D.dn_cofix_proj; eassumption.
  - eapply D.dn_proj; [exact e|].
    exact (template_projection_instance_agreement wfΣ hInj hNorm typed).
  - assert (selected : ∑ a, nth_error args narg = Some a).
    { unfold is_constructor in e1. rw nth_error_map in e1.
      destruct (nth_error args narg) as [a|]; [now exists a|discriminate]. }
    destruct selected as [a selected].
    eapply D.dn_fix; [exact e0|exact e1|exact selected|].
    exact (positivity_fix_relevance _ _ _ _ _ _ _ _ typed e e0 selected).
  - assert (selected : nth_error (pre ++ a :: suffix) narg = Some a).
    { rw -e1 (nth_error_app_ge pre (a :: suffix) #|pre| ltac:(lia)) Nat.sub_diag. reflexivity. }
    destruct (positivity_spine_argument _ _ _ _ _ _ typed selected) as [argument sorted].
    eapply D.dn_fix_arg; [exact e0|exact e1| |exact (IHstep _ argument)].
    exact (positivity_fix_relevance _ _ _ _ _ _ _ _ typed e e0 selected).
  - exfalso. exact (typed_up_product (annotated_app_head typed)).
  - exfalso. destruct (ComputationalSoundness.annotated_case_parts typed)
      as [ps [md [id [d [hp [hc rest]]]]]].
    exact (typed_up_inductive hc).
  - exfalso. destruct (annotated_projection_inversion typed)
      as [md [id [cd [pd [declared [consistent [scrutinee rest]]]]]]].
    exact (typed_up_inductive scrutinee).
  - exfalso.
    assert (selected : nth_error (pre ++ a :: suffix) narg = Some a).
    { rw -e1 (nth_error_app_ge pre (a :: suffix) #|pre| ltac:(lia)) Nat.sub_diag. reflexivity. }
    destruct (annotated_mkApps_head typed) as [V fixTyped].
    destruct (PCUICFixArgumentRelevance.annotated_fix_inversion fixTyped)
      as [d [s0 [declared [_ [_ guarded]]]]].
    assert (narg = d.(rarg)) as ->.
    { unfold unfold_fix in e0. rw declared in e0. congruence. }
    destruct (PCUICFixArgumentRelevance.fix_argument_inductive wfΣ hInj hNorm typed declared selected)
      as [ind' [u' [pars' typedArg]]].
    rw e2 in typedArg. exact (typed_up_inductive typedArg).
  - apply D.dn_step_app. eapply IHstep. exact (annotated_app_head typed).
  - assert (declared : declared_inductive Σ ci.(ci_ind) mdecl idecl).
    { apply declared_inductive_from_gen. exact (lookup_inductive_declared _ _ _ _ e). }
    destruct (ComputationalSoundness.annotated_case_parts typed)
      as [ps [md [id [d [hp [hc rest]]]]]].
    eapply D.dn_step_case; [exact declared|exact e0|exact (IHstep _ hc)].
  - apply D.dn_step_proj.
    destruct (annotated_projection_inversion typed)
      as [md [id [cd [pd [declared [consistent [scrutinee rest]]]]]]].
    exact (IHstep _ scrutinee).
  - apply D.dn_step_upA.
    destruct (ComputationalSoundness.inversion_tUpA_parts typed)
      as (na' & sA' & sB' & A' & B' & s & sT & sU & eP & hg & rest).
    exact (IHstep _ hg).
  - destruct (typed_upA_arity (annotated_app_head typed))
      as [na0 [sA0 [sB0 [A0 [B0 [s0 [eP [concl0 [core0 [pushable hg]]]]]]]]]].
    match goal with core : arity_core _ = tProd _ _ _ _ _ |- _ =>
      rw core0 in core; rw eP in core; injection core as -> -> -> -> -> end.
    subst T. eapply D.dn_upA_beta; [eassumption|]. now apply pos_lift_value_whnf.
  - exfalso. destruct (typed_upA_arity (annotated_app_head typed))
      as [na0 [sA0 [sB0 [A0 [B0 [s0 [eP [concl0 [core0 [pushable hg]]]]]]]]]].
    congruence.
  - exfalso. destruct (ComputationalSoundness.annotated_case_parts typed)
      as [ps [md [id [d [hp [hc rest]]]]]].
    exact (typed_upA_inductive hc).
  - exfalso. destruct (annotated_projection_inversion typed)
      as [md [id [cd [pd [declared [consistent [scrutinee rest]]]]]]].
    exact (typed_upA_inductive scrutinee).
  - exfalso.
    assert (selected : nth_error (pre ++ a :: suffix) narg = Some a).
    { rw -e1 (nth_error_app_ge pre (a :: suffix) #|pre| ltac:(lia)) Nat.sub_diag. reflexivity. }
    destruct (annotated_mkApps_head typed) as [V fixTyped].
    destruct (PCUICFixArgumentRelevance.annotated_fix_inversion fixTyped)
      as [d [s0 [declared [_ [_ guarded]]]]].
    assert (narg = d.(rarg)) as ->.
    { unfold unfold_fix in e0. rw declared in e0. congruence. }
    destruct (PCUICFixArgumentRelevance.fix_argument_inductive wfΣ hInj hNorm typed declared selected)
      as [ind' [u' [pars' typedArg]]].
    rw e2 in typedArg. exact (typed_upA_inductive typedArg).
  - exfalso. destruct (typed_upA_arity typed)
      as [na0 [sA0 [sB0 [A0 [B0 [s0 [eP [concl0 [core0 [pushable hg]]]]]]]]]].
    rw eP in hg. exact (typed_up_product hg).
  - destruct (typed_upA_arity (annotated_app_head typed))
      as [na0 [sA0 [sB0 [A0 [B0 [s0 [eP [concl0 [core0 [pushable hg]]]]]]]]]].
    match goal with core : arity_core _ = tProd _ _ _ _ _ |- _ =>
      rw core0 in core; rw eP in core; injection core as -> -> -> -> -> end.
    subst T. eapply D.dn_upA_beta; [eassumption|]. now apply pos_cofix_value_whnf.
Qed.

(** A typed term takes no lift-dropping step (TO_REVIEW note 61): elimination
    positions of typed terms never hold a lift. So the silent steps of a typed
    term are exactly the pushes of an arity lift (TO_REVIEW note 98). *)
Lemma positivity_step_typed_silent Γ t u (step : positivity_step Σ Γ t u) :
  forall T, typing Σ Γ t T -> positivity_drop step = positivity_push step.
Proof.
  induction step; intros result_type typed; cbn [positivity_drop positivity_push]; try reflexivity.
  - assert (selected : nth_error (pre ++ a :: suffix) narg = Some a).
    { rw -e1 (nth_error_app_ge pre (a :: suffix) #|pre| ltac:(lia)) Nat.sub_diag. reflexivity. }
    destruct (positivity_spine_argument _ _ _ _ _ _ typed selected) as [argument sorted].
    exact (IHstep _ argument).
  - exfalso. exact (typed_up_product (annotated_app_head typed)).
  - exfalso. destruct (ComputationalSoundness.annotated_case_parts typed)
      as [ps [md [id [d [hp [hc rest]]]]]].
    exact (typed_up_inductive hc).
  - exfalso. destruct (annotated_projection_inversion typed)
      as [md [id [cd [pd [declared [consistent [scrutinee rest]]]]]]].
    exact (typed_up_inductive scrutinee).
  - exfalso.
    assert (selected : nth_error (pre ++ a :: suffix) narg = Some a).
    { rw -e1 (nth_error_app_ge pre (a :: suffix) #|pre| ltac:(lia)) Nat.sub_diag. reflexivity. }
    destruct (annotated_mkApps_head typed) as [V fixTyped].
    destruct (PCUICFixArgumentRelevance.annotated_fix_inversion fixTyped)
      as [d [s0 [declared [_ [_ guarded]]]]].
    assert (narg = d.(rarg)) as ->.
    { unfold unfold_fix in e0. rw declared in e0. congruence. }
    destruct (PCUICFixArgumentRelevance.fix_argument_inductive wfΣ hInj hNorm typed declared selected)
      as [ind' [u' [pars' typedArg]]].
    rw e2 in typedArg. exact (typed_up_inductive typedArg).
  - exact (IHstep _ (annotated_app_head typed)).
  - destruct (ComputationalSoundness.annotated_case_parts typed)
      as [ps [md [id [d [hp [hc rest]]]]]].
    exact (IHstep _ hc).
  - destruct (annotated_projection_inversion typed)
      as [md [id [cd [pd [declared [consistent [scrutinee rest]]]]]]].
    exact (IHstep _ scrutinee).
  - destruct (ComputationalSoundness.inversion_tUpA_parts typed)
      as (na' & sA' & sB' & A' & B' & s & sT & sU & eP & hg & rest).
    exact (IHstep _ hg).
  - exfalso. destruct (typed_upA_arity (annotated_app_head typed))
      as [na0 [sA0 [sB0 [A0 [B0 [s0 [eP [concl0 [core0 [pushable hg]]]]]]]]]].
    congruence.
  - exfalso. destruct (ComputationalSoundness.annotated_case_parts typed)
      as [ps [md [id [d [hp [hc rest]]]]]].
    exact (typed_upA_inductive hc).
  - exfalso. destruct (annotated_projection_inversion typed)
      as [md [id [cd [pd [declared [consistent [scrutinee rest]]]]]]].
    exact (typed_upA_inductive scrutinee).
  - exfalso.
    assert (selected : nth_error (pre ++ a :: suffix) narg = Some a).
    { rw -e1 (nth_error_app_ge pre (a :: suffix) #|pre| ltac:(lia)) Nat.sub_diag. reflexivity. }
    destruct (annotated_mkApps_head typed) as [V fixTyped].
    destruct (PCUICFixArgumentRelevance.annotated_fix_inversion fixTyped)
      as [d [s0 [declared [_ [_ guarded]]]]].
    assert (narg = d.(rarg)) as ->.
    { unfold unfold_fix in e0. rw declared in e0. congruence. }
    destruct (PCUICFixArgumentRelevance.fix_argument_inductive wfΣ hInj hNorm typed declared selected)
      as [ind' [u' [pars' typedArg]]].
    rw e2 in typedArg. exact (typed_upA_inductive typedArg).
  - exfalso. destruct (typed_upA_arity typed)
      as [na0 [sA0 [sB0 [A0 [B0 [s0 [eP [concl0 [core0 [pushable hg]]]]]]]]]].
    rw eP in hg. exact (typed_up_product hg).
Qed.

Theorem positivity_step_certified Γ t u (step : positivity_step Σ Γ t u)
  T (typed : typing Σ Γ t T) : C.whred1 Σ Γ t u.
Proof.
  exact (ComputationalCertification.computational_derivation_certification wfΣ hNorm hInj hHeads
    (positivity_step_computational _ _ _ step T typed) T typed).
Qed.

Theorem positivity_step_typing Γ t u (step : positivity_step Σ Γ t u)
  T (typed : typing Σ Γ t T) :
  typing Σ Γ u T × convSpec0 typing Σ Γ  t u T.
Proof.
  exact (ComputationalCertification.computation_step_sound wfΣ hNorm hInj hHeads
    (positivity_step_computational _ _ _ step T typed) typed).
Qed.
End Typed.

Section NormalizationRank.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : C.DeepNormalizationIn Σ).

Lemma positivity_type_reduct_smaller Γ t u n s
  (cert : C.deep_type Σ Γ t n s) (step : positivity_step Σ Γ t u) :
  ∑ reduct : C.deep_type Σ Γ u n s,
    certified_derivation_size _ reduct < certified_derivation_size _ cert.
Proof.
  unfold C.deep_type in cert. depelim cert.
  rename cert1 into reducing. rename cert2 into normal.
  unfold C.deep_red_type in reducing. depelim reducing.
  pose proof (positivity_step_certified wfΣ hInj hHeads hNorm _ _ _ step _ t0) as checked.
  destruct (positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ step _ t0) as [typed converted].
  unfold C.whred in reducing1. depelim reducing1.
  - exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj reducing2 checked).
  - pose proof (PCUICNormalComplete.weak_head_step_unique wfΣ hNorm hInj _ _ _ _ reducing1_1 checked) as same.
    subst u0.
    assert (conversion : convSpec0 typing Σ Γ  u A' (tSort s)).
    { eapply conv_Trans; [exact (wf_local_closed_context (typing_wf_local t0))| |exact c].
      now apply conv_Sym. }
    exists (C.dn_type_red Σ Γ u A' n s
      (C.dn_red_type Σ Γ u A' s typed reducing1_2 reducing2 conversion) normal).
    cbv beta iota zeta delta [certified_derivation_size C.certified_derivation_rec]. lia.
Qed.
Lemma positivity_product_children_smaller Γ na sA sB A B n s
  (cert : C.deep_type Σ Γ (tProd na sA sB A B) n s) :
  ∑ nA nB (left : C.deep_type Σ Γ A nA sA)
    (right : C.deep_type Σ (Γ ,, vass na sA A) B nB sB),
    (certified_derivation_size _ left < certified_derivation_size _ cert) *
    (certified_derivation_size _ right < certified_derivation_size _ cert).
Proof.
  unfold C.deep_type in cert. depelim cert.
  rename cert1 into reducing. rename cert2 into normal.
  unfold C.deep_red_type in reducing. depelim reducing.
  unfold C.whred in reducing1. depelim reducing1.
  - unfold C.deep_type_whnf in normal. depelim normal.
    + exists nA, nB, normal1, normal2.
      cbv beta iota zeta delta [certified_derivation_size C.certified_derivation_rec].
      split; lia.
    + exfalso. now eapply deep_whne_not_product.
  - exfalso. eapply (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj).
    + apply C.dn_whnf_prod.
    + exact reducing1_1.
Qed.
End NormalizationRank.
End PCUICPositivityTypedReduction.
Export PCUICPositivityTypedReduction.

(** * PCUICPositivityStaged *)

(** Removing pending arities preserves positivity reduction on typed terms.
    The typing remains in the staged environment: recursive references need
    not be typable in the prefix. Only eliminations are reflected. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv PCUICPositivityReduction PCUICTelescopeWf PCUICAnnotatedSpine PCUICAnnotatedProjection.
Import PCUICNormalInjectivity PCUICComputationalNormalSound.
Import TemplateConversionEnvironmentModel.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Record positivity_environment_prefix {cf : checker_flags} (Σ Σ' : global_env_ext) : Prop := {
  positivity_prefix_constant : forall kn cb,
    lookup_env Σ' kn = Some (ConstantDecl cb) -> lookup_env Σ kn = Some (ConstantDecl cb);
  positivity_prefix_eliminable : forall ind md id,
    lookup_inductive Σ' ind = Some (md, id) -> id.(ind_kelim) <> None ->
    lookup_inductive Σ ind = Some (md, id)
}.

Section Prefix.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ Σ' : global_env_ext} (wfΣ' : wf Σ')
  (prefix : positivity_environment_prefix Σ Σ').

Lemma positivity_step_prefix Γ t u (step : positivity_step Σ' Γ t u) :
  forall T, typing Σ' Γ t T -> positivity_step Σ Γ t u.
Proof.
  induction step; intros result_type typed.
  - apply pos_beta.
  - apply pos_zeta.
  - eapply pos_delta; [exact (positivity_prefix_constant _ _ prefix _ _ e)|exact e0|exact i].
  - eapply pos_iota; try eassumption.
    eapply positivity_prefix_eliminable; [exact prefix|exact e|].
    eapply (template_typed_case_eliminable wfΣ'); [exact typed|].
    apply declared_inductive_from_gen. exact (lookup_inductive_declared _ _ _ _ e).
  - eapply pos_cofix_proj; exact e.
  - eapply pos_proj; exact e.
  - eapply pos_fix; eassumption.
  - eapply pos_fix_arg; try eassumption.
    assert (selected : nth_error (pre ++ a :: suffix) narg = Some a).
    { rw -e1 (nth_error_app_ge pre (a :: suffix) #|pre| ltac:(lia)) Nat.sub_diag. reflexivity. }
    exact (IHstep _ (positivity_spine_argument _ _ _ _ _ _ typed selected).1).
  - apply pos_up_app.
  - eapply pos_up_case; [|exact e0].
    eapply positivity_prefix_eliminable; [exact prefix|exact e|].
    eapply (template_typed_case_eliminable wfΣ'); [exact typed|].
    apply declared_inductive_from_gen. exact (lookup_inductive_declared _ _ _ _ e).
  - apply pos_up_proj.
  - eapply pos_up_fix_arg; eassumption.
  - eapply pos_step_app; [exact e|]. exact (IHstep _ (annotated_app_head typed)).
  - eapply pos_step_case; [|exact e0|].
    + eapply positivity_prefix_eliminable; [exact prefix|exact e|].
      eapply (template_typed_case_eliminable wfΣ'); [exact typed|].
      apply declared_inductive_from_gen. exact (lookup_inductive_declared _ _ _ _ e).
    + destruct (ComputationalSoundness.annotated_case_parts typed)
        as [ps [md [id [declared [returned [scrutinee rest]]]]]].
      exact (IHstep _ scrutinee).
  - apply pos_step_proj.
    destruct (annotated_projection_inversion typed)
      as [md [id [cd [pd [declared [consistent [scrutinee rest]]]]]]].
    exact (IHstep _ scrutinee).
  - apply pos_step_upA.
    destruct (ComputationalSoundness.inversion_tUpA_parts typed)
      as (na' & sA' & sB' & A' & B' & s & sT & sU & eP & hg & rest).
    exact (IHstep _ hg).
  - eapply pos_upA_beta; eassumption.
  - eapply pos_upA_app; eassumption.
  - eapply pos_upA_case; [|eassumption|eassumption].
    eapply positivity_prefix_eliminable; [exact prefix|exact e|].
    eapply (template_typed_case_eliminable wfΣ'); [exact typed|].
    apply declared_inductive_from_gen. exact (lookup_inductive_declared _ _ _ _ e).
  - apply pos_upA_proj. assumption.
  - eapply pos_upA_fix_arg; eassumption.
  - apply pos_upA_up.
  - eapply pos_upA_cofix; eassumption.
Qed.

Lemma positivity_reduction_prefix (hInj : DeepTypeCtorInjStatement Σ') (hHeads : DeclarativeNeutralInjectivity Σ')
  (hNorm : C.DeepNormalizationIn Σ') Γ t u
  (red : positivity_reduction Σ' Γ t u) :
  forall T, typing Σ' Γ t T -> positivity_reduction Σ Γ t u.
Proof.
  induction red; intros result_type typed; [apply pos_red_refl|].
  eapply pos_red_step.
  - exact (positivity_step_prefix _ _ _ p _ typed).
  - exact (IHred _ (positivity_step_typing wfΣ' hInj hHeads hNorm _ _ _ p _ typed).1).
Qed.

Lemma positivity_reduction_typing (hInj : DeepTypeCtorInjStatement Σ') (hHeads : DeclarativeNeutralInjectivity Σ')
  (hNorm : C.DeepNormalizationIn Σ') Γ t u
  (red : positivity_reduction Σ' Γ t u) :
  forall T, typing Σ' Γ t T -> typing Σ' Γ u T.
Proof.
  induction red; intros T typed; [exact typed|].
  exact (IHred _ (positivity_step_typing wfΣ' hInj hHeads hNorm _ _ _ p _ typed).1).
Qed.

Lemma positive_argument_prefix (hInj : DeepTypeCtorInjStatement Σ') (hHeads : DeclarativeNeutralInjectivity Σ')
  (hNorm : C.DeepNormalizationIn Σ') kn md Γ t
  (positive : positive_cstr_arg Σ' kn md Γ t) :
  forall T, typing Σ' Γ t T -> positive_cstr_arg Σ kn md Γ t.
Proof.
  induction positive; intros result_type typed.
  - now apply pos_arg_closed.
  - eapply pos_arg_concl; eassumption.
  - apply pos_arg_let. eapply IHpositive.
    exact (positivity_step_typing wfΣ' hInj hHeads hNorm _ _ _
      (pos_zeta Σ' Γ na s b ty ty' T) _ typed).1.
  - apply pos_arg_ass; [assumption|].
    exact (IHpositive _ (inversion_Prod_codom typed)).
  - eapply pos_arg_red.
    + exact (positivity_reduction_prefix hInj hHeads hNorm _ _ _ p _ typed).
    + exact (IHpositive _ (positivity_reduction_typing hInj hHeads hNorm _ _ _ p _ typed)).
  - apply pos_arg_up.
    exact (IHpositive _ (PCUICConversionBoundary.inversion_tUp typed).1).
Qed.

Lemma positive_constructor_prefix (hInj : DeepTypeCtorInjStatement Σ') (hHeads : DeclarativeNeutralInjectivity Σ')
  (hNorm : C.DeepNormalizationIn Σ') kn md i Γ t
  (positive : positive_cstr Σ' kn md i Γ t) :
  forall T, typing Σ' Γ t T -> positive_cstr Σ kn md i Γ t.
Proof.
  induction positive; intros result_type typed.
  - now apply pos_concl.
  - apply pos_let. eapply IHpositive.
    exact (positivity_step_typing wfΣ' hInj hHeads hNorm _ _ _
      (pos_zeta Σ' Γ na s b ty ty' T) _ typed).1.
  - apply pos_ass.
    + eapply positive_argument_prefix; [exact hInj|exact hHeads|exact hNorm|exact p|].
      exact (unlift_TypUniv (annotated_prod_decl typed)).
    + exact (IHpositive _ (inversion_Prod_codom typed)).
Qed.
End Prefix.

Lemma arities_positivity_prefix {cf : checker_flags} (Σ : global_env_ext) kn md :
  positivity_environment_prefix Σ (arities_env Σ kn md).
Proof.
  constructor.
  - intros name cb found.
    change ((if eqb name kn then Some (InductiveDecl (arities_decl md)) else lookup_env Σ name) = Some (ConstantDecl cb)) in found.
    destruct (eqb name kn); [discriminate|exact found].
  - intros ind block body found eliminable.
    unfold lookup_inductive, lookup_inductive_gen, lookup_minductive_gen in found |- *.
    change (lookup_env (arities_env Σ kn md) ind.(inductive_mind)) with
      (if eqb ind.(inductive_mind) kn then Some (InductiveDecl (arities_decl md))
       else lookup_env Σ ind.(inductive_mind)) in found.
    destruct (eqb ind.(inductive_mind) kn); [|exact found].
    cbn [arities_decl ind_bodies] in found. rw nth_error_map in found.
    destruct (nth_error md.(ind_bodies) ind.(inductive_ind)) as [b|]; [|discriminate].
    injection found as <- <-. exfalso. apply eliminable. reflexivity.
Qed.

