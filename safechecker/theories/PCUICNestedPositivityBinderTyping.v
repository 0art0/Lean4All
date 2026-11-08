(* Distributed under the terms of the MIT license. *)
(** Binder-compatible normalization preserves typing and typed conversion of
    original sources. Structural transport handles context changes, universes
    and actual substitutions; computational metadata survives normalization.
    Symbolic output transport uses the structural results, not source typing. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICPositivityReduction
 PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedCumulTyping PCUICClosedTyp PCUICCumulativitySpec PCUICWfUniverses PCUICEquality.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalSound PCUICComputationalNormalSound.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.SafeChecker Require Import PCUICPositivityTypedReduction PCUICPositivityReduce
 PCUICNestedPositivityBinderNormalization PCUICNestedPositivitySubstitutionReduction
 PCUICNestedPositivityUniverseReduction PCUICNestedPositivityReductionMetadata.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Syntax.
Context {cf:checker_flags}(Σ:global_env_ext).
Lemma nested_binder_reduction_context Γ t u (reduced:nested_binder_reduction Σ Γ t u) :
 forall Δ, nested_binder_reduction Σ Δ t u.
Proof.
 induction reduced; intro Δ.
 - apply nbr_head. exact(positivity_reduction_context Σ Γ Δ _ _ p).
 - apply nbr_product; [apply IHreduced1|apply IHreduced2].
 - apply nbr_lambda; [apply IHreduced1|apply IHreduced2].
 - eapply nbr_trans; [apply IHreduced1|apply IHreduced2].
Qed.
Lemma nested_binder_reduction_substitution Γ t u (reduced:nested_binder_reduction Σ Γ t u) :
 forall Δ values k, nested_binder_reduction Σ Δ(subst values k t)(subst values k u).
Proof.
 induction reduced; intros Δ values k.
 - apply nbr_head. eapply positivity_reduction_context. now apply nested_positivity_reduction_substitution.
 - cbn. apply nbr_product; [apply IHreduced1|apply IHreduced2].
 - cbn. apply nbr_lambda; [apply IHreduced1|apply IHreduced2].
 - eapply nbr_trans; [apply IHreduced1|apply IHreduced2].
Qed.
Lemma nested_binder_reduction_instance Γ t u (reduced:nested_binder_reduction Σ Γ t u) :
 forall Δ instance, nested_binder_reduction Σ Δ(subst_instance instance t)(subst_instance instance u).
Proof.
 induction reduced; intros Δ instance.
 - apply nbr_head. eapply positivity_reduction_context. now apply nested_positivity_reduction_instance.
 - cbn. apply nbr_product; [apply IHreduced1|apply IHreduced2].
 - cbn. apply nbr_lambda; [apply IHreduced1|apply IHreduced2].
 - eapply nbr_trans; [apply IHreduced1|apply IHreduced2].
Qed.
Lemma nested_binder_reduction_constructor_instance Γ t u (reduced:nested_binder_reduction Σ Γ t u)
 Δ instance actual :
 nested_binder_reduction Σ Δ(nested_constructor_instance instance actual t)
  (nested_constructor_instance instance actual u).
Proof.
 unfold nested_constructor_instance. apply nested_binder_reduction_substitution with(Γ:=Γ).
 eapply nested_binder_reduction_instance; exact reduced.
Qed.
End Syntax.
Section Typed.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ).
Lemma nested_head_reduction_comparison Γ t u (reduced:positivity_reduction Σ Γ t u) :
 forall T, typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t u T.
Proof.
 induction reduced; intros T typed; [now apply cumul_Refl|].
 destruct(positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ p _ typed) as [typed_next comparison].
 eapply cumul_Trans; [exact(typing_closed_context typed)|exact comparison|now apply IHreduced].
Qed.
Theorem nested_binder_reduction_comparison Γ t u (reduced:nested_binder_reduction Σ Γ t u) :
 forall T, typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t u T.
Proof.
 induction reduced; intros T typed.
 - eapply nested_head_reduction_comparison; eassumption.
 - pose proof(annotated_prod_decl typed) as domain.
   pose proof(inversion_Prod_codom typed) as body.
   pose proof(IHreduced1 _ (unlift_TypUniv domain)) as domain_conversion.
   pose proof(IHreduced2 _ body) as body_conversion.
   assert(comparison:cumulSpec0 typing Σ Γ Conv(tProd na sa sb A B)(tProd na sa sb A' B')
      (tSort(Sort.sort_of_product sa sb))).
   { eapply cumul_Prod; [reflexivity|apply compare_sort_refl| |apply compare_sort_refl| |exact domain|exact domain_conversion|exact body_conversion].
     - exact(typing_wf_sort wfΣ (unlift_TypUniv domain)).
     - exact(typing_wf_sort wfΣ body). }
   exact(conversion_retype wfΣ comparison typed).
 - destruct(ComputationalSoundness.annotated_lambda_parts typed) as [domain [codomain body]].
   pose proof(IHreduced1 _ (unlift_TypUniv domain)) as domain_conversion.
   pose proof(IHreduced2 _ body) as body_conversion.
   assert(comparison:cumulSpec0 typing Σ Γ Conv(tLambda na sa sb A B b)(tLambda na sa sb A' B b')
      (tProd na sa sb A B)).
   { eapply cumul_Lambda; [reflexivity|apply compare_sort_refl| |apply compare_sort_refl| |exact domain|exact domain_conversion| |exact body_conversion].
     - exact(typing_wf_sort wfΣ (unlift_TypUniv domain)).
     - exact(typing_wf_sort wfΣ codomain).
     - now apply cumul_Refl. }
   exact(conversion_retype wfΣ comparison typed).
 - pose proof(IHreduced1 _ typed) as first.
   pose proof((cumul_typing wfΣ _ _ _ _ _ first).2) as typed_next.
   eapply cumul_Trans; [exact(typing_closed_context typed)|exact first|now apply IHreduced2].
Qed.
Corollary nested_binder_reduction_typing Γ t u T :
 nested_binder_reduction Σ Γ t u -> typing Σ Γ t T -> typing Σ Γ u T.
Proof.
 intros reduces typed. exact((cumul_typing wfΣ _ _ _ _ _ (nested_binder_reduction_comparison _ _ _ reduces _ typed)).2).
Qed.
Lemma nested_binder_reduction_metadata Γ t u (reduced:nested_binder_reduction Σ Γ t u) :
 nested_reduction_metadata Σ.1 t -> nested_reduction_metadata Σ.1 u.
Proof.
 induction reduced; intro valid.
 - eapply nested_reduction_metadata_reduction; eassumption.
 - cbn in valid |- *. apply andb_and in valid as [domain body].
   apply andb_and; split; [now apply IHreduced1|now apply IHreduced2].
 - cbn in valid |- *. apply andb_and in valid as [domain body].
   apply andb_and; split; [now apply IHreduced1|now apply IHreduced2].
 - apply IHreduced2. now apply IHreduced1.
Qed.
End Typed.
