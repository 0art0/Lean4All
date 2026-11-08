(* Distributed under the terms of the MIT license. *)
(** Closedness, constructor shape and saturation for the shared typed
    abstraction specification. These structural proofs do not inspect the
    comparison evidence carried by uniform parameters. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICNestedPositivity PCUICClosed PCUICLiftSubst PCUICCaseInstantiation.
From MetaRocq.SafeChecker Require Import PCUICPositivitySkeleton PCUICNestedPositivitySaturation
 PCUICNestedPositivitySaturationReduction TemplateNestedPositivityAbstractionReflection
 TemplateNestedPositivityInstantiation
 PCUICNestedPositivityConstructorShape PCUICNestedPositivitySaturationAbstraction.
From Stdlib Require Import ssreflect ssrbool Lia.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Invariants.
Context(cmp:global_env_ext->context->conv_pb->term->term->term->Type).
Theorem nested_comparison_abstraction_closed Σ owner marker u nrec :
 forall parameters Γ source result,
 comparison_abstract_nested_constructor cmp Σ owner marker u nrec parameters Γ source result ->
 forall k, closedn k source -> closedn k result.
Proof.
 fix preserve 5. intros parameters Γ source result abstracted k ready.
 destruct abstracted as
   [parameters Γ t absent
   |parameters Γ args nonproof uniform absent
   |parameters Γ ind v args args' nonproof different children
   |parameters Γ na sa sb A B A' B' nonproof domain codomain
   |parameters Γ na sa sb A B b A' b' nonproof domain body
   |parameters Γ t reduct result nonproof reduces rest
   |parameters Γ s s' A A' nonproof inner]; cbn [closedn] in *.
 - exact ready.
 - now apply forallb_skipn.
 - clear nonproof. revert args args' children ready. fix fields 3.
   intros args args' children ready. destruct children as [|a a' args args' one rest].
   + reflexivity.
   + move/andP: ready => [head tail]. apply/andP. split.
     * exact (preserve _ _ _ _ one k head).
     * exact (fields _ _ rest tail).
 - move/andP: ready => [domain_closed codomain_closed]. apply/andP. split.
   + exact (preserve _ _ _ _ domain k domain_closed).
   + exact (preserve _ _ _ _ codomain (S k) codomain_closed).
 - move/andP: ready => [/andP [domain_closed cache_closed] body_closed].
   apply/andP. split; [apply/andP; split|].
   + exact (preserve _ _ _ _ domain k domain_closed).
   + exact cache_closed.
   + exact (preserve _ _ _ _ body (S k) body_closed).
 - apply (preserve _ _ _ _ rest k).
   exact (positivity_reduction_closed Σ Γ t reduct reduces k ready).
 - exact (preserve _ _ _ _ inner k ready).
Qed.

Theorem nested_comparison_constructor_instance_closed Σ owner marker v nrec parameters Γ source abstracted
 u actual k :
 comparison_abstract_nested_constructor cmp Σ owner marker v nrec parameters Γ source abstracted ->
 closedn #|actual| source -> forallb (closedn k) actual ->
 closedn k (nested_constructor_instance u actual abstracted).
Proof.
 intros abstracts source_closed actual_closed. unfold nested_constructor_instance.
 apply closedn_subst0.
 - now rw forallb_rev.
 - rw closedn_subst_instance List.length_rev.
   eapply closed_upwards.
   + exact (nested_comparison_abstraction_closed _ _ _ _ _ _ _ _ _ abstracts _ source_closed).
   + lia.
Qed.

Lemma nested_comparison_abstraction_telescope Σ owner marker u nrec parameters Γ source abstracted :
 comparison_abstract_nested_constructor cmp Σ owner marker u nrec parameters Γ source abstracted ->
 nested_constructor_telescope owner source -> nested_constructor_telescope marker abstracted.
Proof.
 intros checked. induction checked; intro shape.
 - pose proof (nested_constructor_telescope_occurrence _ _ shape) as occurs. congruence.
 - constructor.
 - inversion shape; subst. contradiction.
 - inversion shape; subst. constructor. now apply IHchecked2.
 - inversion shape.
 - apply IHchecked. eapply nested_constructor_telescope_reduction; eassumption.
 - inversion shape.
Qed.
Section Saturation.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (signature:nested_head_signature) (models:nested_signature_models Σ signature)
 (owner marker:inductive) (u:Instance.t) (nrec arity:nat)
 (original:signature owner None=Some arity) (fresh:signature marker None=None).
Let target := nested_signature_add signature marker (arity-nrec).
Lemma nested_comparison_head_saturated parameters Γ source result :
 comparison_abstract_nested_constructor cmp Σ owner marker u nrec parameters Γ source result ->
 nested_head_saturated signature source -> nested_head_saturated target result.
Proof.
 revert parameters Γ source result. fix transport 5. intros parameters Γ source result abstraction saturated.
 destruct abstraction as [parameters Γ t absent
 |parameters Γ args nonproof uniform absent
 |parameters Γ ind inst args args' nonproof different children
 |parameters Γ na sA sB A A' B B' nonproof domain body
 |parameters Γ na sA sB A A' B b b' nonproof domain body
 |parameters Γ t t' result nonproof reduces rest
 |parameters Γ s s' A A' nonproof inner].
 - eapply nested_head_saturated_extension; [apply nested_signature_add_extends; exact fresh|exact saturated].
 - cbn in saturated |- *. apply andb_and in saturated as [count arguments]. apply andb_and; split.
   + unfold nested_head_count,target. rw nested_signature_added. unfold nested_head_count in count. rw original in count.
     apply Nat.eqb_eq in count. now rw length_skipn count Nat.eqb_refl.
   + apply forallb_skipn. apply All_forallb. eapply All_impl; [now apply forallb_All|].
     intros t valid. eapply nested_head_saturated_extension; [apply nested_signature_add_extends;exact fresh|exact valid].
 - cbn in saturated |- *. apply andb_and in saturated as [head arguments]. apply andb_and; split.
   + rw -(All2_length children). eapply nested_head_count_extension; [apply nested_signature_add_extends; exact fresh|exact head].
   + apply forallb_All in arguments. clear head nonproof. revert args args' children arguments. fix fields 3.
     intros args args' children arguments. destruct children as [|a b args args' child children]; cbn; [reflexivity|].
     destruct (nested_all_uncons arguments) as [valid remaining]. apply andb_and; split.
     * eapply transport; eassumption.
     * eapply fields; eassumption.
 - cbn in saturated |- *. apply andb_and in saturated as [domain_valid body_valid]. apply andb_and; split; eapply transport; eassumption.
 - cbn in saturated |- *. apply andb_and in saturated as [domain_valid body_valid]. apply andb_and; split; eapply transport; eassumption.
 - eapply transport; [exact rest|]. eapply nested_head_saturated_reduction; [exact wfΣ|exact models|exact reduces|exact saturated].
 - cbn in saturated |- *. eapply transport; eassumption.
Qed.
Lemma nested_comparison_instance_saturated parameters Γ source result inst actual :
 comparison_abstract_nested_constructor cmp Σ owner marker u nrec parameters Γ source result ->
 nested_head_saturated signature source -> forallb (nested_head_saturated signature) actual ->
 nested_head_saturated target (nested_constructor_instance inst actual result).
Proof.
 intros abstraction source_valid arguments. unfold nested_constructor_instance.
 apply nested_head_saturated_subst.
 - rw nested_head_saturated_instance. eapply nested_comparison_head_saturated; eassumption.
 - rw forallb_rev. apply All_forallb. eapply All_impl; [now apply forallb_All|].
   intros t valid. eapply nested_head_saturated_extension; [apply nested_signature_add_extends;exact fresh|exact valid].
Qed.
End Saturation.
End Invariants.

From MetaRocq.SafeChecker Require Import PCUICNestedPositivityReductionMetadata.
Section ComparisonMetadata.
Context (cmp:global_env_ext -> context -> conv_pb -> term -> term -> term -> Type)
 {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}{Σ:global_env_ext}(wfΣ:wf Σ).
Fixpoint nested_comparison_abstraction_reduction_metadata owner marker u nrec parameters Γ source output
 (abstracted:comparison_abstract_nested_constructor cmp Σ owner marker u nrec parameters Γ source output){struct abstracted} :
 nested_reduction_metadata Σ.1 source -> nested_reduction_metadata Σ.1 output.
Proof.
 destruct abstracted as
 [parameters0 Γ0 source absent
 |parameters0 Γ0 args nonproof uniform absent
 |parameters0 Γ0 ind v args outputs nonproof other fields
 |parameters0 Γ0 na sa sb A B A' B' nonproof domain body
 |parameters0 Γ0 na sa sb A B b A' b' nonproof domain body
 |parameters0 Γ0 source next output nonproof reduces field
 |parameters0 Γ0 s s' A A' nonproof inner]; intro valid.
 - exact valid.
 - cbn in valid |- *. now apply forallb_skipn.
 - cbn in valid |- *. apply All_forallb. apply forallb_All in valid.
   clear nonproof. revert args outputs fields valid. fix traverse 3.
   intros args outputs fields valid. destruct fields as [|a b args outputs field rest].
   + constructor.
   + destruct(nested_all_uncons valid) as [valid_a valid_args]. constructor.
     * exact(nested_comparison_abstraction_reduction_metadata _ _ _ _ _ _ _ _ field valid_a).
     * exact(traverse _ _ rest valid_args).
 - cbn in valid |- *. apply andb_and in valid as [valid_A valid_B]. apply andb_and; split.
   + exact(nested_comparison_abstraction_reduction_metadata _ _ _ _ _ _ _ _ domain valid_A).
   + exact(nested_comparison_abstraction_reduction_metadata _ _ _ _ _ _ _ _ body valid_B).
 - cbn in valid |- *. apply andb_and in valid as [valid_A valid_b]. apply andb_and; split.
   + exact(nested_comparison_abstraction_reduction_metadata _ _ _ _ _ _ _ _ domain valid_A).
   + exact(nested_comparison_abstraction_reduction_metadata _ _ _ _ _ _ _ _ body valid_b).
 - apply(nested_comparison_abstraction_reduction_metadata _ _ _ _ _ _ _ _ field).
   eapply nested_reduction_metadata_reduction; eassumption.
 - cbn in valid |- *.
   exact(nested_comparison_abstraction_reduction_metadata _ _ _ _ _ _ _ _ inner valid).
Defined.
End ComparisonMetadata.
