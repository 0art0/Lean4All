(* Distributed under the terms of the MIT license. *)
(** Abstraction preserves full application when a fresh symbolic head receives
    the original arity minus the removed uniform prefix. Actual parameter
    instantiation preserves this invariant without typing the symbolic head. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICNestedPositivity.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySaturation PCUICNestedPositivitySaturationReduction TemplateNestedPositivityAbstractionReflection.
Local Open Scope type_scope.
Section Saturation.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (signature:nested_head_signature) (models:nested_signature_models Σ signature)
 (owner marker:inductive) (u:Instance.t) (nrec arity:nat)
 (original:signature owner None=Some arity) (fresh:signature marker None=None).
Let target := nested_signature_add signature marker (arity-nrec).
Lemma nested_abstraction_head_saturated parameters Γ source result :
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source result ->
 nested_head_saturated signature source -> nested_head_saturated target result.
Proof.
 revert parameters Γ source result. fix transport 5. intros parameters Γ source result abstraction saturated.
 destruct abstraction as [parameters Γ t absent
 |parameters Γ args uniform absent
 |parameters Γ ind inst args args' different children
 |parameters Γ na sA sB A A' B B' domain body
 |parameters Γ na sA sB A A' B b b' domain body
 |parameters Γ t t' result reduces rest
 |parameters Γ s s' A A' rest].
 - eapply nested_head_saturated_extension; [apply nested_signature_add_extends; exact fresh|exact saturated].
 - cbn in saturated |- *. apply andb_and in saturated as [count arguments]. apply andb_and; split.
   + unfold nested_head_count,target. rewrite nested_signature_added. unfold nested_head_count in count. rewrite original in count.
     apply Nat.eqb_eq in count. now rewrite length_skipn,count,Nat.eqb_refl.
   + apply forallb_skipn. apply All_forallb. eapply All_impl; [now apply forallb_All|].
     intros t valid. eapply nested_head_saturated_extension; [apply nested_signature_add_extends;exact fresh|exact valid].
 - cbn in saturated |- *. apply andb_and in saturated as [head arguments]. apply andb_and; split.
   + rewrite <- (All2_length children). eapply nested_head_count_extension; [apply nested_signature_add_extends; exact fresh|exact head].
   + apply forallb_All in arguments. clear head. revert args args' children arguments. fix fields 3.
     intros args args' children arguments. destruct children as [|a b args args' child children]; cbn; [reflexivity|].
     destruct (nested_all_uncons arguments) as [valid remaining]. apply andb_and; split.
     * eapply transport; eassumption.
     * eapply fields; eassumption.
 - cbn in saturated |- *. apply andb_and in saturated as [domain_valid body_valid]. apply andb_and; split; eapply transport; eassumption.
 - cbn in saturated |- *. apply andb_and in saturated as [domain_valid body_valid]. apply andb_and; split; eapply transport; eassumption.
 - eapply transport; [exact rest|]. eapply nested_head_saturated_reduction; [exact wfΣ|exact models|exact reduces|exact saturated].
 - cbn in saturated |- *. eapply transport; eassumption.
Qed.
Lemma nested_abstraction_instance_saturated parameters Γ source result inst actual :
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source result ->
 nested_head_saturated signature source -> forallb (nested_head_saturated signature) actual ->
 nested_head_saturated target (nested_constructor_instance inst actual result).
Proof.
 intros abstraction source_valid arguments. unfold nested_constructor_instance.
 apply nested_head_saturated_subst.
 - rewrite nested_head_saturated_instance. eapply nested_abstraction_head_saturated; eassumption.
 - rewrite forallb_rev. apply All_forallb. eapply All_impl; [now apply forallb_All|].
   intros t valid. eapply nested_head_saturated_extension; [apply nested_signature_add_extends;exact fresh|exact valid].
Qed.
End Saturation.
