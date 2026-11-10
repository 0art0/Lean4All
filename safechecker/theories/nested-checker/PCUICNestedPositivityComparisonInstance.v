(* Distributed under the terms of the MIT license. *)
(** Instantiate comparison abstraction at a declared universe instance. The
    comparison witnesses stay at the declaration's abstract universes until
    the existing typed universe-substitution theorem transports them. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
 PCUICUnivSubst PCUICUnivSubstitutionTyp PCUICPositivityReduction.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax PCUICNestedPositivityTransport.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Instantiation.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ) name decl instance
 (found : lookup_env Σ.1 name = Some decl)
 (consistent : consistent_instance_ext Σ (universes_decl_of_decl decl) instance).
Let source_environment := (Σ.1, universes_decl_of_decl decl).
Lemma nested_comparison_nonproof_instance Γ t :
 nested_comparison_nonproof (convSpec0 typing) source_environment Γ t ->
 nested_comparison_nonproof (convSpec0 typing) Σ (subst_instance instance Γ)
   (subst_instance instance t).
Proof.
 intros [A [s [[term_type type_sort] nonproof]]].
 exists (subst_instance instance A), (subst_instance instance s). split.
 - split.
   + exact (convSpec0_subst_instance_decl Σ Γ  t t A name decl instance wfΣ found term_type consistent).
   + exact (convSpec0_subst_instance_decl Σ Γ  A A (tSort s) name decl instance wfΣ found type_sort consistent).
 - destruct nonproof as [nonproof]. constructor. destruct s; cbn in *; congruence.
Qed.
Theorem nested_comparison_abstraction_instance owner marker u nrec :
 forall parameters Γ source output,
 comparison_abstract_nested_constructor (convSpec0 typing) source_environment
   owner marker u nrec parameters Γ source output ->
 comparison_abstract_nested_constructor (convSpec0 typing) Σ owner marker
   (subst_instance instance u) nrec (map (subst_instance instance) parameters)
   (subst_instance instance Γ) (subst_instance instance source) (subst_instance instance output).
Proof.
 fix transform 5. intros parameters Γ source output abstraction.
 destruct abstraction as [parameters Γ t absent
 |parameters Γ args nonproof uniform absent
 |parameters Γ ind inst args outputs nonproof foreign fields
 |parameters Γ na sA sB A B A' B' nonproof domain body
 |parameters Γ na sA sB A B b A' b' nonproof domain body
 |parameters Γ source middle output nonproof reduction rest
 |parameters Γ s s' A A' nonproof inner |
 parameters Γ upT ups upf upf' nonproof inner].
 - apply canc_closed. now rw no_ind_occ_subst_instance.
 - cbn. rw -skipn_map. apply canc_recursive.
   + exact (nested_comparison_nonproof_instance _ _ nonproof).
   + rw firstn_map. apply All2_map. eapply All2_impl; [exact uniform|].
     intros a b [A compared]. exists (subst_instance instance A).
     eapply convSpec0_subst_instance_decl; eassumption.
   + apply All_map. eapply All_impl; [exact absent|]. intros a free.
     now rw no_ind_occ_subst_instance.
 - cbn. apply canc_inductive; [exact (nested_comparison_nonproof_instance _ _ nonproof)|exact foreign|].
   apply All2_map. clear nonproof. revert args outputs fields.
   fix traverse 3. intros args outputs fields.
   destruct fields as [|a b args outputs first rest]; constructor.
   + exact (transform parameters Γ a b first).
   + exact (traverse args outputs rest).
 - cbn. apply canc_product.
   + exact (nested_comparison_nonproof_instance _ _ nonproof).
   + exact (transform _ _ _ _ domain).
   + rw -nested_instance_lifted_parameters. exact (transform _ _ _ _ body).
 - cbn. apply canc_lambda.
   + exact (nested_comparison_nonproof_instance _ _ nonproof).
   + exact (transform _ _ _ _ domain).
   + rw -nested_instance_lifted_parameters. exact (transform _ _ _ _ body).
 - eapply canc_reduction.
   + exact (nested_comparison_nonproof_instance _ _ nonproof).
   + clear transform nonproof rest. destruct Σ as [base univs]. eapply positivity_reduction_context.
     exact (nested_positivity_reduction_universes base (universes_decl_of_decl decl) univs Γ _ _
       (nested_positivity_reduction_instance source_environment instance Γ source middle reduction)).
   + exact (transform _ _ _ _ rest).
 - cbn. apply canc_up.
   + exact (nested_comparison_nonproof_instance _ _ nonproof).
   + exact (transform _ _ _ _ inner).
 - cbn. apply canc_upA.
   + exact (nested_comparison_nonproof_instance _ _ nonproof).
   + exact (transform _ _ _ _ inner).
Qed.
End Instantiation.
