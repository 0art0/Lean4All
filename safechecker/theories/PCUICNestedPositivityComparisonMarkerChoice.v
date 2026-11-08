(* Distributed under the terms of the MIT license. *)
(** A constructor-field certificate built with one fresh marker can be reused
    with any other admissible marker. Neither marker needs a typing declaration. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICClosed.
From MetaRocq.SafeChecker Require Import PCUICPositivitySkeleton
 PCUICNestedPositivityRenaming PCUICNestedPositivityMarkerConditions PCUICNestedPositivityMarkerTransport
 PCUICNestedPositivityAbstractionRenaming PCUICNestedPositivityAbstractionAnnotations
 PCUICNestedPositivityAnnotations PCUICNestedPositivityComparisonAnnotations
 PCUICNestedPositivityComparisonAbstractionMarkers PCUICNestedPositivityComparisonInvariants
 PCUICNestedPositivityComparisonMarkerTransport TemplateNestedPositivityInstantiation TemplateNestedPositivityAbstractionReflection.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section MarkerChoice.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) (cmp:global_env_ext->context->conv_pb->term->term->term->Type) (kn : kername) (md : mutual_inductive_body)
 (left right : kername)
 (left_missing : lookup_env Σ left = None) (right_missing : lookup_env Σ right = None)
 (left_current : left <> kn) (right_current : right <> kn).
Let f := nested_swap_name left right.
Let map_head (h:nesting_head) : nesting_head := (nested_map_inductive f h.1,h.2).
Lemma nested_choice_current_fixed : f kn = kn.
Proof. apply nested_swap_name_fixed; congruence. Qed.
Lemma nested_choice_heads_fixed heads :
 All (fun h:nesting_head => Box (left <> h.1.(inductive_mind))) heads ->
 All (fun h:nesting_head => Box (right <> h.1.(inductive_mind))) heads ->
 map map_head heads = heads.
Proof.
 intros hl hr. induction hl as [|[ind u] heads [first] rest ih]; [reflexivity|].
 destruct (nested_all_uncons hr) as [[next] tail]. cbn in *.
 change (map_head (ind,u)::map map_head heads = (ind,u)::heads).
 rewrite (ih tail). unfold map_head, nested_map_inductive; cbn.
 destruct ind as [name idx]; cbn in *. f_equal. f_equal. f_equal.
 apply nested_swap_name_fixed; congruence.
Qed.
Lemma nested_choice_arguments_fixed args :
 All (fun occurrence_term => Box (no_ind_occ left occurrence_term)) args -> All (fun occurrence_term => Box (no_ind_occ right occurrence_term)) args ->
 map annotation_skeleton (map (nested_map_names f) args) = map annotation_skeleton args.
Proof.
 intros hl hr. induction hl as [|a args [first] rest ih]; [reflexivity|].
 destruct (nested_all_uncons hr) as [[next] tail]. cbn. rewrite (ih tail).
 f_equal. exact (nested_swap_fresh_skeleton left right a first next).
Qed.

Lemma nested_choice_arguments_erasure args :
 All (fun occurrence_term => Box (no_ind_occ left occurrence_term)) args -> All (fun occurrence_term => Box (no_ind_occ right occurrence_term)) args ->
 All2 lift_erasure (map (nested_map_names f) args) args.
Proof.
 intros hl hr. induction hl as [|a args [first] rest ih]; [constructor|].
 destruct (nested_all_uncons hr) as [[next] tail]. cbn. constructor.
 - exact (nested_swap_fresh_erasure left right a first next).
 - exact (ih tail).
Qed.

Theorem comparison_fresh_constructor_field_choice
 heads Γ owner source_universes original_u nrec variables source_context source u actual abstracted :
 owner.(inductive_mind) <> left -> owner.(inductive_mind) <> right ->
 All (fun h:nesting_head => Box (left <> h.1.(inductive_mind))) heads ->
 All (fun h:nesting_head => Box (right <> h.1.(inductive_mind))) heads ->
 no_ind_occ left source -> no_ind_occ right source ->
 All (fun occurrence_term => Box (no_ind_occ left occurrence_term)) actual -> All (fun occurrence_term => Box (no_ind_occ right occurrence_term)) actual ->
 closedn #|actual| source -> forallb (closedn #|Γ|) actual ->
 comparison_abstract_nested_constructor cmp (Σ.1,source_universes) owner (mkInd left 0) original_u nrec
   (map tRel variables) source_context source abstracted ->
 comparison_positive_container cmp Σ kn md ((mkInd left 0,u)::heads) Γ (mkInd left 0) u
   (nested_constructor_instance u actual abstracted) ->
 ∑ result, comparison_abstract_nested_constructor cmp (Σ.1,source_universes) owner (mkInd right 0) original_u nrec
   (map tRel variables) source_context source result *
 comparison_positive_container cmp Σ kn md ((mkInd right 0,u)::heads) Γ (mkInd right 0) u
   (nested_constructor_instance u actual result).
Proof.
 intros owner_left owner_right heads_left heads_right source_left source_right actual_left actual_right
   source_closed actual_closed abstracts positive.
 assert (owner_fixed : f owner.(inductive_mind) = owner.(inductive_mind)).
 { apply nested_swap_name_fixed; assumption. }
 assert (marker : nested_map_inductive f (mkInd left 0) = mkInd right 0).
 { unfold nested_map_inductive; cbn. f_equal. apply nested_swap_name_left. }
 destruct(comparison_abstraction_swap (Σ:=(Σ.1,source_universes))
   wfΣ left right left_missing right_missing cmp owner (mkInd left 0) original_u nrec
   _ _ _ _ abstracts source_left source_right)as [final [abstract_final same_final]].
 change (comparison_abstract_nested_constructor cmp (Σ.1,source_universes) owner
   (nested_map_inductive f (mkInd left 0)) original_u nrec (map tRel variables) source_context source final)
   in abstract_final.
 rewrite marker in abstract_final.
 exists final; split; [exact abstract_final|].
 assert (instance_closed : closedn #|Γ| (nested_constructor_instance u actual abstracted)).
 { eapply nested_comparison_constructor_instance_closed; eassumption. }
 pose proof (comparison_positive_container_swap wfΣ left right left_missing right_missing cmp kn md nested_choice_current_fixed
   _ _ _ _ _ positive instance_closed Γ eq_refl) as swapped.
 change (comparison_positive_container cmp Σ kn md
    ((nested_map_inductive f (mkInd left 0),u)::map map_head heads) Γ (nested_map_inductive f (mkInd left 0)) u
    (nested_map_names f (nested_constructor_instance u actual abstracted))) in swapped.
 rewrite marker, (nested_choice_heads_fixed heads heads_left heads_right) in swapped.
 eapply comparison_positive_container_annotation_transport; [exact swapped| |].
 - apply nested_map_instance_erasure.
   + exact (nested_choice_arguments_erasure actual actual_left actual_right).
   + exact same_final.
 - eapply nested_comparison_constructor_instance_closed; eassumption.
Qed.
End MarkerChoice.
