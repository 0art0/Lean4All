(* Distributed under the terms of the MIT license. *)
(** Scope/expansion regressions: an opening inside a function field inherits
    its parent's computed captures, shifted past the function argument. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedMutualDeclarations NestedMutualDeclarationsTests
 NestedMutualSyntaxTests NestedCapturePruningTests NestedPositivityExpansion NestedExpansionNumbering
 NestedGenericPositivity NestedGenericExpansion NestedGenericMaterialReduction NestedGenericHeadCaptures NestedGenericHeadCapturesTests
 NestedHeadTranslation NestedHeadCaptureSupport NestedLexicalHeadBindings NestedGenericLexicalCaptures.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Definition ngl_sort := subst_instance_sort [] Sort.type0.
Definition ngl_inner := nef_open (mkInd nm_target 0) [] [tRel 2] ngh_self
 [nec_field nm_name ngl_sort ngl_sort (nef_closed (tRel 2)) (nec_result [])].
Definition ngl_function := tProd nm_name Sort.type0 Sort.type0 (tRel 1)
 (tInd (mkInd nm_target 0) [] [tRel 2]).
Definition ngl_tree := nef_open (mkInd nm_target 0) [] [ngl_function] ngh_parent
 [nec_field nm_name ngl_sort ngl_sort
   (nef_product nm_name Sort.type0 Sort.type0 (tRel 1) ngl_inner) (nec_result [])].
Definition ngl_numbered := nnf_open (mkInd nm_target 0) [] [ngl_function] ngh_parent 7
 [nnc_field nm_name ngl_sort ngl_sort
   (nnf_product nm_name Sort.type0 Sort.type0 (tRel 1)
     (nnf_open (mkInd nm_target 0) [] [tRel 2] ngh_self 8
       [nnc_field nm_name ngl_sort ngl_sort (nnf_closed (tRel 2)) (nnc_result [])]))
   (nnc_result [])].
Definition ngl_numbering : nested_field_numbering [] 7 ngl_tree ngl_numbered.
Proof. repeat constructor. Defined.
Section Expansion.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition ngl_box_open Γ heads marker actual child :
 marker.(inductive_ind) = 0 ->
 closedn #|Γ| actual -> lookup_env ngh_env.1 marker.(inductive_mind) = None ->
 marker.(inductive_mind) <> nm_source ->
 All (fun h => marker.(inductive_mind) <> h.1.(inductive_mind)) heads ->
 no_ind_occ marker.(inductive_mind) actual ->
 generic_container_expansion ngh_env nm_source nmd_rose ((marker,[])::heads) Γ marker []
   (tProd nm_name ngl_sort ngl_sort (lift0 0 actual) (tInd marker [] [])) child ->
 generic_field_expansion ngh_env nm_source nmd_rose heads Γ (tInd (mkInd nm_target 0) [] [actual])
   (nef_open (mkInd nm_target 0) [] [actual] marker [child]).
Proof.
 intros marker_zero scope missing foreign fresh absent expanded.
 eapply gfe_open with (container := nmd_parameter_block) (body := ngh_body) (nrec := 1).
 - split; [now left|reflexivity].
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - discriminate.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - constructor.
 - cbn. now rw scope.
 - exact missing.
 - exact foreign.
 - exact fresh.
 - constructor; [exact absent|constructor].
 - constructor; [|constructor].
   exists (tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd marker [] [])). split.
   + apply anc_product; [apply anc_closed; reflexivity|].
     apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]).
   + exact expanded.
 - exact marker_zero.
Defined.
Definition ngl_expansion : generic_field_expansion ngh_env nm_source nmd_rose [] cp_context
 (tInd (mkInd nm_target 0) [] [ngl_function]) ngl_tree.
Proof.
 apply ngl_box_open; try reflexivity; try discriminate; [constructor|].
 apply gce_field; [|apply gce_result; constructor].
 apply gfe_product; [reflexivity|].
 apply ngl_box_open; try reflexivity; try discriminate.
 - constructor; [discriminate|constructor].
 - apply gce_field; [apply gfe_closed; reflexivity|apply gce_result; constructor].
Defined.
(** The nested expansion retains the generic positivity of its source. *)
Lemma ngl_expansion_positive : generic_positive_argument ngh_env nm_source nmd_rose [] cp_context
 (tInd (mkInd nm_target 0) [] [ngl_function]).
Proof. eapply generic_expansion_field_positive; exact ngl_expansion. Qed.
Lemma ngl_material_positive : generic_positive_argument ngh_env nm_source nmd_rose [] cp_context
 (material_field_term nm_source (abstract_ind_instance nmd_rose) ngl_tree).
Proof. eapply generic_material_field_positive; exact ngl_expansion. Qed.
Context {gcc : GuardCheckerCorrect} (wfenv : wf ngh_env.1).
Definition ngl_plans := generic_lexical_field ngh_env wfenv nm_source nm_target nmd_rose []
 (fun _ _ => false) [] cp_context _ ngl_tree ngl_expansion
 ltac:(repeat constructor) eq_refl eq_refl [] 7 ngl_numbered ngl_numbering
 (nested_original_head_bindings nm_source [] nm_target [] 2) eq_refl.
Fixpoint ngl_summary entries
 (plans : All (generic_lexical_copy_plan ngh_env nm_source nm_target nmd_rose [] (fun _ _ => false)) entries)
 : list (nat * list bool * list term).
Proof.
 destruct plans as [|entry rest [origin [external plan]] tail]; [exact []|].
 destruct plan as [mask computed certified].
 exact ((entry.1,mask,nested_head_capture_roots external)::ngl_summary _ tail).
Defined.
Example ngl_parent_then_child : ngl_summary _ ngl_plans =
 [(7,[false;true;false],[]);(8,[false;false;true;false],[tRel 2])].
Proof. reflexivity. Qed.
Definition ngl_sibling := nef_open (mkInd nm_target 0) [] [tRel 2] ngh_parent
 [nec_field nm_name ngl_sort ngl_sort (nef_closed (tRel 2)) (nec_result [])].
Definition ngl_constructor := nec_field nm_name Sort.type0 Sort.type0 ngl_tree
 (nec_field nm_name Sort.type0 Sort.type0 ngl_sibling (nec_result [])).
Definition ngl_constructor_type := tProd nm_name Sort.type0 Sort.type0
 (tInd (mkInd nm_target 0) [] [ngl_function])
 (tProd nm_name Sort.type0 Sort.type0 (tInd (mkInd nm_target 0) [] [tRel 2])
   (tInd (mkInd nm_source 0) [] [])).
Definition ngl_constructor_numbered := nnc_field nm_name Sort.type0 Sort.type0 ngl_numbered
 (nnc_field nm_name Sort.type0 Sort.type0
   (nnf_open (mkInd nm_target 0) [] [tRel 2] ngh_parent 9
     [nnc_field nm_name ngl_sort ngl_sort (nnf_closed (tRel 2)) (nnc_result [])])
   (nnc_result [])).
Definition ngl_constructor_numbering : nested_constructor_numbering [] 7 ngl_constructor ngl_constructor_numbered.
Proof. repeat constructor. Defined.
Definition ngl_constructor_expansion : generic_container_expansion ngh_env nm_source nmd_rose []
 cp_context (mkInd nm_source 0) [] ngl_constructor_type ngl_constructor.
Proof.
 apply gce_field; [exact ngl_expansion|]. apply gce_field; [|apply gce_result; constructor].
 apply ngl_box_open; try reflexivity; try discriminate; [constructor|].
 apply gce_field; [apply gfe_closed; reflexivity|apply gce_result; constructor].
Defined.
Lemma ngl_outer_material_positive :
 generic_positive_constructor ngh_env nm_source nmd_rose 0 cp_context
   (material_constructor_term nm_source (abstract_ind_instance nmd_rose)
      (mkInd nm_source 0) [] ngl_constructor).
Proof.
 eapply generic_material_outer_positive; try reflexivity.
 exact ngl_constructor_expansion.
Qed.

Definition ngl_constructor_plans := generic_lexical_constructor ngh_env wfenv nm_source nm_target nmd_rose []
 (fun _ _ => false) [] cp_context (mkInd nm_source 0) [] _ ngl_constructor ngl_constructor_expansion
 ltac:(repeat constructor) eq_refl eq_refl [] 7 ngl_constructor_numbered ngl_constructor_numbering
 (nested_original_head_bindings nm_source [] nm_target [] 2) eq_refl.
Example ngl_sibling_pops_reused_marker : ngl_summary _ ngl_constructor_plans =
 [(7,[false;true;false],[]);(8,[false;false;true;false],[tRel 2]);(9,[false;false;true;false],[])].
Proof. reflexivity. Qed.
Fixpoint ngl_binding_targets entries
 (plans : All (generic_lexical_copy_plan ngh_env nm_source nm_target nmd_rose [] (fun _ _ => false)) entries)
 : list (list inductive).
Proof.
 destruct plans as [|entry rest [origin [external plan]] tail]; [exact []|].
 exact (map (fun binding => binding.2.(nht_inductive)) external :: ngl_binding_targets _ tail).
Defined.
Example ngl_family_numbers_and_lexical_stack : ngl_binding_targets _ ngl_constructor_plans =
 [[mkInd nm_target 0;mkInd nm_target 1];
  [mkInd nm_target 9;mkInd nm_target 0;mkInd nm_target 1];
  [mkInd nm_target 0;mkInd nm_target 1]].
Proof. reflexivity. Qed.
End Expansion.
