(* Distributed under the terms of the MIT license. *)
(** The closed rule can hide a positive auxiliary call, but also a negative
    occurrence. Refinement exposes only justified positive spines. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedPositivityExpansion NestedGenericExpansion
 NestedGenericPositivity NestedGenericActiveRefinement NestedExpansionNumbering NestedGenericMaterialReduction.
Set Default Goal Selector "!".
Definition active_test_name x : kername := (MPfile ["ActiveRefinement"],x).
Definition active_test_owner := active_test_name "Tree".
Definition active_test_marker := mkInd (active_test_name "ListCopy") 0.
Definition active_test_head := tInd active_test_marker [] [].
Definition active_test_heads : list nesting_head := [(active_test_marker,[])].
Definition active_test_binder : aname := {|binder_name := nAnon; binder_relevance := Relevant|}.
Definition active_test_positive := tProd active_test_binder Sort.type0 Sort.type0 (tRel 0) active_test_head.
Definition active_test_negative := tProd active_test_binder Sort.type0 Sort.type0 active_test_head (tRel 0).
Definition active_test_closed_constructor := nec_field active_test_binder Sort.type0 Sort.type0
 (nef_closed active_test_head) (nec_result []).
Example active_call_recovered : refine_active_closed active_test_heads active_test_head =
 nef_active active_test_marker [] [].
Proof. reflexivity. Qed.
Example positive_spine_recovered : refine_active_closed active_test_heads active_test_positive =
 nef_product active_test_binder Sort.type0 Sort.type0 (tRel 0) (nef_active active_test_marker [] []).
Proof. reflexivity. Qed.
Example negative_spine_not_promoted : refine_active_closed active_test_heads active_test_negative =
 nef_closed active_test_negative.
Proof. reflexivity. Qed.
Example no_new_copy : nested_constructor_copy_count
 (refine_active_constructor active_test_heads active_test_closed_constructor) = 0.
Proof. reflexivity. Qed.
Example recursive_link_recovered :
 match nested_number_constructor (refine_active_constructor active_test_heads active_test_closed_constructor)
   [((active_test_marker,[]),3)] 9 with
 | Some (numbered;_) => nested_numbered_constructor_references numbered
 | None => [] end = [((active_test_marker,[]),3)].
Proof. reflexivity. Qed.
Example unrefined_link_hidden :
 match nested_number_constructor active_test_closed_constructor [((active_test_marker,[]),3)] 9 with
 | Some (numbered;_) => nested_numbered_constructor_references numbered
 | None => [] end = [].
Proof. reflexivity. Qed.
Example lexical_nearest_binding :
 match nested_number_constructor (refine_active_constructor active_test_heads active_test_closed_constructor)
   [((active_test_marker,[]),7);((active_test_marker,[]),3)] 9 with
 | Some (numbered;_) => nested_numbered_constructor_references numbered
 | None => [] end = [((active_test_marker,[]),7)].
Proof. reflexivity. Qed.
Section Certificates.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (md : mutual_inductive_body).
Example original_closed_call : generic_field_expansion Σ active_test_owner md active_test_heads []
 active_test_head (nef_closed active_test_head).
Proof. apply gfe_closed. reflexivity. Qed.
Example refined_call_certified : generic_field_expansion Σ active_test_owner md active_test_heads []
 active_test_head (nef_active active_test_marker [] []).
Proof. exact (generic_refine_active_field _ _ _ _ _ _ _ _ original_closed_call). Qed.
Example negative_is_also_owner_closed : generic_field_expansion Σ active_test_owner md active_test_heads
 [vass active_test_binder Sort.type0 (tSort Sort.type0)] active_test_negative (nef_closed active_test_negative).
Proof. apply gfe_closed. reflexivity. Qed.
End Certificates.

(** A positive ancestor occurrence can be hidden below a retained container.
    Recovering only direct active calls and product spines cannot expose it. *)
Definition active_test_box := mkInd (active_test_name "Box") 0.
Definition active_test_nested := tInd active_test_box [] [active_test_head].
Example nested_active_stays_closed : refine_active_closed active_test_heads active_test_nested =
 nef_closed active_test_nested.
Proof. reflexivity. Qed.
Section NestedCertificate.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (md : mutual_inductive_body).
Example nested_active_owner_closed : generic_field_expansion Σ active_test_owner md active_test_heads []
 active_test_nested (nef_closed active_test_nested).
Proof. apply gfe_closed. reflexivity. Qed.
End NestedCertificate.

Definition active_test_rose := mkInd (active_test_name "Rose") 0.
Definition active_test_rose_node :=
 tProd active_test_binder Sort.type0 Sort.type0
   (tInd active_test_box [] [tInd active_test_rose [] [tRel 0]])
   (tInd active_test_rose [] [tRel 1]).
Definition active_test_rose_node_abstracted :=
 tProd active_test_binder Sort.type0 Sort.type0 active_test_nested active_test_head.
Section NestedSourceAbstraction.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).
Example nested_rose_source_abstraction :
 abstract_nested_constructor Σ active_test_rose active_test_marker [] 1 [tRel 0]
   [vass active_test_binder (Sort.super Sort.type0) (tSort Sort.type0)]
   active_test_rose_node active_test_rose_node_abstracted.
Proof.
 apply anc_product.
 - apply anc_inductive; [discriminate|].
   constructor; [apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl])|constructor].
 - apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]).
Qed.
End NestedSourceAbstraction.
Section NestedSourceExpansion.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (md : mutual_inductive_body).
Example nested_rose_abstracted_expansion :
 generic_container_expansion Σ active_test_owner md active_test_heads [] active_test_marker []
 active_test_rose_node_abstracted
 (nec_field active_test_binder Sort.type0 Sort.type0 (nef_closed active_test_nested) (nec_result [])).
Proof.
 apply gce_field; [apply gfe_closed; reflexivity|apply gce_result; constructor].
Qed.
End NestedSourceExpansion.
