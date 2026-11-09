(* Distributed under the terms of the MIT license. *)
(** A copied box field is closed relative to the original owner but contains an
    ancestor's symbolic arity. Translation exposes that ancestor's captures.
    These are syntax/expansion fixtures, not generated-declaration typing claims. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSigmaCalculus PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedMutualDeclarations NestedMutualDeclarationsTests
 NestedMutualSyntaxTests NestedCapturePruning NestedCapturePruningTests NestedPositivityExpansion
 NestedExpansionNumbering NestedGenericPositivity NestedGenericExpansion NestedGenericCopyCaptures
 NestedHeadTranslation NestedHeadCaptureSupport NestedGenericHeadCaptures NestedCaptureZeta.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Definition ngh_parent := mkInd (MPfile [],"ancestor") 0.
Definition ngh_self := mkInd (MPfile [],"current") 0.
Definition ngh_target := mkInd (MPfile [],"translated") 1.
Definition ngh_parent_target := mkInd (MPfile [],"translated") 0.
Definition ngh_type := tInd ngh_parent [] [].
Definition ngh_abstracted := tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd ngh_self [] []).
Definition ngh_child := nnc_field nm_name Sort.type0 Sort.type0 (nnf_closed ngh_type) (nnc_result []).
Definition ngh_copy := {| nncopy_ind := mkInd nm_target 0; nncopy_instance := [];
 nncopy_arguments := [ngh_type]; nncopy_marker := ngh_self; nncopy_constructors := [ngh_child] |}.
Definition ngh_body := nested_declaration_body nm_target [] 1 [nmd_parameter] 0 nmd_parameter_view.
Definition ngh_env := (mk_global_env ContextSet.empty [(nm_target,InductiveDecl nmd_parameter_block)]
 Retroknowledge.empty, Monomorphic_ctx).
Definition ngh_external : nested_head_bindings := [((ngh_parent,[]),
 {| nht_inductive := ngh_parent_target; nht_instance := []; nht_prefix := [tRel 1] |})].
Section Copy.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition ngh_origin : generic_copy_origin ngh_env nm_source nmd_rose ngh_copy.
Proof.
 refine (@Build_generic_copy_origin ngh_env nm_source nmd_rose ngh_copy cp_context [(ngh_parent,[])]
   _ _ _ nmd_parameter_block ngh_body 1 _ _ _ _ _ _ _ _ _).
 - repeat constructor.
 - reflexivity.
 - reflexivity.
 - split; [now left|reflexivity].
 - reflexivity.
 - reflexivity.
 - cbn. lia.
 - cbn. lia.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - constructor; [|constructor]. exists ngh_abstracted. split.
   + split; [reflexivity|].
     change (abstract_nested_constructor ngh_env (mkInd nm_target 0) ngh_self [] 1 [tRel 0]
       [nested_binder_decl nmd_parameter]
       (tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd (mkInd nm_target 0) [] [tRel 1])) ngh_abstracted).
     apply anc_product; [apply anc_closed; reflexivity|].
     apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]).
   + rw (nested_generic_constructor_instance_all [] (nncopy_arguments ngh_copy)
       nmd_parameter_block ngh_body ngh_abstracted ltac:(reflexivity)).
     unfold nested_constructor_instance. rw (closedu_subst_instance [] ngh_abstracted eq_refl).
     change (generic_container_expansion ngh_env nm_source nmd_rose
       [(ngh_self,[]);(ngh_parent,[])] cp_context ngh_self []
       (tProd nm_name Sort.type0 Sort.type0 ngh_type (tInd ngh_self [] []))
       (nec_field nm_name Sort.type0 Sort.type0 (nef_closed ngh_type) (nec_result []))).
     apply gce_field; [apply gfe_closed; reflexivity|apply gce_result; constructor].
Defined.
Definition ngh_plan := generic_head_capture_total ngh_env nm_source nmd_rose ngh_copy ngh_origin
 ngh_target [] ngh_external (fun _ => false) eq_refl.
Example ngh_hidden_capture_required :
 capture_prune cp_context (generic_head_capture_roots ngh_env nm_source nmd_rose ngh_copy ngh_origin ngh_external)
   (fun _ => false) = Some [false;true;false].
Proof. reflexivity. Qed.
Example ngh_old_roots_drop_hidden_capture :
 capture_prune cp_context [ngh_type] (fun _ => false) = Some [false;false;false].
Proof. reflexivity. Qed.
Example ngh_compiled_constructor :
 nested_captured_head_translation [false;true;false]
   (generic_copy_head_bindings ngh_copy ngh_target [] [false;true;false] ngh_external)
   (generic_head_copy_instance ngh_env nm_source nmd_rose ngh_copy ngh_origin ngh_abstracted) =
 tProd nm_name Sort.type0 Sort.type0 (tInd ngh_parent_target [] [tRel 0]) (tInd ngh_target [] [tRel 1]).
Proof.
 unfold generic_head_copy_instance.
 rw (nested_generic_constructor_instance_all [] (nncopy_arguments ngh_copy)
   nmd_parameter_block ngh_body ngh_abstracted ltac:(reflexivity)).
 unfold nested_constructor_instance. rw (closedu_subst_instance [] ngh_abstracted eq_refl).
 reflexivity.
Qed.
Example ngh_self_prefix_does_not_pin_unused_variables :
 nested_capture_arguments [false;true;false] = [tRel 1].
Proof. reflexivity. Qed.
Example ngh_capture_argument_order : nested_capture_arguments [true;false;true] = [tRel 2;tRel 0].
Proof. reflexivity. Qed.
Example ngh_compressed_argument_order :
 map (capture_term [true;false;true]) (nested_capture_arguments [true;false;true]) = [tRel 1;tRel 0].
Proof. reflexivity. Qed.
(** The literal and model-facing plans coexist. Both preserve the ancestor
    prefix that really uses local variable 1. *)
Example ngh_model_capture_preserves_ancestor :
 ctp_mask _ _ _ (ghcp_representatives _ _ _ _ _ _ _ _ _ ngh_plan) = [false;true;false].
Proof. reflexivity. Qed.

Definition ngh_dead_parameter :=
 tLetIn nm_name Sort.type0 (tRel 0) ngh_type ngh_type (tSort Sort.type0).
Definition ngh_dead_child := nnc_field nm_name Sort.type0 Sort.type0
 (nnf_closed ngh_dead_parameter) (nnc_result []).
Definition ngh_dead_copy := {| nncopy_ind := mkInd nm_target 0; nncopy_instance := [];
 nncopy_arguments := [ngh_dead_parameter]; nncopy_marker := ngh_self;
 nncopy_constructors := [ngh_dead_child] |}.
Definition ngh_dead_origin : generic_copy_origin ngh_env nm_source nmd_rose ngh_dead_copy.
Proof.
 refine (@Build_generic_copy_origin ngh_env nm_source nmd_rose ngh_dead_copy cp_context [(ngh_parent,[])]
   _ _ _ nmd_parameter_block ngh_body 1 _ _ _ _ _ _ _ _ _).
 - repeat constructor.
 - reflexivity.
 - reflexivity.
 - split; [now left|reflexivity].
 - reflexivity.
 - reflexivity.
 - cbn. lia.
 - cbn. lia.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - constructor; [|constructor]. exists ngh_abstracted. split.
   + split; [reflexivity|].
     change (abstract_nested_constructor ngh_env (mkInd nm_target 0) ngh_self [] 1 [tRel 0]
       [nested_binder_decl nmd_parameter]
       (tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd (mkInd nm_target 0) [] [tRel 1])) ngh_abstracted).
     apply anc_product; [apply anc_closed; reflexivity|].
     apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]).
   + rw (nested_generic_constructor_instance_all [] (nncopy_arguments ngh_dead_copy)
       nmd_parameter_block ngh_body ngh_abstracted ltac:(reflexivity)).
     unfold nested_constructor_instance. rw (closedu_subst_instance [] ngh_abstracted eq_refl).
     change (generic_container_expansion ngh_env nm_source nmd_rose
       [(ngh_self,[]);(ngh_parent,[])] cp_context ngh_self []
       (tProd nm_name Sort.type0 Sort.type0 ngh_dead_parameter (tInd ngh_self [] []))
       (nec_field nm_name Sort.type0 Sort.type0 (nef_closed ngh_dead_parameter) (nec_result []))).
     apply gce_field; [apply gfe_closed; reflexivity|apply gce_result; constructor].
Defined.
Definition ngh_dead_plan := generic_head_capture_total ngh_env nm_source nmd_rose
 ngh_dead_copy ngh_dead_origin ngh_target [] ngh_external (fun _ => false) eq_refl.
Example ngh_dead_literal_capture :
 ghcp_mask _ _ _ _ _ _ _ _ _ ngh_dead_plan = [true;true;false].
Proof. reflexivity. Qed.
Example ngh_dead_representative_drops_only_dead_local :
 ctp_mask _ _ _ (ghcp_representatives _ _ _ _ _ _ _ _ _ ngh_dead_plan) = [false;true;false].
Proof. reflexivity. Qed.

Example ngh_dead_representative_constructor_scope :
 nested_head_capture_certificate [false;true;false] cp_context
   (generic_copy_head_bindings ngh_dead_copy ngh_target [] [false;true;false]
      (capture_type_head_bindings ngh_external))
   (generic_head_copy_instance ngh_env nm_source nmd_rose ngh_copy ngh_origin ngh_abstracted).
Proof.
 exact (generic_representative_instance_capture_correct ngh_env nm_source nmd_rose
   ngh_dead_copy ngh_dead_origin ngh_target [] ngh_external (fun _ => false)
   ngh_dead_plan ngh_abstracted eq_refl).
Qed.
Example ngh_dead_representative_constructor :
 nested_captured_head_translation [false;true;false]
   (generic_copy_head_bindings ngh_dead_copy ngh_target [] [false;true;false]
      (capture_type_head_bindings ngh_external))
   (nested_generic_constructor_instance [] 1 (capture_type_roots ngh_dead_copy.(nncopy_arguments))
      nmd_parameter_block ngh_body ngh_abstracted) =
 tProd nm_name Sort.type0 Sort.type0 (tInd ngh_parent_target [] [tRel 0])
   (tInd ngh_target [] [tRel 1]).
Proof. exact ngh_compiled_constructor. Qed.
End Copy.
