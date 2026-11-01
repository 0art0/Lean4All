(* Distributed under the terms of the MIT license. *)
(** A copied box field is closed relative to the original owner but contains an
    ancestor's symbolic arity. Translation exposes that ancestor's captures.
    These are syntax/expansion fixtures, not generated-declaration typing claims. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSigmaCalculus PCUICUnivSubst.
From MetaRocq.SetModel Require Import NestedMutualDeclarations NestedMutualDeclarationsTests
 NestedMutualSyntaxTests NestedCapturePruning NestedCapturePruningTests NestedPositivityExpansion
 NestedExpansionNumbering NestedGenericPositivity NestedGenericExpansion NestedGenericCopyCaptures
 NestedHeadTranslation NestedHeadCaptureSupport NestedGenericHeadCaptures.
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
     apply anc_recursive; repeat constructor.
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
End Copy.
