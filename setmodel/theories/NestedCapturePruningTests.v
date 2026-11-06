(* Distributed under the terms of the MIT license. *)
(** Scope and dependency regressions, not typing claims for the raw fixtures. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedCapturePruning.
Definition cp_name := mkBindAnn nAnon Relevant.
Definition cp_type := vass cp_name (Sort.super Sort.type0) (tSort Sort.type0).
Definition cp_context := [vass cp_name Sort.type0 (tRel 0); cp_type; cp_type].

Example cp_retains_transitive_dependencies :
 capture_prune cp_context [tRel 0] (fun _ => false) = Some [true;true;false].
Proof. reflexivity. Qed.
Example cp_removes_unused_dependent_binder :
 capture_prune cp_context [tRel 1] (fun _ => false) = Some [false;true;false].
Proof. reflexivity. Qed.
Example cp_renumbers_capture : capture_term [false;true;false] (tRel 1) = tRel 0.
Proof. reflexivity. Qed.
Example cp_preserves_protected_parameter :
 capture_prune cp_context [tRel 1] (fun i => Nat.eqb i 2) = Some [false;true;true].
Proof. reflexivity. Qed.
Example cp_checks_definition_body :
 capture_prune [vdef cp_name (Sort.super Sort.type0) (tRel 0) (tSort Sort.type0); cp_type]
 [tRel 0] (fun _ => false) = Some [true;true].
Proof. reflexivity. Qed.
Example cp_checks_annotation_dependencies :
 capture_prune cp_context
 [tLambda cp_name (Sort.super Sort.type0) Sort.type0 (tSort Sort.type0) (tRel 2) (tRel 0)]
 (fun _ => false) = Some [false;true;false].
Proof. reflexivity. Qed.
Example cp_rejects_dangling_reference :
 capture_prune cp_context [tRel 3] (fun _ => false) = None.
Proof. reflexivity. Qed.
Definition cp_recursive_type := tInd (mkInd (MPfile [], "recursive_owner") 0) [] [].
Example cp_does_not_discard_required_recursive_capture :
 capture_prune [vass cp_name Sort.type0 cp_recursive_type] [tRel 0] (fun _ => false) = Some [true].
Proof. reflexivity. Qed.
