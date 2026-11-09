(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedCapturePruning NestedCapturePruningTests
 NestedCaptureMinimalityTests NestedCaptureIndependenceTests NestedCaptureNonrecursive
 NestedMutualDeclarations NestedCaptureBinders.
Set Default Goal Selector "!".
Definition ncb_target := (MPfile [], "capture_target").
Example ncb_binders : nested_capture_binders [false;true] nci_context =
 [nested_context_binder cp_type].
Proof. reflexivity. Qed.
Example ncb_context :
 nested_binders_context (nested_capture_binders [false;true] nci_context) = [cp_type].
Proof. reflexivity. Qed.
Example ncb_valid : nested_binders_valid ncm_owner ncb_target []
 (nested_capture_binders [false;true] nci_context).
Proof.
 destruct (nested_capture_binders_checked ncm_owner ncb_target nci_context nci_arguments
  (fun _ => false) [false;true] nci_capture nci_assumptions nci_nonrecursive) as [_ valid].
 - repeat constructor.
 - exact valid.
Qed.
Example ncb_names_sorts_types :
 map (fun b => (b.(nb_name),b.(nb_sort),b.(nb_type)))
  (nested_capture_binders [false;true] nci_context) =
 [(cp_name,Sort.super Sort.type0,tSort Sort.type0)].
Proof. reflexivity. Qed.
