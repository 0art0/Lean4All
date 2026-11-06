(* Distributed under the terms of the MIT license. *)
(** Metadata/reconstruction regressions; none assumes generated typing. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedConstructorRecords NestedCompiledConclusion
 NestedNumberedCompilationTests NestedGenericHeadCapturesTests NestedGenericLexicalCapturesTests
 NestedMutualSyntaxTests NestedMutualDeclarationsTests NestedCapturePruningTests.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Definition ncr_stale_sort := tProd nm_name Sort.type0 Sort.type1 (tRel 0)
 (tInd (mkInd nm_target 0) [] [tRel 1]).
Example ncr_reannotation_is_explicit :
 option_map (fun c => (nrecord_body c).(cstr_type))
  (nested_record_constructor "box" [] Sort.type0 ncr_stale_sort) =
 Some (tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd (mkInd nm_target 0) [] [tRel 1])).
Proof. reflexivity. Qed.
Example ncr_canonical_unchanged :
 nested_spine_canonical Sort.type0
  (tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd (mkInd nm_target 0) [] [tRel 1])) =
  tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd (mkInd nm_target 0) [] [tRel 1]).
Proof. eapply (nested_spine_canonical_agrees (mkInd nm_target 0) [] []); [constructor; exact (nrs_result _ _ [] [tRel 1])|]. split; [reflexivity|exact I]. Qed.
Example ncr_nonconstructor_rejected : nested_record_constructor "box" [] Sort.type0 (tSort Sort.type0) = None.
Proof. reflexivity. Qed.
Example ncr_mismatched_constructor_names_rejected : nested_record_constructors [] Sort.type0 [] [ncr_stale_sort] = None.
Proof. reflexivity. Qed.
Section Emission.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} (wfenv : wf ngh_env.1).
Definition ncr_copies := nested_emit_recorded_forest ngh_env nm_source nm_target nmd_rose []
 (fun _ _ => false) [ngl_constructor_numbered] (nnc_plans wfenv).
Example ncr_emitted_metadata :
 option_map (map (fun copy => (copy.(nrecords_id),copy.(nrecords_erased_prefix),
   map (fun c => ((nrecord_body c).(cstr_name),(nrecord_body c).(cstr_arity),
     c.(nrecord_family).(inductive_ind),(nrecord_body c).(cstr_indices))) copy.(nrecords_constructors)))) ncr_copies =
 Some [(7,1,[("box",2,9,[tRel 1])]);(8,1,[("box",2,10,[tRel 1])]);(9,1,[("box",2,11,[tRel 1])])].
Proof. reflexivity. Qed.
Example ncr_emitted_contexts : option_map (map nrecords_captures) ncr_copies = Some [[cp_type];[cp_type];[cp_type]].
Proof. reflexivity. Qed.
Example ncr_protected_support_failure_retained :
 option_map (map nrecords_capture_supported)
 (nested_emit_recorded_forest ngh_env nm_source nm_target nmd_rose []
  (fun copy i => Nat.eqb copy 8 && Nat.eqb i 1) [ngl_constructor_numbered] (nnc_protected_plans wfenv)) = Some [false;true;true].
Proof. reflexivity. Qed.
End Emission.
