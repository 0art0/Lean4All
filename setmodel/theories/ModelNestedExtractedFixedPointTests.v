(* Distributed under the terms of the MIT license. *)
(** Both nested Rose and directly recursive List reach the actual global
    lookup through the extracted predicate operator, retaining its bound. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelNestedExtractedFixedPoint
 NestedCompositionalOpening NestedRepeatedSpecializationTests NestedCompositionalOpeningTests
 NestedParameterViewsTests NestedPolynomialOpeningTests NestedSourceExtractionTests.
From Stdlib Require Import ssreflect.
Module ModelNestedExtractedFixedPointTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedExtractedFixedPoint.ModelNestedExtractedFixedPoint Z C.
Import L.
Set Default Goal Selector "!".
Definition rose_templates := [[nco_field nsr_parameter];[nco_field (nsr_apply nrs_box [] 1 nsr_self)]].
Definition rose_step := extracted_recursive_step nrs_rose_name nrs_rose_block nrs_rose_body rose_templates nrs_marker.
Definition rose_predicate := extracted_predicate_operator nrs_rose_name nrs_rose_block nrs_rose_body rose_templates nrs_marker.
Lemma rose_candidate_exact g R w j args x :
 blockΨ g nrs_rose_name nrs_rose_block R w j args x ↔ rose_step g R w j args x.
Proof.
 unfold rose_step. eapply extracted_recursive_step_exact with (recorded:=npvt_recorded); reflexivity.
Qed.
Lemma rose_global_extracted g (good : genv_ok g) u v args x :
 x ∈ ind_of g nrs_rose_name nrs_rose_block nrs_rose u v args ↔
 x ∈ bbnd nrs_rose_block (subst_instance_valuation u v) 0 ∧
 nested_lfp (rose_predicate (block_base g nrs_rose_name nrs_rose_block))
 (subst_instance_valuation u v,(0,(args,x))).
Proof.
 unfold rose_predicate. eapply extracted_predicate_global_lookup with (recorded:=npvt_recorded);
 try reflexivity; exact good.
Qed.
Definition list_predicate := extracted_predicate_operator npo_name npo_block npo_body [[];nse_list_fields] nrs_marker.
Lemma list_global_extracted g (good : genv_ok g) u v args x :
 x ∈ ind_of g npo_name npo_block npo_ind u v args ↔
 x ∈ bbnd npo_block (subst_instance_valuation u v) 0 ∧
 nested_lfp (list_predicate (block_base g npo_name npo_block))
 (subst_instance_valuation u v,(0,(args,x))).
Proof.
 unfold list_predicate. eapply extracted_predicate_global_lookup with (recorded:=fun _ => None);
 try reflexivity; exact good.
Qed.
Lemma rose_no_parameter g R w x : rose_step g R w 0 [] x -> FalseS.
Proof. exact (fun bad => bad). Qed.
Lemma rose_missing_body g R w args x : rose_step g R w 1 args x -> FalseS.
Proof. exact (fun bad => bad). Qed.
End ModelNestedExtractedFixedPointTests.
