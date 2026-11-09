(* Distributed under the terms of the MIT license. *)
(** Actual Rose constructor membership is identified with its extracted
    observations without a source-model or conversion-soundness premise. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelNestedSourceExtraction
 NestedCompositionalOpening NestedSourceExtraction NestedRepeatedSpecializationTests
 NestedCompositionalOpeningTests NestedParameterViewsTests.
From Stdlib Require Import ssreflect.
Module ModelNestedSourceExtractionTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedSourceExtraction.ModelNestedSourceExtraction Z C.
Import L.
Set Default Goal Selector "!".
Definition rose_templates := [[nco_field nsr_parameter];[nco_field (nsr_apply nrs_box [] 1 nsr_self)]].
Lemma rose_extracted_membership g actual : genv_ok g -> no_ind_occ nrs_marker.(inductive_mind) actual ->
 forall v E indices x,
 x ∈ ind_sem g nrs_rose_block nrs_rose_body [] v ([interp g v E actual] ++ indices) ↔
 nested_abstracted_constructor_values
   (nested_marker_env g nrs_marker nrs_rose [] [tRel 0] (subst_env g v [actual] 0 E)) v E nrs_rose_body
   (map (fun fields => source_constructor_term fields nrs_marker [] actual 0) rose_templates) indices x.
Proof.
 intros good absent v E indices x.
 refine (extracted_container_membership g npvt_recorded nrs_rose_name nrs_rose_block nrs_rose_body
   rose_templates nrs_marker actual eq_refl eq_refl eq_refl good eq_refl _ absent v E indices x).
 intros k cd found. destruct k as [|[|k]]; cbn in found; try discriminate; try (rw nth_error_nil in found; discriminate);
 inversion found; subst; reflexivity.
Qed.
Lemma rose_node_preserves_fields g actual : genv_ok g -> no_ind_occ nrs_marker.(inductive_mind) actual ->
 forall v E values indices,
 ctor_fits g (subst_instance_valuation [] v) nrs_rose_block nrs_rose_body [interp g v E actual] indices 1 values ↔
 nested_constructor_observation
   (nested_marker_env g nrs_marker nrs_rose [] [tRel 0] (subst_env g v [actual] 0 E)) v E
   (source_constructor_term [nco_field (nsr_apply nrs_box [] 1 nsr_self)] nrs_marker [] actual 0) values indices.
Proof.
 intros good absent v E values indices.
eapply (structural_extracted_constructor_fits npvt_recorded nrs_rose_name nrs_rose_block nrs_rose_body
   1 _ [nco_field (nsr_apply nrs_box [] 1 nsr_self)] nrs_marker actual g v E values indices);
 try exact good; try exact absent; try reflexivity.
 all: reflexivity.
Qed.
End ModelNestedSourceExtractionTests.
