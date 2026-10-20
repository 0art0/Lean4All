(* Distributed under the terms of the MIT license. *)
(** Kernel neutrality certificates for rejected singleton guards. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionInference TemplateConversionInferenceSoundness
  TemplateConversionTelescope TemplateConversionGlobalSoundness TemplateConversionEnvironment
  TemplateConversionCase TemplateConversionProjection
  TemplateConversionSpine TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateConversionVariables TemplateConversionBlock TemplateConversionHeadReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionComparison TemplateConversionCorrectness TemplateElaborationCompleteness.

From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal.
From MetaRocq.SafeChecker Require Import TemplateConversionOpaqueHeads.

From MetaRocq.SafeChecker Require Import TemplateConversionSingleton
 PCUICCertifiedNormalComputation PCUICCertifiedTypeComputation.
From MetaRocq.PCUIC.Conversion Require Import PCUICComputationalNormalCertification PCUICNormalComparisonInduction PCUICNormalComparisonEquivalence.
Module D := PCUICDeepNormal.
Module C := TypingCertificates.

Section SingletonRejection.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma template_singleton_data_fields_whne {Γ ci p c brs T}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (fields : constructor_fields_are_proofs d.(D.ic_cdecl) = false) :
 ∥ D.whne Σ Γ (tCase ci p c brs) ∥.
Proof.
 pose proof (parts := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
 pose (certified := ComputationalCertification.certified_case_data d parts).
 pose proof (left := C.ic_left_typing certified).
 pose proof (right := C.ic_right_typing certified).
 pose proof (sorted := type_Sort Σ _ _ (typing_wf_local left) (typing_wf_sort wfΣ left)).
 destruct (@C.deep_type_normalization_in cf Σ hNorm _ _ _ _ left sorted) as [nS [nl normal_left]].
 destruct (@C.deep_type_normalization_in cf Σ hNorm _ _ _ _ right sorted) as [mS [nr normal_right]].
 pose (bridge := certified_type_computation wfΣ hNorm hInj hComparison).
 sq. eapply D.dn_whne_case_irrel with (d := d) (nl := nl) (nr := nr).
 - exact (bridge _ _ _ _ _ (PCUICNormalComplete.deep_normal_sort_type wfΣ normal_left) left).
 - exact (bridge _ _ _ _ _ (PCUICNormalComplete.deep_normal_sort_type wfΣ normal_right) right).
 - unfold normal_case_guard. now rw fields.
Qed.

Theorem template_singleton_rejected_whne {Γ ci p c brs T L B}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (left : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) L (tSort p.(psort)))
 (right : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_right d) B (tSort p.(psort)))
 (compared : template_verdict Σ (D.ic_context d) (tSort p.(psort)) L B false) :
 ∥ D.whne Σ Γ (tCase ci p c brs) ∥.
Proof.
 pose proof (guard := template_singleton_guard_correct wfΣ d typed left right compared).
 assert (different : ∥ cumulSpec0 typing Σ (D.ic_context d) Conv
   (D.ic_left d) (D.ic_right d) (tSort p.(psort)) ∥ -> False).
 { intro converted. discriminate ((proj2 guard) converted). }
 pose proof (parts := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
 pose (certified := ComputationalCertification.certified_case_data d parts).
 pose proof (left_typed := C.ic_left_typing certified).
 pose proof (right_typed := C.ic_right_typing certified).
 pose proof (sorted := type_Sort Σ _ _ (typing_wf_local left_typed) (typing_wf_sort wfΣ left_typed)).
 destruct (@C.deep_type_normalization_in cf Σ hNorm _ _ _ _ left_typed sorted) as [nS [nl normal_left]].
 destruct (@C.deep_type_normalization_in cf Σ hNorm _ _ _ _ right_typed sorted) as [mS [nr normal_right]].
 assert (unequal : normal_form_eqb Σ nl nr = false).
 { destruct (normal_form_eqb Σ nl nr) eqn:equal; [|reflexivity].
   exfalso. apply different. sq. eapply deep_normal_comparison_sound; eassumption. }
 pose (bridge := certified_type_computation wfΣ hNorm hInj hComparison).
 sq. eapply D.dn_whne_case_irrel with (d := d) (nl := nl) (nr := nr); [| |unfold normal_case_guard; now rw unequal Bool.andb_false_r].
 - exact (bridge _ _ _ _ _ (PCUICNormalComplete.deep_normal_sort_type wfΣ normal_left) left_typed).
 - exact (bridge _ _ _ _ _ (PCUICNormalComplete.deep_normal_sort_type wfΣ normal_right) right_typed).
Qed.

Lemma template_rejected_type_comparison_verdict
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (complete : forall Γ A s t u answer,
   typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
   cumulSpec0 typing Σ Γ Conv t u A ->
   compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true)
 {Γ L B source_sort read_sort}
 (left : typing Σ Γ L (tSort source_sort))
 (read_left : typing Σ Γ L (tSort read_sort))
 (computed : compare (trans_local Γ) (Ast.tSort read_sort) (Sort.super read_sort)
   (trans L) (trans B) = Some false) :
 template_verdict Σ Γ (tSort source_sort) L B false.
Proof.
 split; [discriminate|]. intros [converted].
 pose proof (at_read_sort := conv_retarget (wfΣ := wfΣ) converted read_left).
 pose proof (sorted := type_Sort Σ _ read_sort (typing_wf_local read_left) (typing_wf_sort wfΣ read_left)).
 exact (complete _ _ _ _ _ _ sorted read_left
   (cumul_typing wfΣ _ Conv _ _ _ at_read_sort).2 at_read_sort computed).
Qed.


Theorem template_singleton_runtime_rejection_whnf
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (complete : forall Γ A s t u answer,
   typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
   cumulSpec0 typing Σ Γ Conv t u A ->
   compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true)
 {Γ ci p c brs T L B read_sort}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (left : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) L (tSort p.(psort)))
 (right : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_right d) B (tSort p.(psort)))
 (read_left : typing Σ (D.ic_context d) L (tSort read_sort))
 (computed : compare (trans_local (D.ic_context d)) (Ast.tSort read_sort) (Sort.super read_sort)
   (trans L) (trans B) = Some false) :
 ∥ D.whnf Σ Γ (tCase ci p c brs) ∥.
Proof.
 pose proof (verdict := template_rejected_type_comparison_verdict compare complete
   (cumul_typing wfΣ _ Conv _ _ _ left).2 read_left computed).
 destruct (template_singleton_rejected_whne d typed left right verdict) as [neutral].
 sq. now apply D.dn_whnf_ne.
Qed.


Theorem template_singleton_accepted_certified_step {Γ ci p c brs T L B}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (fields : constructor_fields_are_proofs d.(D.ic_cdecl) = true)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (left : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) L (tSort p.(psort)))
 (right : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_right d) B (tSort p.(psort)))
 (compared : template_verdict Σ (D.ic_context d) (tSort p.(psort)) L B true) :
 ∥ C.whred1 Σ Γ (tCase ci p c brs) (D.ic_reduct d) ∥.
Proof.
 pose proof (verdict := template_singleton_guard_correct wfΣ d typed left right compared).
 destruct ((proj1 verdict) eq_refl) as [guard].
 pose proof (parts := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
 pose (certified := ComputationalCertification.certified_case_data d parts).
 pose proof (left_typed := C.ic_left_typing certified).
 pose proof (right_typed := C.ic_right_typing certified).
 pose proof (sorted := type_Sort Σ _ _ (typing_wf_local left_typed) (typing_wf_sort wfΣ left_typed)).
 destruct (@C.deep_type_normalization_in cf Σ hNorm _ _ _ _ left_typed sorted) as [nS [nl normal_left]].
 destruct (@C.deep_type_normalization_in cf Σ hNorm _ _ _ _ right_typed sorted) as [mS [nr normal_right]].
 pose proof (equal := (certified_normal_comparison_iff_from_injectivity wfΣ hNorm hInj hComparison
   normal_left normal_right).2 guard).
 sq. change (C.whred1 Σ Γ (tCase ci p c brs) (C.ic_reduct certified)).
 eapply C.dn_iota_irrel with (d := certified) (nl := nl) (nr := nr).
 - exact (PCUICNormalComplete.deep_normal_sort_type wfΣ normal_left).
 - exact (PCUICNormalComplete.deep_normal_sort_type wfΣ normal_right).
 - apply normal_case_guard_intro; [exact fields|exact equal].
Qed.
End SingletonRejection.
