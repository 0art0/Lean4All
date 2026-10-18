(* Distributed under the terms of the MIT license. *)
(** General verdict agreement on constructed typed inputs. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTypedTests
 TemplateConversionPositiveSoundness TemplateConversionCompleteness TemplateFixpointCompleteness TemplateBidirectional PCUICSafeConversionComplete.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition typed_test_function_eta :=
 tLambda typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
   (tSort Sort.type0) (tSort Sort.type0) (typed_test_eta_body 0).

Section Eta.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 (compatible : annotation_recursive_compatibility (Σ := Σ))
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma typed_test_function_eta_typed : typing Σ typed_test_function_context typed_test_function_eta typed_test_arrow.
Proof.
 apply type_Lambda.
 - exact (typed_test_domain _ typed_test_function_context_wf).
 - exact typed_test_eta_codomain.
 - exact (typed_test_eta_body_left wfΣ).
Qed.

Example established_eta_general_acceptance_computes :
 isconv_template_direct declarations (template_constraint_universes Σ) 8 (trans_local typed_test_function_context)
   (trans typed_test_arrow) typed_test_arrow_sort (trans (tRel 0)) (trans typed_test_function_eta) = Some true.
Proof. reflexivity. Qed.

Example established_eta_general_acceptance_sound :
 ∥ cumulSpec0 typing Σ typed_test_function_context Conv (tRel 0) typed_test_function_eta typed_test_arrow ∥.
Proof.
 exact (template_direct_acceptance_sound wfΣ hInj hNorm hComparison guards compatible translated 8
   typed_test_function_sorted typed_test_function_left typed_test_function_eta_typed
   established_eta_general_acceptance_computes).
Qed.

Example established_eta_general_acceptance_certified :
 conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   (sq typed_test_function_left) (sq typed_test_function_eta_typed) (sq typed_test_function_sorted)) = true.
Proof.
 exact (template_direct_acceptance_certified wfΣ hInj hNorm hComparison guards compatible translated 8
   (sq typed_test_function_left) (sq typed_test_function_eta_typed) (sq typed_test_function_sorted)
   established_eta_general_acceptance_computes).
Qed.

Example established_eta_general_verdict_certified :
 true = conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   (sq typed_test_function_left) (sq typed_test_function_eta_typed) (sq typed_test_function_sorted)).
Proof.
 exact (template_direct_certified_agreement wfΣ hInj hNorm hComparison guards compatible translated 8
   (sq typed_test_function_left) (sq typed_test_function_eta_typed) (sq typed_test_function_sorted)
   established_eta_general_acceptance_computes).
Qed.

Example established_variables_general_rejection_computes :
 isconv_template_direct declarations (template_constraint_universes Σ) 2
   (trans_local typed_test_context) (trans (tSort Sort.type0)) (Sort.super Sort.type0)
   (trans (tRel 0)) (trans (tRel 1)) = Some false.
Proof. reflexivity. Qed.

Example established_variables_general_rejection_refutes :
 ∥ cumulSpec0 typing Σ typed_test_context Conv (tRel 0) (tRel 1) (tSort Sort.type0) ∥ -> False.
Proof.
 intro converted.
 pose proof (verdict := template_direct_verdict wfΣ hInj hNorm hComparison guards compatible translated 2
   typed_test_sorted typed_test_left typed_test_right established_variables_general_rejection_computes).
 discriminate ((proj2 verdict) converted).
Qed.

Example established_variables_general_verdict_certified :
 false = conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   (sq typed_test_left) (sq typed_test_right) (sq typed_test_sorted)).
Proof.
 exact (template_direct_certified_agreement wfΣ hInj hNorm hComparison guards compatible translated 2
   (sq typed_test_left) (sq typed_test_right) (sq typed_test_sorted)
   established_variables_general_rejection_computes).
Qed.

Example established_variables_inferred_comparison_computes :
 template_compare_typed 2 (template_infer declarations (template_constraint_universes Σ) 2)
   (template_sort declarations (template_constraint_universes Σ) 2)
   (template_compare_with 2 (template_compare_worker declarations (template_constraint_universes Σ) 2))
   (trans_local typed_test_context) (trans (tRel 0)) (trans (tRel 1)) = Some false.
Proof. reflexivity. Qed.

Example established_variables_inferred_comparison_certified :
 false = conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   (sq typed_test_left) (sq typed_test_right) (sq typed_test_sorted)).
Proof.
 exact (template_typed_certified_agreement wfΣ hInj hNorm hComparison guards compatible translated 2
   (sq typed_test_left) (sq typed_test_right) (sq typed_test_sorted)
   established_variables_inferred_comparison_computes).
Qed.

Example established_eta_inferred_comparison_computes :
 template_compare_typed 8 (template_infer declarations (template_constraint_universes Σ) 8)
   (template_sort declarations (template_constraint_universes Σ) 8)
   (template_compare_with 8 (template_compare_worker declarations (template_constraint_universes Σ) 8))
   (trans_local typed_test_function_context) (trans (tRel 0)) (trans typed_test_function_eta) = Some true.
Proof. reflexivity. Qed.

Example established_eta_inferred_comparison_certified :
 true = conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   (sq typed_test_function_left) (sq typed_test_function_eta_typed) (sq typed_test_function_sorted)).
Proof.
 exact (template_typed_certified_agreement wfΣ hInj hNorm hComparison guards compatible translated 8
   (sq typed_test_function_left) (sq typed_test_function_eta_typed) (sq typed_test_function_sorted)
   established_eta_inferred_comparison_computes).
Qed.

Example established_variables_public_inference_computes :
 infer_template_conversion declarations (template_constraint_universes Σ) 2
   (trans_local typed_test_context) (trans (tRel 0)) (trans (tRel 1)) = Some false.
Proof. reflexivity. Qed.

Example established_variables_public_inference_certified :
 false = conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   (sq typed_test_left) (sq typed_test_right) (sq typed_test_sorted)).
Proof.
 exact (template_inferred_certified_agreement wfΣ hInj hNorm hComparison guards compatible translated 2
   (sq typed_test_left) (sq typed_test_right) (sq typed_test_sorted)
   established_variables_public_inference_computes).
Qed.
End Eta.
