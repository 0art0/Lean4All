(* Distributed under the terms of the MIT license. *)
(** Evaluate the inferred interface using its public termination witness.
    The source typings are constructed, including function eta. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionTwoContextsInferredTotal
 TemplateConversionTwoContextsTotalTests TemplateConversionTypedTests TemplateConversionPartialTransportTests.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".

Section Tests.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Example inferred_total_beta_computes :
 value (infer_template_conversion_split declarations universes (trans_local typed_test_context)
   (trans typed_test_two_beta) (trans (tRel 0)))
   (infer_template_conversion_split_defined wfΣ hInj hNorm hComparison translated
     (sq (typed_test_two_beta_typed wfΣ)) (sq typed_test_left) (sq typed_test_sorted)) = Some true.
Proof. lazy. reflexivity. Qed.

Example inferred_total_distinct_variables_compute :
 value (infer_template_conversion_split declarations universes (trans_local typed_test_context)
   (trans (tRel 0)) (trans (tRel 1)))
   (infer_template_conversion_split_defined wfΣ hInj hNorm hComparison translated
     (sq typed_test_left) (sq typed_test_right) (sq typed_test_sorted)) = Some false.
Proof. lazy. reflexivity. Qed.

Example inferred_total_dependent_application_computes :
 value (infer_template_conversion_split declarations universes (trans_local transport_dependent_context)
   (trans transport_dependent_application) (trans split_total_delayed_application))
   (infer_template_conversion_split_defined wfΣ hInj hNorm hComparison translated
     (sq (transport_dependent_application_typed wfΣ))
     (sq (transport_dependent_delayed_application_typed wfΣ)) (sq (split_total_application_sorted wfΣ))) = Some true.
Proof. lazy. reflexivity. Qed.

Definition inferred_total_eta :=
 tLambda typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
   (tSort Sort.type0) (tSort Sort.type0) (typed_test_eta_body 0).
Lemma inferred_total_eta_typed : typing Σ typed_test_function_context inferred_total_eta typed_test_arrow.
Proof.
 exact (type_Lambda Σ typed_test_function_context typed_test_name (tSort Sort.type0)
   (typed_test_eta_body 0) (tSort Sort.type0) (Sort.super Sort.type0) (Sort.super Sort.type0)
   (typed_test_domain _ typed_test_function_context_wf) typed_test_eta_codomain
   (typed_test_eta_body_left wfΣ)).
Qed.

Example inferred_total_function_eta_computes :
 value (infer_template_conversion_split declarations universes (trans_local typed_test_function_context)
   (trans (tRel 0)) (trans inferred_total_eta))
   (infer_template_conversion_split_defined wfΣ hInj hNorm hComparison translated
     (sq typed_test_function_left) (sq inferred_total_eta_typed) (sq typed_test_function_sorted)) = Some true.
Proof. lazy. reflexivity. Qed.

(** The input typings are independent. The inferred types are a function
    type and a sort, so rejection happens before value comparison. *)
Example inferred_total_incompatible_types_compute :
 value (infer_template_conversion_split declarations universes (trans_local typed_test_function_context)
   (trans (tRel 0)) (trans (tSort Sort.type0)))
   (infer_template_conversion_split_defined wfΣ hInj hNorm hComparison translated
     (sq typed_test_function_left)
     (sq (type_Sort Σ typed_test_function_context Sort.type0 typed_test_function_context_wf (wf_sort_type0 Σ)))
     (sq typed_test_function_sorted)) = Some false.
Proof. lazy. reflexivity. Qed.
End Tests.
