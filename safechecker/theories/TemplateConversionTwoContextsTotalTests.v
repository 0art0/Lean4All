(* Distributed under the terms of the MIT license. *)
(** The public termination witnesses can be used to evaluate the partial
    checker. Input typings are constructed by the imported fixtures. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionTwoContextsTotal
 TemplateConversionTypedTests TemplateConversionPartialTransportTests.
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

Example split_total_beta_computes :
 value (isconv_template_split declarations universes (trans_local typed_test_context)
   (trans (tSort Sort.type0)) (Sort.super Sort.type0) (trans typed_test_two_beta) (trans (tRel 0)))
   (isconv_template_split_defined wfΣ hInj hNorm hComparison translated
     (sq (typed_test_two_beta_typed wfΣ)) (sq typed_test_left) (sq typed_test_sorted)) = Some true.
Proof. lazy. reflexivity. Qed.

Example split_total_distinct_variables_compute :
 value (isconv_template_split declarations universes (trans_local typed_test_context)
   (trans (tSort Sort.type0)) (Sort.super Sort.type0) (trans (tRel 0)) (trans (tRel 1)))
   (isconv_template_split_defined wfΣ hInj hNorm hComparison translated
     (sq typed_test_left) (sq typed_test_right) (sq typed_test_sorted)) = Some false.
Proof. lazy. reflexivity. Qed.

Definition split_total_delayed_application :=
 tApp typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 1)
   transport_dependent_delayed_argument.

Lemma split_total_application_sorted :
 typing Σ transport_dependent_context (tRel 2) (tSort Sort.type0).
Proof.
 exact (type_Rel Σ _ 2 typed_test_decl (transport_dependent_context_wf wfΣ) eq_refl).
Qed.

Example split_total_dependent_application_computes :
 value (isconv_template_split declarations universes (trans_local transport_dependent_context)
   (trans (tRel 2)) Sort.type0 (trans transport_dependent_application) (trans split_total_delayed_application))
   (isconv_template_split_defined wfΣ hInj hNorm hComparison translated
     (sq (transport_dependent_application_typed wfΣ))
     (sq (transport_dependent_delayed_application_typed wfΣ)) (sq split_total_application_sorted)) = Some true.
Proof. lazy. reflexivity. Qed.
End Tests.
