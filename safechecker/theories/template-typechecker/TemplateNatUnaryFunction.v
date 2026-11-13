(* Distributed under the terms of the MIT license. *)
(** Arithmetic registration checks use the unaccelerated completed backend.
    The equations are open in their arguments, not a sample of numeral tests.
    A failed check leaves the function available for ordinary reduction. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Common Require NatLit.
From MetaRocq.Template Require Import Ast.
From MetaRocq.TemplatePCUIC Require Import TemplateNatLiteralInference.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateDirectCheck TemplateDirectConversionModel.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

From MetaRocq.Common Require Import config NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatArithmetic PCUICPrimitiveFree
 PCUICNatLiteralShape PCUICNatLiteralTyping PCUICNatLiteralSyntax.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.Template Require Import AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateConversionSplitTotality.

From MetaRocq.SafeChecker Require Import TemplateNatArithmeticValidation TemplateConversionEnvironmentModel TemplateConversionSplitInferred.
Definition arithmetic_raw_unary_type ind :=
 Ast.tProd arithmetic_raw_binder (arithmetic_raw_nat ind) (arithmetic_raw_nat ind).

Definition arithmetic_unary_function_check declarations universes valid_sort valid_instance ind raw_function :=
 direct_check declarations universes []
  (template_direct_infer declarations universes valid_sort valid_instance raw_function [])
  (arithmetic_raw_unary_type ind).
Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md)).

Context {retro : RetroknowledgeWellformed Σ}
 (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Theorem arithmetic_unary_function_check_correct raw_function :
 exists result,
 arithmetic_unary_function_check declarations (template_universes Σ)
   valid_sort valid_instance (mkInd key 0) raw_function ↦ result /\
 match result with None => True | Some _ =>
  ∥ ∑ f, typing Σ [] f (arithmetic_unary_type key) * (trans f = raw_function) ∥ end.
Proof.
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 assert (inferred : direct_inference_correct (Σ := Σ) [] raw_function
    (template_direct_infer declarations (template_universes Σ)
      valid_sort valid_instance raw_function [])).
 { eapply template_direct_infer_correct; eauto. constructor. }
 assert (sorted : typing Σ [] (arithmetic_unary_type key) (tSort Sort.type1)).
 { apply (arithmetic_unary_type_sorted view found). constructor. }
 unfold arithmetic_unary_function_check.
 change (arithmetic_raw_unary_type (mkInd key 0)) with (trans (arithmetic_unary_type key)).
 eapply direct_check_correct with (Γ := []) (A := arithmetic_unary_type key) (s := Sort.type1); eauto.
Qed.
End Correctness.
