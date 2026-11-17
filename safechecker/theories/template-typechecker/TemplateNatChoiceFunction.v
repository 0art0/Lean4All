From MetaRocq.Template Require Import TemplateSyntaxSharing.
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
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatArithmetic PCUICNatChoiceSubstitution PCUICNatChoice PCUICNatContinuations PCUICPrimitiveFree
 PCUICNatLiteralShape PCUICNatLiteralTyping PCUICNatLiteralSyntax.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.Template Require Import AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateConversionSplitTotality.

From MetaRocq.SafeChecker Require Import TemplateNatArithmeticValidation TemplateConversionEnvironmentModel TemplateConversionSplitInferred.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Definition arithmetic_raw_continuation_type ind P :=
 Ast.tProd arithmetic_proof_binder P (arithmetic_raw_nat ind).
Definition arithmetic_raw_choice_type ind P Q :=
 Ast.tProd arithmetic_raw_binder (arithmetic_raw_nat ind)
  (Ast.tProd arithmetic_raw_binder (arithmetic_raw_nat ind)
   (Ast.tProd arithmetic_raw_binder (arithmetic_raw_continuation_type ind P)
    (Ast.tProd arithmetic_raw_binder
     (arithmetic_raw_continuation_type ind (TemplateSyntaxSharing.shared_lift0 1 Q)) (arithmetic_raw_nat ind)))).
Definition arithmetic_choice_function_check declarations universes valid_sort valid_instance ind P Q raw_function :=
 direct_check declarations universes []
  (template_direct_infer declarations universes valid_sort valid_instance raw_function [])
  (arithmetic_raw_choice_type ind P Q).
Lemma arithmetic_choice_type_erasure key P Q :
 trans (arithmetic_choice_function_type key P Q) =
 arithmetic_raw_choice_type (mkInd key 0) (trans P) (trans Q).
Proof.
 unfold arithmetic_choice_function_type, arithmetic_choice_context, arithmetic_two_context.
 cbn [PCUICEnvironment.it_mkProd_or_LetIn PCUICEnvironment.mkProd_or_LetIn
  vass decl_body decl_type decl_name decl_sort List.app List.fold_left fst snd trans
  arithmetic_continuation_type literal_nat_type].
 rewrite TemplateConversionTranslation.trans_lift. reflexivity.
Qed.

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

Theorem arithmetic_choice_function_check_correct P Q
 (positive : typing Σ (arithmetic_two_context key) P (tSort sSProp))
 (negative : typing Σ (arithmetic_two_context key) Q (tSort sSProp)) raw_function :
 exists result,
 arithmetic_choice_function_check declarations (template_universes Σ)
   valid_sort valid_instance (mkInd key 0) (trans P) (trans Q) raw_function ↦ result /\
 match result with None => True | Some _ =>
  ∥ ∑ f, typing Σ [] f (arithmetic_choice_function_type key P Q) * (trans f = raw_function) ∥ end.
Proof.
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 assert (inferred : direct_inference_correct (Σ := Σ) [] raw_function
    (template_direct_infer declarations (template_universes Σ)
      valid_sort valid_instance raw_function [])).
 { eapply template_direct_infer_correct; eauto. constructor. }
 assert (sorted : typing Σ [] (arithmetic_choice_function_type key P Q) (tSort Sort.type1)).
 { exact (arithmetic_choice_function_sorted wfΣ view found P Q positive negative). }
 unfold arithmetic_choice_function_check.
 rewrite <- arithmetic_choice_type_erasure.
 eapply direct_check_correct with (Γ := []) (A := arithmetic_choice_function_type key P Q) (s := Sort.type1); eauto.
Qed.
End Correctness.

From MetaRocq.PCUIC Require Import PCUICSigmaCalculus.
Lemma arithmetic_choice_instantiation_erasure body a b yes no :
 trans (inst (arithmetic_choice_subst a b yes no) body) =
 Ast.subst [trans no;trans yes;trans b;trans a] 0 (trans body).
Proof.
 rewrite arithmetic_choice_subst_as_list.
 apply TemplateConversionTranslation.trans_subst.
Qed.
