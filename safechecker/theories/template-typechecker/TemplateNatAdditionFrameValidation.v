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
 TemplateDirectCheck TemplateDirectConversionModel TemplateNatBooleanFrameValidation.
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
From MetaRocq.SafeChecker Require Import TemplateNatBinaryFunction.

(** The same frozen open addition equations, with cast-aware inference for
    applied dictionaries such as Lean's [HAdd.hAdd]. *)
Definition arithmetic_validate_addition_frame declarations universes valid_sort valid_instance ind raw_function :=
 direct_bind (arithmetic_binary_function_check declarations universes valid_sort valid_instance ind raw_function)
   (fun _ => arithmetic_validate_addition_equations declarations universes ind raw_function).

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

Lemma arithmetic_addition_frame_sound raw_function :
 arithmetic_validate_addition_frame declarations (template_universes Σ)
   valid_sort valid_instance (mkInd key 0) raw_function ↦ Some tt ->
 ∥ ∑ f, (typing Σ [] f (arithmetic_binary_type key) * (trans f = raw_function)) *
        arithmetic_open_addition_equations (Σ := Σ) (key := key) f ∥.
Proof.
 intros executed. unfold arithmetic_validate_addition_frame, direct_bind in executed.
 destruct (arithmetic_validation_bind_inv _ _ _ executed) as [[checked|] [function_run equations]];
  [|apply arithmetic_validation_return_inv in equations;discriminate].
 destruct (arithmetic_binary_function_check_correct wfΣ hInj hHeads hNorm hComparison
   translated view found valid_sort valid_instance sorts instances raw_function) as [result [run sound]].
 pose proof (direct_hasdef_unique _ _ _ run function_run) as same;subst result.
 destruct sound as [[f [typed erased]]].
 rewrite <- erased in equations.
 destruct (arithmetic_addition_validation_sound wfΣ hInj hHeads hNorm hComparison translated
   view found f typed equations) as [laws].
 apply sq;exists f;exact ((typed,erased),laws).
Qed.

Lemma arithmetic_addition_frame_total raw_function :
 exists result, arithmetic_validate_addition_frame declarations (template_universes Σ)
   valid_sort valid_instance (mkInd key 0) raw_function ↦ result.
Proof.
 unfold arithmetic_validate_addition_frame.
 destruct (arithmetic_binary_function_check_correct wfΣ hInj hHeads hNorm hComparison
   translated view found valid_sort valid_instance sorts instances raw_function) as [[checked|] [run sound]].
 - destruct sound as [[f [typed erased]]].
   destruct (arithmetic_addition_equations_total wfΣ hInj hHeads hNorm hComparison translated
     view found f typed) as [result equations].
   exists result;eapply direct_bind_some;[exact run|].
   now rewrite <- erased.
 - exists None;now apply direct_bind_none.
Qed.
End Correctness.
