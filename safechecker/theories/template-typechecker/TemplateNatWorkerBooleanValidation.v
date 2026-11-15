(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Common Require NatLit.
From MetaRocq.Template Require Import Ast.
From MetaRocq.TemplatePCUIC Require Import TemplateNatLiteralInference TemplateNatBooleanType.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateDirectCheck TemplateDirectConversionModel.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

From MetaRocq.Common Require Import config NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatArithmetic PCUICNatBoolean PCUICNatRegistration PCUICPrimitiveFree
 PCUICNatLiteralShape PCUICNatLiteralTyping PCUICNatLiteralSyntax.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.Template Require Import AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateConversionSplitTotality.

From MetaRocq.SafeChecker Require Import TemplateNatArithmeticValidation TemplateConversionEnvironmentModel TemplateConversionSplitInferred TemplateNatBooleanFunction TemplateNatBooleanValidation TemplateNatBooleanFrameValidation TemplateNatArithmeticValidation.
From MetaRocq.SafeChecker Require Import TemplateNatBitEqualityValidation.
(** Equality produced by Lean's decidable instance need not satisfy a
    definitionally recursive successor law. For bit-test outputs, reuse the
    independently checked two-point parity contract. Other operands retain the
    existing general Boolean-law validator. *)
Definition arithmetic_worker_boolean_point operation a b : option bool :=
 match operation with
 | natural_equal => if NatLit.eqb b (NatLit.of_N 1) then
   if NatLit.eqb a (NatLit.of_N 0) then Some false else
   if NatLit.eqb a (NatLit.of_N 1) then Some true else None else None
 | natural_less_equal => None end.
Lemma arithmetic_worker_boolean_point_exact operation a b bit :
 arithmetic_worker_boolean_point operation a b = Some bit ->
 operation = natural_equal /\ a = NatLit.of_N (if bit then 1 else 0) /\
 b = NatLit.of_N 1.
Proof.
 destruct operation;[|discriminate]. unfold arithmetic_worker_boolean_point.
 destruct (NatLit.eqb b (NatLit.of_N 1)) eqn:eb;[|discriminate].
 apply NatLit.eqb_eq in eb;subst b.
 destruct (NatLit.eqb a (NatLit.of_N 0)) eqn:ez.
 - apply NatLit.eqb_eq in ez;subst a;intros [= <-];repeat split.
 - destruct (NatLit.eqb a (NatLit.of_N 1)) eqn:eo;[|discriminate].
   apply NatLit.eqb_eq in eo;subst a;intros [= <-];repeat split.
Qed.
Definition arithmetic_worker_validate_boolean declarations universes valid_sort valid_instance ind boolean operation function a b :=
 match arithmetic_worker_boolean_point operation a b with
 | Some _ => arithmetic_bit_validate_boolean declarations universes valid_sort valid_instance ind boolean function
 | None => arithmetic_validate_boolean declarations universes valid_sort valid_instance ind boolean operation function
 end.
Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 {boolean bmd} (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)).

Context {retro : RetroknowledgeWellformed Σ}
 (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Lemma arithmetic_worker_boolean_validation_sound operation raw_function a b :
 arithmetic_worker_validate_boolean declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) operation raw_function a b ↦ Some tt ->
 ∥ ∑ function, (typing Σ [] function (arithmetic_boolean_binary_type key boolean) *
  (trans function = raw_function)) * convSpec0 typing Σ []
   (arithmetic_boolean_call key boolean function (tNat (mkInd key 0) a) (tNat (mkInd key 0) b))
   (arithmetic_boolean boolean (natural_boolean_value operation a b)) (literal_nat_type boolean) ∥.
Proof.
 unfold arithmetic_worker_validate_boolean.
 destruct (arithmetic_worker_boolean_point operation a b) as [bit|] eqn:point;intro accepted.
 - destruct (arithmetic_worker_boolean_point_exact _ _ _ _ point) as [-> [-> ->]].
   destruct (arithmetic_bit_boolean_validation_sound wfΣ hInj hHeads hNorm hComparison translated
    view found bview bfound valid_sort valid_instance sorts instances raw_function accepted)
     as [[function [[typed erased] laws]]].
   apply sq;exists function;split;[exact (typed,erased)|].
   destruct bit;[exact (laws true)|exact (laws false)].
 - destruct (arithmetic_boolean_validation_sound wfΣ hInj hHeads hNorm hComparison translated
    view found bview bfound valid_sort valid_instance sorts instances operation raw_function accepted)
     as [[function [[typed erased] laws]]].
   apply sq;exists function;split;[exact (typed,erased)|].
   eapply arithmetic_boolean_conversion;[exact wfΣ|exact localenv_nil|].
   exact (arithmetic_open_boolean_instances wfΣ view found bview bfound operation function typed laws [] localenv_nil).
Qed.
Lemma arithmetic_worker_boolean_validation_total operation function a b : exists result,
 arithmetic_worker_validate_boolean declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) operation function a b ↦ result.
Proof.
 unfold arithmetic_worker_validate_boolean;destruct arithmetic_worker_boolean_point.
 - exact (arithmetic_bit_boolean_validation_total wfΣ hInj hHeads hNorm hComparison translated
    view found bview bfound valid_sort valid_instance sorts instances function).
 - exact (arithmetic_boolean_validation_total wfΣ hInj hHeads hNorm hComparison translated
    view found bview bfound valid_sort valid_instance sorts instances operation function).
Qed.
End Correctness.
