(* Distributed under the terms of the MIT license. *)
(** Check the actual initial-bound map with the frozen reference checker.
    Accepted proof typing supplies no numerical inequality by reflection. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICNatPredicates
 PCUICNatArithmetic PCUICNatChoice PCUICNatWorkerBound PCUICNatWorkerEntry.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectCheck
 TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateConversionFoundations
 TemplateConversionSplitInferred TemplateNatArithmeticValidation TemplateNatBooleanFrameValidation TemplateNatWorkerFunction.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

Definition arithmetic_raw_initial_bound_type ind bound :=
 Ast.tProd arithmetic_raw_binder (arithmetic_raw_nat ind)
  (arithmetic_raw_call bound (Ast.tRel 0)
   (Ast.mkApps (Ast.tConstruct ind 1 []) [Ast.tRel 0])).
Definition arithmetic_initial_bound_check declarations universes valid_sort valid_instance ind bound mapper :=
 direct_check declarations universes []
  (arithmetic_frame_infer declarations universes valid_sort valid_instance mapper [])
  (arithmetic_raw_initial_bound_type ind bound).
Lemma arithmetic_initial_bound_erasure key bound :
 trans (arithmetic_worker_initial_type key bound) =
 arithmetic_raw_initial_bound_type (mkInd key 0) (trans bound).
Proof.
 unfold arithmetic_worker_initial_type,arithmetic_raw_initial_bound_type,
  arithmetic_predicate_call,arithmetic_apply,arithmetic_raw_call,arithmetic_raw_nat,literal_nat_next.
 cbn [trans literal_nat_type];rewrite !AstUtils.mkApps_app;reflexivity.
Qed.
Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations)
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 (bound : term)
 (bound_typed : typing Σ [] bound (arithmetic_predicate_binary_type key))
 (valid_sort : sort -> bool)
 valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u)
 (sprop_valid : wf_sort Σ sSProp).

Lemma arithmetic_initial_bound_check_correct raw_mapper :
 exists result,
 arithmetic_initial_bound_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (trans bound) raw_mapper ↦ result /\
 match result with
 | Some _ => ∥ ∑ mapper, typing Σ [] mapper
     (arithmetic_worker_initial_type key bound) * (trans mapper = raw_mapper) ∥
 | None => True
 end.
Proof.
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 pose proof (arithmetic_worker_initial_sorted wfΣ view found sprop_valid bound bound_typed [] localenv_nil) as sorted.
 unfold arithmetic_initial_bound_check.
 rewrite <- arithmetic_initial_bound_erasure.
 eapply direct_check_correct with (Γ := [])
  (A := arithmetic_worker_initial_type key bound) (s := sSProp);
 [exact wfΣ|exact hInj|exact hNorm|exact hComparison|exact environment|exact comparison|exact sorted|].
 exact (arithmetic_frame_infer_correct wfΣ hInj hHeads hNorm hComparison translated
  valid_sort valid_instance sorts instances [] raw_mapper localenv_nil).
Qed.
End Correctness.
