(* Distributed under the terms of the MIT license. *)
(** Check a Nat-measure worker equation in a canonical dependent context.
    This certificate is separate from the numerical interpretation of its RHS. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICNatPredicates
 PCUICNatArithmetic PCUICNatChoice
 PCUICNatMeasureWorker PCUICSubstCongr PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectCheck
 TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateConversionFoundations
 TemplateConversionSplitInferred TemplateNatArithmeticValidation TemplateNatBooleanFrameValidation TemplateNatWorkerEquation TemplateNatWorkerConversion.
From Partial Require Import Util Partial.
Local Open Scope type_scope.



From Stdlib Require Import Lia.
From MetaRocq.SafeChecker Require Import TemplateNatMeasureWorkerSignature.
From MetaRocq.Common Require NatLit.

Definition arithmetic_measure_step_input key (positive : bool) :=
 if positive then literal_nat_next key (tRel 1) else tNat (mkInd key 0) (NatLit.of_N 0).
Definition arithmetic_measure_step_context key bound positive :=
 arithmetic_measure_bounded_context key bound (arithmetic_measure_step_input key positive)
  (literal_nat_next key (tRel 2)).
Definition arithmetic_raw_measure_step_input ind (positive : bool) :=
 if positive then Ast.mkApps (Ast.tConstruct ind 1 []) [Ast.tRel 1]
 else Ast.tNat ind (NatLit.of_N 0).
Definition arithmetic_raw_measure_step_context ind bound positive :=
 Ast.Env.vass arithmetic_proof_binder
  (arithmetic_raw_call bound (arithmetic_raw_measure_step_input ind positive)
   (Ast.mkApps (Ast.tConstruct ind 1 []) [Ast.tRel 2])) ::
 [Ast.Env.vass arithmetic_binder (arithmetic_raw_nat ind);
  Ast.Env.vass arithmetic_binder (arithmetic_raw_nat ind);
  Ast.Env.vass arithmetic_binder (arithmetic_raw_nat ind)].
Definition arithmetic_raw_measure_step_lhs ind raw_worker (positive : bool) :=
 Ast.mkApps raw_worker [Ast.mkApps (Ast.tConstruct ind 1 []) [Ast.tRel 3];
  if positive then Ast.mkApps (Ast.tConstruct ind 1 []) [Ast.tRel 2]
  else Ast.tNat ind (NatLit.of_N 0);Ast.tRel 1;Ast.tRel 0].
Definition arithmetic_measure_step_check declarations universes valid_sort valid_instance
 ind raw_bound raw_worker positive raw_rhs :=
 direct_bind (arithmetic_measure_signature_check declarations universes valid_sort valid_instance
  ind raw_bound raw_worker) (fun _ =>
 arithmetic_worker_equation_check declarations universes valid_sort valid_instance ind
  (arithmetic_raw_measure_step_context ind raw_bound positive)
  (arithmetic_raw_measure_step_lhs ind raw_worker positive) raw_rhs).

Lemma arithmetic_measure_step_context_erasure key bound positive :
 trans_local (arithmetic_measure_step_context key bound positive) =
 arithmetic_raw_measure_step_context (mkInd key 0) (trans bound) positive.
Proof.
 unfold arithmetic_measure_step_context,arithmetic_measure_bounded_context,arithmetic_measure_context,
  arithmetic_measure_step_input,arithmetic_raw_measure_step_context,arithmetic_raw_measure_step_input,
  arithmetic_predicate_call,arithmetic_apply,arithmetic_raw_call,arithmetic_raw_nat,
  PCUICToTemplate.trans_local,PCUICToTemplate.trans_decl.
 destruct positive;cbn [List.map literal_nat_next trans literal_nat_type PCUICEnvironment.vass vass
  decl_body decl_type decl_name decl_sort fst snd];try rewrite !AstUtils.mkApps_app;reflexivity.
Qed.

Section Step.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations} (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md)).


Lemma arithmetic_measure_step_context_wf bound positive :
 wf_sort Σ sSProp -> typing Σ [] bound (arithmetic_predicate_binary_type key) ->
 wf_local Σ (arithmetic_measure_step_context key bound positive).
Proof.
 intros sprop_valid bound_typed.
 apply (arithmetic_measure_bounded_context_wf wfΣ view found sprop_valid bound bound_typed).
 - destruct positive;cbn [arithmetic_measure_step_input].
   + apply (literal_rule_next_typing wfΣ _ key md view _ (arithmetic_measure_context_wf view found) found).
     exact (arithmetic_measure_variable _ 1 (arithmetic_measure_context_wf view found) eq_refl).
   + exact (type_Nat Σ _ key _ md view (arithmetic_measure_context_wf view found) found).
 - apply (literal_rule_next_typing wfΣ _ key md view _ (arithmetic_measure_context_wf view found) found).
   exact (arithmetic_measure_variable _ 2 (arithmetic_measure_context_wf view found) eq_refl).
Qed.

Theorem arithmetic_measure_step_sound raw_bound raw_worker positive raw_rhs answer :
 arithmetic_measure_step_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) raw_bound raw_worker positive raw_rhs ↦ Some answer ->
 ∥ ∑ descriptor : arithmetic_measure_signature_witness Σ key raw_bound raw_worker,
   ∑ equation : arithmetic_worker_equation_certificate (Σ := Σ) (key := key)
    (arithmetic_raw_measure_step_context (mkInd key 0) raw_bound positive)
    (arithmetic_raw_measure_step_lhs (mkInd key 0) raw_worker positive) raw_rhs,
   checked_worker_context _ _ _ equation = arithmetic_measure_step_context key
    (checked_measure_bound_function Σ key raw_bound raw_worker descriptor) positive ∥.
Proof.
 unfold arithmetic_measure_step_check,direct_bind. intros executed;destruct answer.
 destruct (arithmetic_validation_bind_inv _ _ _ executed) as [first [checked rest]].
 destruct first as [accepted|];[|now apply arithmetic_validation_return_inv in rest].
 destruct (arithmetic_measure_signature_accepted wfΣ hInj hHeads hNorm hComparison
  translated valid_sort valid_instance sorts instances view found _ _ _ checked) as [descriptor].
 pose proof (arithmetic_measure_step_context_wf
  (checked_measure_bound_function Σ key raw_bound raw_worker descriptor) positive
  (checked_measure_sprop_valid Σ key raw_bound raw_worker descriptor)
  (checked_measure_bound_typing Σ key raw_bound raw_worker descriptor)) as local.
 pose proof (arithmetic_worker_equation_check_sound_in_context wfΣ hInj hHeads hNorm hComparison
  translated valid_sort valid_instance sorts instances view found
  (arithmetic_measure_step_context key (checked_measure_bound_function Σ key raw_bound raw_worker descriptor) positive)
  (arithmetic_raw_measure_step_lhs (mkInd key 0) raw_worker positive) raw_rhs local) as sound.
 rewrite arithmetic_measure_step_context_erasure,
  (checked_measure_bound_erasure Σ key raw_bound raw_worker descriptor) in sound.
 destruct (sound rest) as [[equation same]]. apply sq;exists descriptor;exists equation;exact same.
Qed.

Lemma arithmetic_measure_step_total raw_bound raw_worker positive raw_rhs :
 exists result, arithmetic_measure_step_check declarations (template_universes Σ)
  valid_sort valid_instance (mkInd key 0) raw_bound raw_worker positive raw_rhs ↦ result.
Proof.
 unfold arithmetic_measure_step_check.
 destruct (arithmetic_measure_signature_check_correct wfΣ hInj hHeads hNorm hComparison
  translated valid_sort valid_instance sorts instances view found raw_bound raw_worker)
  as [[accepted|] [executed sound]].
 2:{ exists None;now apply direct_bind_none. }
 destruct (arithmetic_worker_equation_check_total wfΣ hInj hHeads hNorm hComparison
  translated valid_sort valid_instance sorts instances view found
  (arithmetic_raw_measure_step_context (mkInd key 0) raw_bound positive)
  (arithmetic_raw_measure_step_lhs (mkInd key 0) raw_worker positive) raw_rhs) as [result computed].
 exists result;eapply direct_bind_some;[exact executed|exact computed].
Qed.
Theorem arithmetic_measure_step_instances raw_bound raw_worker positive raw_rhs answer :
 arithmetic_measure_step_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) raw_bound raw_worker positive raw_rhs ↦ Some answer ->
 ∥ ∑ descriptor : arithmetic_measure_signature_witness Σ key raw_bound raw_worker,
  let bound := checked_measure_bound_function Σ key raw_bound raw_worker descriptor in
  forall Γ fuel x n proof,
  wf_local Σ Γ -> typing Σ Γ fuel (literal_nat_type key) ->
  typing Σ Γ x (literal_nat_type key) -> typing Σ Γ n (literal_nat_type key) ->
  typing Σ Γ proof (arithmetic_predicate_call key bound
   (if positive then literal_nat_next key x else tNat (mkInd key 0) (NatLit.of_N 0))
   (literal_nat_next key fuel)) ->
  arithmetic_worker_conversion Σ Γ key
   (Ast.subst (map trans [proof;n;x;fuel]) 0 (arithmetic_raw_measure_step_lhs (mkInd key 0) raw_worker positive))
   (Ast.subst (map trans [proof;n;x;fuel]) 0 raw_rhs) ∥.
Proof.
 intros executed.
 destruct (arithmetic_measure_step_sound _ _ _ _ _ executed) as [[descriptor [equation same]]].
 pose proof (arithmetic_worker_certificate_at_context _ _ _ equation same) as open_equation.
 apply sq;exists descriptor;cbn zeta.
 intros Γ fuel x n proof local tf tx tn typed.
 eapply (arithmetic_worker_conversion_substitution wfΣ);[exact local| |exact open_equation].
 eapply (arithmetic_measure_bounded_arguments wfΣ
  (checked_measure_bound_function Σ key raw_bound raw_worker descriptor)
  (checked_measure_bound_typing Σ key raw_bound raw_worker descriptor));
  [exact local|exact tf|exact tx|exact tn|].
 destruct positive;cbn [arithmetic_measure_step_input literal_nat_next subst0 subst List.map];
  rewrite !Nat.sub_0_r;cbn [nth_error];try rewrite !lift0_p;exact typed.
Qed.
End Step.
