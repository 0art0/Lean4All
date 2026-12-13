(* Distributed under the terms of the MIT license. *)
(** The reference validation of a shortcut of the LN kernel at any type: the
    left side is inferred, the right side is checked against the inferred
    type.  A fired shortcut thus carries two terms of one type, whatever
    the family of that type. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatLiteralInversion PCUICAnnotatedCumulTyping PCUICCumulativitySpec PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping
 PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
 PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateNatLiteralInference TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectConversionModel TemplateConversionEnvironmentModel
 TemplateConversionSplitInferred TemplateConversionSplitTotality TemplateNatArithmeticValidation
 TemplateNatBooleanFrameValidation TemplateNatCheckedNumeral TemplateNatContextStage TemplateNatStagedContext.
From Partial Require Import Util Partial.
Local Open Scope type_scope.


(** Use the same staged arithmetic driver for both operands and their type
    comparison. Its registration and equation checks still use the reference
    runner, so validation never calls back into the LN shortcut. *)
Definition shortcut_pair_backend declarations universes valid_sort valid_instance guard :=
  @TemplateNatContextStage.arithmetic_worker_driver TemplateNatStagedContext.arithmetic_stage_context
    declarations universes valid_sort valid_instance guard.

Definition shortcut_operand_infer declarations universes backend valid_sort valid_instance guard raw Γ :=
  if eqb_template_term (direct_cast_view declarations valid_instance raw) raw then
    template_direct_infer_terms declarations universes
      (backend := backend)
      valid_sort valid_instance guard raw Γ
  else p_ret None.

Definition shortcut_pair_check_with declarations universes backend valid_sort valid_instance
 guard context left right : partial (option unit) :=
 direct_bind (shortcut_operand_infer declarations universes backend valid_sort valid_instance guard left context)
  (fun inferred => direct_check declarations universes
   (backend := backend) context
   (shortcut_operand_infer declarations universes backend valid_sort valid_instance guard right context) inferred).

(** Nested subtype projections can contain a proof about a complete array
    traversal. Avoid arithmetic proposals on the bucket indices during
    validation. Both paths infer the left operand, then check the right
    operand against that type under the same backend. *)
Definition subtype_value (raw : Ast.term) :=
  match raw with
  | Ast.tApp (Ast.tConst k _) (_ :: _ :: x :: nil) =>
      if String.eqb k.2 "[""Subtype"",""val""]@0"%bs then Some x else None
  | _ => None
  end.
Definition nested_value raw :=
  match subtype_value raw with
  | Some t => match subtype_value t with Some _ => true | _ => false end
  | None => false
  end.
Definition shortcut_pair_check declarations universes valid_sort valid_instance
 guard context left right :=
 let backend := if nested_value left && nested_value right
   then @template_backend_driver declarations universes (template_completed_backend declarations universes)
   else shortcut_pair_backend declarations universes valid_sort valid_instance guard in
 shortcut_pair_check_with declarations universes backend valid_sort valid_instance guard context left right.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations} (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u)
 guard (guard_valid : direct_recursive_guard_spec (Σ := Σ) guard).

Lemma shortcut_pair_check_with_correct backend
 (comparison : direct_conversion_contract Σ declarations backend) Γ left right :
 wf_local Σ Γ ->
 exists result, shortcut_pair_check_with declarations (template_universes Σ) backend valid_sort valid_instance
   guard (trans_local Γ) left right ↦ result /\
 match result with None => True | Some _ =>
  ∥ ∑ l r T, (Σ ⨾ Γ ⊢ l : T) * (Σ ⨾ Γ ⊢ r : T) * (trans l = left) * (trans r = right) ∥ end.
Proof.
 intros local. unfold shortcut_pair_check_with.
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 assert (infer : forall raw, direct_inference_correct (Σ := Σ) Γ raw
   (shortcut_operand_infer declarations (template_universes Σ) backend valid_sort valid_instance guard raw (trans_local Γ))).
 { intros raw. unfold shortcut_operand_infer.
   destruct (eqb_template_term_spec (direct_cast_view declarations valid_instance raw) raw) as [same|different].
   - pose proof (template_direct_infer_terms_view_correct wfΣ hInj hNorm hComparison
       environment comparison valid_sort valid_instance sorts instances guard guard_valid raw Γ local) as inferred.
     rewrite same in inferred. exact inferred.
   - exists None. split; [apply hasdef_ret|exact I]. }
 destruct (infer left) as [[B|] [inferred spec]].
 - destruct spec as [[l [T [[typed erased] type_erased]]]]. subst B.
   destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s sorted].
   assert (checked : exists result, direct_check declarations (template_universes Σ)
     (backend := backend) (trans_local Γ)
     (shortcut_operand_infer declarations (template_universes Σ) backend valid_sort valid_instance guard right (trans_local Γ))
     (trans T) ↦ result /\
     match result with None => True | Some _ => ∥ ∑ t, (Σ ⨾ Γ ⊢ t : T) * (trans t = right) ∥ end).
   { exact (direct_check_correct wfΣ hInj hNorm hComparison environment comparison Γ right _ T s sorted (infer right)). }
   destruct checked as [result [run checked]].
   exists result. split; [eapply direct_bind_some; [exact inferred|exact run]|].
   destruct result as [[]|]; [|exact I].
   destruct checked as [[r [typed_r erased_r]]].
   constructor. exists l, r, T. repeat split; assumption.
 - exists None. split; [apply direct_bind_none; exact inferred|exact I].
Qed.

Lemma shortcut_pair_check_correct Γ left right :
 wf_local Σ Γ ->
 exists result, shortcut_pair_check declarations (template_universes Σ) valid_sort valid_instance
   guard (trans_local Γ) left right ↦ result /\
 match result with None => True | Some _ =>
  ∥ ∑ l r T, (Σ ⨾ Γ ⊢ l : T) * (Σ ⨾ Γ ⊢ r : T) * (trans l = left) * (trans r = right) ∥ end.
Proof.
 unfold shortcut_pair_check. destruct (nested_value left && nested_value right).
 - exact (shortcut_pair_check_with_correct _ (completed_direct_conversion_contract
     wfΣ hInj hHeads hNorm hComparison declarations translated) Γ left right).
 - pose proof (TemplateNatContextStage.ProofStage8.arithmetic_direct_conversion_contract
    wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances
    guard guard_valid (context_validation := TemplateNatStagedContext.arithmetic_stage_context)
    (validation_correct := TemplateNatStagedContext.staged_context_correct wfΣ (retro := retro)
      hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances)) as comparison.
   exact (shortcut_pair_check_with_correct _ comparison Γ left right).
Qed.

Lemma shortcut_pair_check_accepted Γ left right result :
 wf_local Σ Γ ->
 shortcut_pair_check declarations (template_universes Σ) valid_sort valid_instance
   guard (trans_local Γ) left right ↦ Some result ->
 ∥ ∑ l r T, (Σ ⨾ Γ ⊢ l : T) * (Σ ⨾ Γ ⊢ r : T) * (trans l = left) * (trans r = right) ∥.
Proof.
 intros local observed. destruct (shortcut_pair_check_correct Γ left right local) as [answer [run correct]].
 rewrite (direct_hasdef_unique _ _ _ run observed) in correct. exact correct.
Qed.

End Correctness.
