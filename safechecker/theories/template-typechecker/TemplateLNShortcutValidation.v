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
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateNatLiteralInference.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectConversionModel TemplateConversionEnvironmentModel
 TemplateConversionSplitInferred TemplateConversionSplitTotality TemplateNatArithmeticValidation
 TemplateNatBooleanFrameValidation TemplateNatCheckedNumeral.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

Definition shortcut_pair_check declarations universes valid_sort valid_instance
 guard context left right : partial (option unit) :=
 direct_bind (arithmetic_guarded_frame_infer declarations universes valid_sort valid_instance guard left context)
  (fun inferred => direct_check declarations universes context
   (arithmetic_guarded_frame_infer declarations universes valid_sort valid_instance guard right context) inferred).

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

Lemma shortcut_pair_check_correct Γ left right :
 wf_local Σ Γ ->
 exists result, shortcut_pair_check declarations (template_universes Σ) valid_sort valid_instance
   guard (trans_local Γ) left right ↦ result /\
 match result with None => True | Some _ =>
  ∥ ∑ l r T, (Σ ⨾ Γ ⊢ l : T) * (Σ ⨾ Γ ⊢ r : T) * (trans l = left) * (trans r = right) ∥ end.
Proof.
 intros local. unfold shortcut_pair_check.
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 assert (infer : forall raw, direct_inference_correct (Σ := Σ) Γ raw
   (arithmetic_guarded_frame_infer declarations (template_universes Σ) valid_sort valid_instance guard raw (trans_local Γ))).
 { intros raw. eapply arithmetic_guarded_frame_infer_correct; eauto. }
 destruct (infer left) as [[B|] [inferred spec]].
 - destruct spec as [[l [T [[typed erased] type_erased]]]]. subst B.
   destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s sorted].
   assert (checked : exists result, direct_check declarations (template_universes Σ) (trans_local Γ)
     (arithmetic_guarded_frame_infer declarations (template_universes Σ) valid_sort valid_instance guard right (trans_local Γ))
     (trans T) ↦ result /\
     match result with None => True | Some _ => ∥ ∑ t, (Σ ⨾ Γ ⊢ t : T) * (trans t = right) ∥ end).
   { eapply direct_check_correct with (Γ := Γ) (A := T) (s := s); eauto. }
   destruct checked as [result [run checked]].
   exists result. split; [eapply direct_bind_some; [exact inferred|exact run]|].
   destruct result as [[]|]; [|exact I].
   destruct checked as [[r [typed_r erased_r]]].
   constructor. exists l, r, T. repeat split; assumption.
 - exists None. split; [apply direct_bind_none; exact inferred|exact I].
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
