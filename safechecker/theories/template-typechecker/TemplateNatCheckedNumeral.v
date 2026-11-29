(* Distributed under the terms of the MIT license. *)
(** Check open worker equations on the unchanged reference backend. A trace
    observation is only a candidate; both sides are independently typed. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatLiteralInversion PCUICAnnotatedCumulTyping PCUICCumulativitySpec PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
 PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateNatLiteralInference.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectConversionModel TemplateConversionEnvironmentModel
 TemplateConversionSplitInferred TemplateConversionSplitTotality TemplateNatArithmeticValidation
 TemplateNatBooleanFrameValidation.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

Definition arithmetic_numeral_term_check declarations universes valid_sort valid_instance
 ind context term :=
 direct_check declarations universes context
  (arithmetic_frame_infer declarations universes valid_sort valid_instance term context)
  (Ast.tInd ind []).

(** The typed source check of a term that may contain fixpoints: the frame
    inference runs with the recursion guard of the caller. *)
Definition arithmetic_guarded_term_check declarations universes valid_sort valid_instance
 guard ind context term :=
 direct_check declarations universes context
  (arithmetic_guarded_frame_infer declarations universes valid_sort valid_instance guard term context)
  (Ast.tInd ind []).

Definition arithmetic_checked_numeral declarations universes valid_sort valid_instance ind raw value : partial (option unit) :=
 match template_nat_literal_type declarations ind with
 | None => p_ret None
 | Some _ => direct_bind
   (arithmetic_numeral_term_check declarations universes valid_sort valid_instance ind [] raw)
   (fun _ => p_bind (isconv_template_split declarations universes [] (Ast.tInd ind []) Sort.type1 raw (Ast.tNat ind value))
    (fun answer => p_ret (match answer with Some true => Some tt | _ => None end)))
 end.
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
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md)).

Lemma arithmetic_numeral_term_check_correct Γ term :
 wf_local Σ Γ ->
 exists result, arithmetic_numeral_term_check declarations (template_universes Σ)
  valid_sort valid_instance (mkInd key 0) (trans_local Γ) term ↦ result /\
 match result with None => True | Some _ =>
  ∥ ∑ source, (Σ ⨾ Γ ⊢ source : literal_nat_type key) * (trans source = term) ∥ end.
Proof.
 intros local. unfold arithmetic_numeral_term_check.
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 change (Ast.tInd (mkInd key 0) []) with (trans (literal_nat_type key)).
 eapply direct_check_correct with (Γ := Γ) (A := literal_nat_type key) (s := Sort.type1); eauto.
 - exact (literal_rule_type_typing Γ key md view local found).
 - eapply arithmetic_frame_infer_correct; eauto.
Qed.

Lemma arithmetic_numeral_term_accepted Γ term result :
 wf_local Σ Γ ->
 arithmetic_numeral_term_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (trans_local Γ) term ↦ Some result ->
 ∥ ∑ source, (Σ ⨾ Γ ⊢ source : literal_nat_type key) * (trans source = term) ∥.
Proof.
 intros local observed. destruct (arithmetic_numeral_term_check_correct Γ term local)
  as [answer [execution correct]].
 pose proof (direct_hasdef_unique _ _ _ execution observed) as same.
 subst answer. exact correct.
Qed.

Section Guarded.
Context guard (guard_valid : direct_recursive_guard_spec (Σ := Σ) guard).

Lemma arithmetic_guarded_term_check_correct Γ term :
 wf_local Σ Γ ->
 exists result, arithmetic_guarded_term_check declarations (template_universes Σ)
  valid_sort valid_instance guard (mkInd key 0) (trans_local Γ) term ↦ result /\
 match result with None => True | Some _ =>
  ∥ ∑ source, (Σ ⨾ Γ ⊢ source : literal_nat_type key) * (trans source = term) ∥ end.
Proof.
 intros local. unfold arithmetic_guarded_term_check.
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 change (Ast.tInd (mkInd key 0) []) with (trans (literal_nat_type key)).
 eapply direct_check_correct with (Γ := Γ) (A := literal_nat_type key) (s := Sort.type1); eauto.
 - exact (literal_rule_type_typing Γ key md view local found).
 - eapply arithmetic_guarded_frame_infer_correct; eauto.
Qed.

Lemma arithmetic_guarded_term_accepted Γ term result :
 wf_local Σ Γ ->
 arithmetic_guarded_term_check declarations (template_universes Σ) valid_sort valid_instance
  guard (mkInd key 0) (trans_local Γ) term ↦ Some result ->
 ∥ ∑ source, (Σ ⨾ Γ ⊢ source : literal_nat_type key) * (trans source = term) ∥.
Proof.
 intros local observed. destruct (arithmetic_guarded_term_check_correct Γ term local)
  as [answer [execution correct]].
 pose proof (direct_hasdef_unique _ _ _ execution observed) as same.
 subst answer. exact correct.
Qed.

End Guarded.

End Correctness.
Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations} (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).
Lemma arithmetic_checked_numeral_sound ind raw value :
 arithmetic_checked_numeral declarations (template_universes Σ) valid_sort valid_instance ind raw value ↦ Some tt ->
 ∥ ∑ source, ((Σ ⨾ [] ⊢ source : tInd ind [] []) * (trans source = raw)) *
   (Σ ⨾ [] ⊢ source ≡ tNat ind value : tInd ind [] []) ∥.
Proof.
 unfold arithmetic_checked_numeral.
 destruct template_nat_literal_type as [A|] eqn:native;
 [|intro bad;apply arithmetic_validation_return_inv in bad;discriminate].
 destruct (template_nat_literal_type_sound Σ wfΣ hNorm hInj declarations [] ind value A translated localenv_nil native)
   as [[literal erased]].
 destruct (literal_typed_metadata Σ [] (tNat ind value) (tInd ind [] []) literal)
   as [md [[view found] member]].
 destruct ind as [key index]; cbn in member;subst index.
 intro observed. unfold direct_bind in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[answer|] [checked rest]];
 [|apply arithmetic_validation_return_inv in rest;discriminate].
 destruct (arithmetic_numeral_term_accepted wfΣ hInj hHeads hNorm hComparison translated valid_sort valid_instance sorts instances view found [] raw answer localenv_nil checked)
   as [[source [typed erased_source]]].
 destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[[|]|] [compared returned]];
 apply arithmetic_validation_return_inv in returned; try discriminate.
 destruct (isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated
   (sq typed) (sq literal) (sq (literal_rule_type_typing [] key md view localenv_nil found)))
   as [result [execution agreement]].
 rewrite erased_source in execution. cbn [trans] in execution.
 pose proof (direct_hasdef_unique _ _ _ execution compared) as same.
 injection same as same;subst result.
 destruct (proj1 agreement eq_refl) as [conversion].
 apply sq. exists source. now split;[split|].
Qed.
Lemma arithmetic_checked_numeral_total ind raw value :
 exists result, arithmetic_checked_numeral declarations (template_universes Σ) valid_sort valid_instance ind raw value ↦ result.
Proof.
 unfold arithmetic_checked_numeral.
 destruct template_nat_literal_type as [A|] eqn:native; [|eexists;apply hasdef_ret].
 destruct (template_nat_literal_type_sound Σ wfΣ hNorm hInj declarations [] ind value A translated localenv_nil native)
   as [[literal erased]].
 destruct (literal_typed_metadata Σ [] (tNat ind value) (tInd ind [] []) literal)
   as [md [[view found] member]].
 destruct ind as [key index];cbn in member;subst index.
 destruct (arithmetic_numeral_term_check_correct wfΣ hInj hHeads hNorm hComparison translated valid_sort valid_instance sorts instances view found [] raw localenv_nil)
   as [[answer|] [checked correct]].
 - destruct correct as [[source [typed erased_source]]].
   destruct (isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated
     (sq typed) (sq literal) (sq (literal_rule_type_typing [] key md view localenv_nil found)))
     as [result [execution agreement]].
   rewrite erased_source in execution. cbn [trans] in execution.
   eexists. eapply direct_bind_some;[exact checked|].
   eapply hasdef_bind;[exact execution|apply hasdef_ret].
 - exists None. now apply direct_bind_none.
Qed.
End Correctness.
