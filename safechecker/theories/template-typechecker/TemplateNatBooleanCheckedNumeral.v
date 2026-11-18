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
 TemplateDirectCheck TemplateDirectConversionModel TemplateConversionEnvironmentModel
 TemplateConversionSplitInferred TemplateConversionSplitTotality TemplateNatArithmeticValidation
 TemplateNatBooleanFrameValidation TemplateNatCheckedNumeral TemplateNatBasicBooleanHeadProposal.
From MetaRocq.Utils Require Import CertifiedShortcut PartialFixpoint.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

(** This executor only uses the earlier Boolean evaluator. In particular it
    cannot call the character-aware evaluator which is defined after it. *)
Definition arithmetic_boolean_reference_compare declarations universes valid_sort valid_instance ind raw value :=
 shortcut_run (TemplateSplit.step declarations universes)
  (arithmetic_basic_boolean_head_proposal declarations universes valid_sort valid_instance)
  (arithmetic_basic_boolean_head_selected declarations)
  (split_compare [] (Ast.tInd ind []) Sort.type1 [] (Ast.tInd ind []) Sort.type1 raw (Ast.tNat ind value)).
Definition arithmetic_boolean_checked_numeral declarations universes valid_sort valid_instance ind raw value : partial (option unit) :=
 match template_nat_literal_type declarations ind with
 | None => p_ret None
 | Some _ => direct_bind
   (arithmetic_numeral_term_check declarations universes valid_sort valid_instance ind [] raw)
   (fun _ => p_bind (arithmetic_boolean_reference_compare declarations universes valid_sort valid_instance ind raw value)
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
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).
Lemma arithmetic_boolean_reference_compare_agreement ind raw value answer :
 arithmetic_boolean_reference_compare declarations (template_universes Σ) valid_sort valid_instance ind raw value ↦ answer <->
 TemplateConversionTwoContexts.isconv_template_split declarations (template_universes Σ) [] (Ast.tInd ind []) Sort.type1 raw (Ast.tNat ind value) ↦ answer.
Proof.
 unfold arithmetic_boolean_reference_compare, TemplateConversionTwoContexts.isconv_template_split, template_split_run.
 rewrite <- (computational_pfix_graph_iff (TemplateSplit.step declarations (template_universes Σ)) (split_compare [] (Ast.tInd ind []) Sort.type1 [] (Ast.tInd ind []) Sort.type1 raw (Ast.tNat ind value)) answer).
 apply shortcut_run_reference.
 - exact (arithmetic_basic_boolean_head_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances).
 - exact (arithmetic_basic_boolean_head_proposal_total wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances).
Qed.
Lemma arithmetic_boolean_checked_numeral_sound ind raw value :
 arithmetic_boolean_checked_numeral declarations (template_universes Σ) valid_sort valid_instance ind raw value ↦ Some tt ->
 ∥ ∑ source, (typing Σ [] source (tInd ind [] []) * (trans source = raw)) *
   convSpec0 typing Σ [] source (tNat ind value) (tInd ind [] []) ∥.
Proof.
 unfold arithmetic_boolean_checked_numeral.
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
 apply arithmetic_boolean_reference_compare_agreement in compared.
 pose proof (direct_hasdef_unique _ _ _ execution compared) as same.
 injection same as same;subst result.
 destruct (proj1 agreement eq_refl) as [conversion].
 apply sq. exists source. now split;[split|].
Qed.
Lemma arithmetic_boolean_checked_numeral_total ind raw value :
 exists result, arithmetic_boolean_checked_numeral declarations (template_universes Σ) valid_sort valid_instance ind raw value ↦ result.
Proof.
 unfold arithmetic_boolean_checked_numeral.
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
   eapply hasdef_bind;[apply arithmetic_boolean_reference_compare_agreement;exact execution|apply hasdef_ret].
 - exists None. now apply direct_bind_none.
Qed.
End Correctness.
