(* Distributed under the terms of the MIT license. *)
(** Bare neutral fixpoints use the original block certificates for both
    passes; block rejection refutes declarative neutral head agreement. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICAnnotatedCumulTyping PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionPartialOrder TemplateConversionTypeOrigins TemplateConversionContexts
 PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete PCUICConversionCongruence
 TemplateConversionTwoContexts TemplateConversionTwoContextsGraph TemplateConversionTwoContextsNeutralAgreement
 TemplateConversionTwoContextsProgress TemplateConversionTwoContextsArgumentAgreement
 TemplateConversionTwoContextsBlockAgreement TemplateConversionTwoContextsNeutralMismatch PartialFixpointGraph.
From Partial Require Import Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Fixpoints.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Let body := TemplateSplit.step declarations (template_constraint_universes Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Lemma template_split_fix_block_conversion Γ ds es idx
 (block : ∥ cumul_mfixpoint (fun Ξ t u A => cumulSpec0 typing Σ Ξ Conv t u A)
   (compare_sort Σ Conv) Γ ds es ∥) :
 forall A B, typing Σ Γ (tFix ds idx) A -> typing Σ Γ (tFix es idx) B ->
 ∥ cumulSpec0 typing Σ Γ Conv (tFix ds idx) (tFix es idx) A ∥.
Proof.
 intros A B left right. destruct block as [block].
 destruct (inversion_tFix (wfΣ := wfΣ) left)
   as [decl [local [guard [selected [types [bodies wf_block]]]]]].
 destruct (inversion_tFix (wfΣ := wfΣ) right)
   as [decl' [local' [guard' [selected' [types' [bodies' wf_block']]]]]].
 apply sq. eapply conversion_retype; [exact wfΣ| |exact left].
 eapply cumul_Fix; eassumption.
Qed.

Theorem template_split_bare_fix_agreement Γ Δ ds es idx evidence
 (represented : template_partial_represents (Σ := Σ)
   (partial_neutral_between Γ Δ (tFix ds idx) (tFix es idx)) evidence)
 (shortcut : template_partial_shortcut (trans (tFix ds idx)) (trans (tFix es idx)) = false)
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ (tFix ds idx) (tFix es idx).
Proof.
 intro contexts.
 destruct represented as [[n [m [A [B [s [r [left [right forest]]]]]]]] syntax].
 pose (typedL := C.normal_derivation_typing Σ _ left).
 pose (typedR := C.normal_derivation_typing Σ _ right).
 assert (common : ∥ typing Σ Γ (tFix es idx) B ∥).
 { destruct contexts as [contexts]. apply sq. exact (context_conversion_typing (wfΣ := wfΣ)
     contexts (typing_wf_local typedL) typedR). }
 destruct common as [common].
 destruct (fix_block_data (sq wfΣ) (sq typedL)) as [[typesL bodiesL]].
 destruct (fix_block_data (sq wfΣ) (sq typedR)) as [[typesR bodiesR]].
 destruct (fix_block_data (sq wfΣ) (sq common)) as [[commonTypes commonBodies]].
 destruct (fix_block_context_wf (sq wfΣ) (sq typedL)) as [localL].
 destruct (fix_block_context_wf (sq wfΣ) (sq common)) as [localR].
 destruct (proj1 (retained_neutral_fix_requests _ left)) as [nfL [blockL smallerL]].
 destruct (proj1 (retained_neutral_fix_requests _ right)) as [nfR [blockR smallerR]].
 assert (bounded : csize blockL + csize blockR <= comparison_forest_size evidence.1).
 { rw forest. change (csize blockL + csize blockR <= csize left + (csize right + 0)).
   change (csize blockL < csize left) in smallerL.
   change (csize blockR < csize right) in smallerR. lia. }
 destruct (template_split_recursive_block_agreement wfΣ hInj hNorm hComparison declarations
   Γ Δ ds es nfL nfR blockL blockR typesL typesR commonTypes commonBodies localL localR contexts
   evidence bounded earlier_types earlier_values) as [answer [computed correct]].
 exists answer. split.
 - apply (orec_returns_graph _ (split_neutral _ _ _ _)).
   change (orec_returns body (TemplateSplit.neutral_step declarations (template_constraint_universes Σ)
     (trans_local Γ) (trans_local Δ) (trans (tFix ds idx)) (trans (tFix es idx))) (Some answer)).
   unfold TemplateSplit.neutral_step. rw shortcut. cbn [trans]. rw Nat.eqb_refl. exact computed.
 - split.
   + intro accepted. exact (template_split_fix_block_conversion Γ ds es idx (proj1 correct accepted)).
   + intros rejected [agreement]. depelim agreement.
     pose proof (proj2 correct (sq c)) as accepted. congruence.
Qed.
End Fixpoints.

Definition template_split_bare_fixpoints (t u : term) : bool :=
 match t, u with tFix _ _, tFix _ _ => true | _, _ => false end.

Theorem template_split_retained_fix_agreement {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations Γ Δ t u evidence
 (represented : template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ t u) evidence)
 (shortcut : template_partial_shortcut (trans t) (trans u) = false)
 (heads : template_split_bare_fixpoints t u = true)
 (metadata : template_split_neutral_metadata_mismatch t u = false)
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u.
Proof.
 destruct t; try discriminate heads; destruct u; try discriminate heads.
 cbn [template_split_neutral_metadata_mismatch] in metadata.
 apply Bool.negb_false_iff in metadata. apply Nat.eqb_eq in metadata. subst idx0.
 exact (template_split_bare_fix_agreement wfΣ hInj hNorm hComparison declarations
   Γ Δ _ _ _ evidence represented shortcut earlier_types earlier_values).
Qed.
