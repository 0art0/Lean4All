(* Distributed under the terms of the MIT license. *)
(** Recursive heads share the block comparison proof, including heads
    selected from application spines. *)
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
 TemplateConversionTwoContextsBlockAgreement TemplateConversionTwoContextsNeutralMismatch
 TemplateConversionPartialSoundness TemplateConversionTwoContextsShortcuts TemplateConversionSyntactic TemplateConversionSpine TemplateConversionComparison PartialFixpointGraph.
From Partial Require Import Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section RecursiveHeads.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Let body := TemplateSplit.step declarations (template_constraint_universes Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Lemma template_split_recursive_block_conversion Γ ds es idx is_cofix
 (block : ∥ cumul_mfixpoint (fun Ξ t u A => cumulSpec0 typing Σ Ξ Conv t u A)
   (compare_sort Σ Conv) Γ ds es ∥) :
 template_heterogeneous_conversion Σ Γ
   (template_recursive_source is_cofix ds idx) (template_recursive_source is_cofix es idx).
Proof.
 intros A B left right. destruct block as [block]. destruct is_cofix; cbn [template_recursive_source] in *.
 - destruct (inversion_tCoFix (wfΣ := wfΣ) left)
     as [decl [local [guard [selected [types [bodies wf_block]]]]]].
   destruct (inversion_tCoFix (wfΣ := wfΣ) right)
     as [decl' [local' [guard' [selected' [types' [bodies' wf_block']]]]]].
   apply sq. eapply conversion_retype; [exact wfΣ| |exact left].
   eapply cumul_CoFix; eassumption.
 - destruct (inversion_tFix (wfΣ := wfΣ) left)
     as [decl [local [guard [selected [types [bodies wf_block]]]]]].
   destruct (inversion_tFix (wfΣ := wfΣ) right)
     as [decl' [local' [guard' [selected' [types' [bodies' wf_block']]]]]].
   apply sq. eapply conversion_retype; [exact wfΣ| |exact left].
   eapply cumul_Fix; eassumption.
Qed.

Theorem template_split_recursive_head_agreement Γ Δ is_cofix ds es idx idx' A B nfL nfR
 (left : typing Σ Γ (template_recursive_source is_cofix ds idx) A)
 (right : typing Σ Δ (template_recursive_source is_cofix es idx') B)
 (blockL : C.deep_mfix Σ Γ (fix_context ds) ds nfL)
 (blockR : C.deep_mfix Σ Δ (fix_context es) es nfR)
 evidence (bounded : csize blockL + csize blockR <= comparison_forest_size evidence.1)
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ
   (template_recursive_source is_cofix ds idx) (template_recursive_source is_cofix es idx').
Proof.
 destruct (template_partial_shortcut (trans (template_recursive_source is_cofix ds idx))
   (trans (template_recursive_source is_cofix es idx'))) eqn:shortcut.
 { exact (template_split_shortcut_neutral_agreement wfΣ hInj hNorm declarations _ _ _ _ shortcut). }
 intro contexts.
 assert (common : ∥ typing Σ Γ (template_recursive_source is_cofix es idx') B ∥).
 { destruct contexts as [contexts]. apply sq. exact (context_conversion_typing (wfΣ := wfΣ)
     contexts (typing_wf_local left) right). }
 destruct common as [common].
 destruct (Nat.eqb idx idx') eqn:indices.
 - apply Nat.eqb_eq in indices. subst idx'.
   assert (dataL : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds *
     All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥).
   { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) (sq left))|exact (fix_block_data (sq wfΣ) (sq left))]. }
   assert (dataR : ∥ All (on_def_type (lift_typing1 (typing Σ)) Δ) es *
     All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Δ) es ∥).
   { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) (sq right))|exact (fix_block_data (sq wfΣ) (sq right))]. }
   assert (dataCommon : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) es *
     All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥).
   { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) (sq common))|exact (fix_block_data (sq wfΣ) (sq common))]. }
   assert (localL : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥).
   { destruct is_cofix; [exact (cofix_block_context_wf (sq wfΣ) (sq left))|exact (fix_block_context_wf (sq wfΣ) (sq left))]. }
   assert (localR : ∥ wf_local Σ (Γ ,,, fix_context es) ∥).
   { destruct is_cofix; [exact (cofix_block_context_wf (sq wfΣ) (sq common))|exact (fix_block_context_wf (sq wfΣ) (sq common))]. }
   destruct dataL as [[typesL bodiesL]], dataR as [[typesR bodiesR]], dataCommon as [[commonTypes commonBodies]],
     localL as [localL], localR as [localR].
   destruct (template_split_recursive_block_agreement wfΣ hInj hNorm hComparison declarations
     Γ Δ ds es nfL nfR blockL blockR typesL typesR commonTypes commonBodies localL localR contexts
     evidence bounded earlier_types earlier_values) as [answer [computed correct]].
   exists answer. split.
   + destruct is_cofix; apply (orec_returns_graph _ (split_neutral _ _ _ _)).
     * change (orec_returns body (TemplateSplit.neutral_step declarations (template_constraint_universes Σ)
         (trans_local Γ) (trans_local Δ) (trans (tCoFix ds idx)) (trans (tCoFix es idx))) (Some answer)).
       unfold TemplateSplit.neutral_step. rw shortcut. cbn [trans]. rw Nat.eqb_refl. exact computed.
     * change (orec_returns body (TemplateSplit.neutral_step declarations (template_constraint_universes Σ)
         (trans_local Γ) (trans_local Δ) (trans (tFix ds idx)) (trans (tFix es idx))) (Some answer)).
     all: unfold TemplateSplit.neutral_step; rw shortcut; cbn [trans]; rw Nat.eqb_refl; exact computed.
   + split.
     * intro accepted. exact (template_split_recursive_block_conversion Γ ds es idx is_cofix (proj1 correct accepted)).
     * intros rejected [agreement]. destruct is_cofix; cbn [template_recursive_source] in agreement;
         depelim agreement; pose proof (proj2 correct (sq c)); congruence.
 - exists false. split.
   + destruct is_cofix; apply (orec_returns_graph _ (split_neutral _ _ _ _)).
     * change (orec_returns body (TemplateSplit.neutral_step declarations (template_constraint_universes Σ)
         (trans_local Γ) (trans_local Δ) (trans (tCoFix ds idx)) (trans (tCoFix es idx'))) (Some false)).
       unfold TemplateSplit.neutral_step. rw shortcut. cbn [trans]. rw indices. constructor.
     * change (orec_returns body (TemplateSplit.neutral_step declarations (template_constraint_universes Σ)
         (trans_local Γ) (trans_local Δ) (trans (tFix ds idx)) (trans (tFix es idx'))) (Some false)).
     all: unfold TemplateSplit.neutral_step; rw shortcut; cbn [trans]; rw indices; constructor.
   + split; [discriminate|]. intros no [agreement]. destruct is_cofix;
       cbn [template_recursive_source] in agreement; depelim agreement;
       rw Nat.eqb_refl in indices; discriminate.
Qed.
End RecursiveHeads.
