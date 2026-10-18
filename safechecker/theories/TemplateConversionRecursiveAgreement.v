(* Distributed under the terms of the MIT license. *)
(** Declarative recursive-block agreement preserved by Template comparison. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionInference TemplateConversionInferenceSoundness
  TemplateConversionTelescope TemplateConversionGlobalSoundness TemplateConversionEnvironment
  TemplateConversionCase TemplateConversionCaseTransport TemplateConversionProjection
  TemplateConversionSpine TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateConversionVariables TemplateConversionBlock TemplateConversionHeadReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionComparison TemplateConversionCorrectness TemplateElaborationCompleteness.

From MetaRocq.SafeChecker Require Import TemplateConversionAgreement TemplateConversionPositive PCUICConversionCongruence.

Section RecursiveAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison) (n : nat).
Let compare_at := template_compare_typed n (template_infer declarations universes n)
 (template_sort declarations universes n)
 (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis sound : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 compare_at (trans_local Γ) (trans t) (trans u) = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis complete : forall Γ t u A B answer,
 typing Σ Γ t A -> typing Σ Γ u B -> cumulSpec0 typing Σ Γ Conv t u A ->
 compare_at (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true.

Theorem template_neutral_recursive_agree {Γ ds es k l T U answer} is_cofix
 (left : typing Σ Γ (template_recursive_source is_cofix ds k) T)
 (right : typing Σ Γ (template_recursive_source is_cofix es l) U)
 (agreement : declarative_neutral_agree Σ Γ
   (template_recursive_source is_cofix ds k) (template_recursive_source is_cofix es l))
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans (template_recursive_source is_cofix ds k))
   (trans (template_recursive_source is_cofix es l)) = Some answer) : answer = true.
Proof.
 assert (left_data : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds *
   All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥).
 { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) (sq left))|exact (fix_block_data (sq wfΣ) (sq left))]. }
 assert (right_data : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) es *
   All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥).
 { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) (sq right))|exact (fix_block_data (sq wfΣ) (sq right))]. }
 destruct left_data as [[lt lb]], right_data as [[rt rb]].
 refine ((proj2 (template_compare_recursive_correct wfΣ hInj hNorm declarations universes n is_cofix
   (sq left) (sq right) _ _ answer computed)) (sq agreement)).
 - intros index d e selected selected' b read.
   destruct (def_type_typing (sq (All_nth_error _ _ _ _ _ lt selected))) as [ld].
   destruct (def_type_typing (sq (All_nth_error _ _ _ _ _ rt selected'))) as [rd].
   split.
   + intro yes. subst b. exact (sound _ _ _ _ _ ld rd read).
   + intros [converted]. exact (complete _ _ _ _ _ _ ld rd converted read).
 - intros index d e selected selected' [moved] b read.
   destruct (def_body_typing (sq (All_nth_error _ _ _ _ _ lb selected))) as [ld].
   split.
   + intro yes. subst b. exact (sound _ _ _ _ _ ld moved read).
   + intros [converted]. exact (complete _ _ _ _ _ _ ld moved converted read).
Qed.
End RecursiveAgreement.
