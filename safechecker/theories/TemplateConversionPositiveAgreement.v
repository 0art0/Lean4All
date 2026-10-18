(* Distributed under the terms of the MIT license. *)
(** Completeness on returned results at positive types. *)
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

From MetaRocq.SafeChecker Require Import PCUICConversionCongruence TemplateConversionBinders
 TemplateConversionReadiness TemplateConversionPositive TemplateConversionRecord.


From MetaRocq.SafeChecker Require Import TemplateConversionWorkerPositive TemplateConversionGlobalAgreement.

From MetaRocq.SafeChecker Require Import TemplateConversionWorkerAgreement TemplateConversionHeadAgreement
 TemplateConversionPositiveHeadAgreement PCUICSafeConversionView PCUICCertifiedNormalComputation.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction PCUICComputationalNormalCertification.
Module C := TypingCertificates.

Lemma template_compare_ready_opaque_head universes sort_of compare neutral {cf : checker_flags}
 {Σ : global_env_ext} Γ t u (opaque : declarative_opaque_head Σ Γ t) :
 template_compare_ready_heads universes sort_of compare neutral (trans_local Γ) (trans t) (trans u) =
 neutral (trans_local Γ) (trans t) (trans u).
Proof.
 destruct opaque.
 - exact (template_compare_ready_opaque _ _ _ _ _ _ _ w).
 - rw trans_mkApps. destruct args; reflexivity.
Qed.

Lemma template_compare_ready_constructor universes sort_of compare neutral Γ ind k inst args u :
 template_compare_ready_heads universes sort_of compare neutral Γ (trans (tConstruct ind k inst args)) u =
 neutral Γ (trans (tConstruct ind k inst args)) u.
Proof. destruct args; reflexivity. Qed.

Section PositiveAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ).
Variables (sort_of : Ast.Env.context -> Ast.term -> option sort)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool).
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis complete : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.
Hypothesis neutral_complete : forall Γ t u A B answer,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 template_declarative_head_agree Σ Γ t u ->
 neutral (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true.

Lemma template_compare_ready_left_type_agrees {Γ t u A s answer}
 (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (normal_left : PCUICDeepNormal.whnf Σ Γ t) (normal_right : PCUICDeepNormal.whnf Σ Γ u)
 (ready_left : template_head_ready (trans t)) (ready_right : template_head_ready (trans u))
 (converted : cumulSpec0 typing Σ Γ Conv t u A) (source_type : typing Σ Γ t (tSort s))
 (computed : template_compare_ready_heads (template_constraint_universes Σ) sort_of compare neutral
   (trans_local Γ) (trans t) (trans u) = Some answer) : answer = true.
Proof.
 pose proof (at_sort := conv_retarget (wfΣ := wfΣ) converted source_type).
 exact (template_compare_ready_types_agree wfΣ hInj hNorm hComparison _ _ _ sorts complete neutral_complete
   source_type (cumul_typing wfΣ _ Conv _ _ _ at_sort).2 normal_left normal_right ready_left ready_right at_sort computed).
Qed.

Theorem template_compare_ready_positive_agrees {Γ t u A s answer}
 (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s))
 (nonproof : Sort.is_sprop s = false) (positive : declarative_positive_type Σ Γ A)
 (normal_left : PCUICDeepNormal.whnf Σ Γ t) (normal_right : PCUICDeepNormal.whnf Σ Γ u)
 (ready_left : template_head_ready (trans t)) (ready_right : template_head_ready (trans u))
 (converted : cumulSpec0 typing Σ Γ Conv t u A)
 (computed : template_compare_ready_heads (template_constraint_universes Σ) sort_of compare neutral
   (trans_local Γ) (trans t) (trans u) = Some answer) : answer = true.
Proof.
 pose proof (certified_left := ComputationalCertification.computational_derivation_certification wfΣ hInj normal_left _ left).
 pose proof (certified_right := ComputationalCertification.computational_derivation_certification wfΣ hInj normal_right _ right).
 pose proof (not_lambda := template_positive_not_lambda wfΣ hInj left sorted positive).
 assert (opaque_case : declarative_opaque_head Σ Γ t -> answer = true).
 { intro opaque.
   destruct (template_positive_opaque_agreement wfΣ hInj hNorm hComparison left right sorted nonproof positive
     certified_left certified_right opaque converted) as [agreement].
   rw (template_compare_ready_opaque_head _ _ _ _ _ _ _ opaque) in computed.
   exact (neutral_complete _ _ _ _ _ _ left right ready_left ready_right agreement computed). }
 depelim certified_left.
 - apply opaque_case. now apply doh_neutral.
 - eapply (template_compare_ready_left_type_agrees left right normal_left normal_right ready_left ready_right converted);
     [|exact computed].
   exact (type_Sort Σ Γ s0 (typing_wf_local left) (conv_boundary_Sort_wf left)).
 - eapply (template_compare_ready_left_type_agrees left right normal_left normal_right ready_left ready_right converted);
     [|exact computed].
   eapply template_source_head_typing; [exact wfΣ|exact left|constructor].
 - discriminate not_lambda.
 - destruct (inversion_tInd left) as [md [id [context [declared rest]]]].
   eapply (template_compare_ready_left_type_agrees left right normal_left normal_right ready_left ready_right converted);
     [|exact computed].
   exact (template_source_head_typing wfΣ left (head_Ind Σ Γ i u0 args md id declared)).
 - destruct (inversion_tConstruct left) as [md [id [cd [context [declared rest]]]]].
   destruct (template_positive_constructor_agreement wfΣ hInj hNorm hComparison declared left right sorted
     nonproof positive certified_right converted) as [agreement].
   rw template_compare_ready_constructor in computed.
   exact (neutral_complete _ _ _ _ _ _ left right ready_left ready_right agreement computed).
 - apply opaque_case. change (declarative_opaque_head Σ Γ (mkApps (tCoFix mfix idx) [])). apply doh_cofix.
 - apply opaque_case. apply doh_cofix.
Qed.
End PositiveAgreement.
