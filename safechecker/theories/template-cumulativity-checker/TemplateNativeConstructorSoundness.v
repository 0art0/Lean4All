(* Distributed under the terms of the MIT license. *)
(** Congruence for observed constructor data. No imported identifier is used
    as evidence of an operation's behavior. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICGuardSpecification PCUICWeakeningEnvTyp PCUICAnnotatedTypingBoundary
  PCUICConversionBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionSimulations TemplateConversionFoundations TemplateConversionEnvironmentModel.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversionSoundness
  UntypedNeutralSoundness UntypedRelevance UntypedConversionStepSoundness
  UntypedConversion.
Import ListNotations TemplateConversionFoundations.TemplateConversionEnvironment.
Set Default Goal Selector "!".
Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ)
 (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma native_observed_constructor_congruence Γ' left right i k u args args' :
 AstUtils.decompose_app left = (Ast.tConstruct i k u,args) ->
 AstUtils.decompose_app right = (Ast.tConstruct i k u,args') ->
 Forall2 (fun a b => comparison_sound (Σ:=Σ) Γ' a b (Some true)) args args' ->
 comparison_sound (Σ:=Σ) Γ' left right (Some true).
Proof.
 intros shapeL shapeR pairs _ Γ t v context erasedL erasedR.
 intros A B typedL typedR comparable.
 destruct (template_trans_constructor_inv wfΣ hInj hNorm typedL
   ltac:(rewrite <- erasedL; exact shapeL)) as [xs [-> exs]].
 destruct (template_trans_constructor_inv wfΣ hInj hNorm typedR
   ltac:(rewrite <- erasedR; exact shapeR)) as [ys [-> eys]].
 rewrite <- exs, <- eys in pairs.
 apply Forall2_map_inv in pairs.
 eapply (constructor_nodes_convertible wfΣ hInj hHeads hNorm hComparison).
 - eapply Forall2_All2; [|exact (fun _ _ shape => shape)]. eapply Forall2_impl; [exact pairs|].
   intros x y accepted. exact (accepted eq_refl Γ x y context eq_refl eq_refl).
 - exact typedL.
 - exact typedR.
Qed.

Lemma native_observed_heads_congruence {declarations}
 (view : template_environment_view Σ declarations) Γ' left right headL headR :
 Untyped.template_relevance declarations Γ' left = Some Relevant ->
 Untyped.template_relevance declarations Γ' right = Some Relevant ->
 whnf_sound (Σ:=Σ) Γ' left (Some headL) ->
 whnf_sound (Σ:=Σ) Γ' right (Some headR) ->
 comparison_sound (Σ:=Σ) Γ' headL headR (Some true) ->
 comparison_sound (Σ:=Σ) Γ' left right (Some true).
Proof.
 intros relL relR normalL normalR heads _ Γ t u context erasedL erasedR.
 intros A B typedL typedR comparable.
 destruct (annotated_typing_boundary (wfΣ:=wfΣ) typedL) as [sA sortedA].
 destruct (annotated_typing_boundary (wfΣ:=wfΣ) typedR) as [sB sortedB].
 assert (relevantA : Sort.is_sprop sA = false).
 { rewrite context, erasedL in relL.
   rewrite (relevance_typed_view wfΣ hInj hNorm view Γ t A typedL sA sortedA) in relL.
   rewrite relevance_of_sort_eq in relL.
   destruct (Sort.is_sprop sA); [discriminate|reflexivity]. }
 assert (relevantB : Sort.is_sprop sB = false).
 { rewrite context, erasedR in relR.
   rewrite (relevance_typed_view wfΣ hInj hNorm view Γ u B typedR sB sortedB) in relR.
   rewrite relevance_of_sort_eq in relR.
   destruct (Sort.is_sprop sB); [discriminate|reflexivity]. }
 destruct (normalL Γ t A sA context erasedL typedL sortedA relevantA headL eq_refl)
   as [[t0 [erased0 convertedL]]].
 destruct (normalR Γ u B sB context erasedR typedR sortedB relevantB headR eq_refl)
   as [[u0 [erased1 convertedR]]].
 pose proof (typed0 := (conv_typing wfΣ _ _ _ _ convertedL).2).
 pose proof (typed1 := (conv_typing wfΣ _ _ _ _ convertedR).2).
 eapply (comparable_join_conversions wfΣ hInj hNorm comparable
    typedL typedR convertedL convertedR).
 exact (heads eq_refl Γ t0 u0 context (eq_sym erased0) (eq_sym erased1)
   A B typed0 typed1 comparable).
Qed.
End Soundness.
