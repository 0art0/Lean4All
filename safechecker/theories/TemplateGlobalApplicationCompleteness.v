(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Completeness of applications with inductive and constructor heads *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCtxInst PCUICContextSubst
  PCUICAnnotatedSpine PCUICAnnotatedBeta PCUICAnnotatedCumulTyping PCUICClosedTyp
  PCUICConversionBoundary PCUICGlobalEnv PCUICCases PCUICEquality PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComplete.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionComplete TemplateBidirectional
  TemplateAnnotationSearch TemplateAnnotationCompleteness TemplateMetadataCompleteness
  TemplateElaborationCompleteness .
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Fixpoint application_head (raw : Ast.term) : Ast.term :=
  match raw with Ast.tApp head _ => application_head head | _ => raw end.

Lemma application_head_mkApps raw args : application_head (Ast.mkApps raw args) = application_head raw.
Proof. destruct raw, args; reflexivity. Qed.

Section ApplicationOrigin.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotated_head_exposure (Σ)).

Lemma sort_assigned_not_product {Γ t s na sA sB A B}
    (typed : typing Σ Γ t (tSort s)) (function : typing Σ Γ t (tProd na sA sB A B)) : False.
Proof.
  destruct (inferred_product_head wfΣ hInj hNorm typed function
    (exposure_refl Γ (tSort s)) (TypingCertificates.dn_whnf_sort Σ Γ s) eq_refl)
    as [? [? [? [? [? impossible]]]]]. discriminate impossible.
Qed.

Lemma inductive_assigned_not_product {Γ t ind u args na sA sB A B}
    (typed : typing Σ Γ t (tInd ind u args)) (function : typing Σ Γ t (tProd na sA sB A B)) : False.
Proof.
  destruct (inferred_product_head wfΣ hInj hNorm typed function
    (exposure_refl Γ (tInd ind u args)) (TypingCertificates.dn_whnf_ind Σ Γ ind u args) eq_refl)
    as [? [? [? [? [? impossible]]]]]. discriminate impossible.
Qed.
End ApplicationOrigin.

Section ApplicationCompleteness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotated_head_exposure (Σ))

  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Lemma application_head_nonapp raw (canonical : Ast.isApp raw = false) : application_head raw = raw.
Proof. destruct raw; try reflexivity; discriminate canonical. Qed.
End ApplicationCompleteness.
