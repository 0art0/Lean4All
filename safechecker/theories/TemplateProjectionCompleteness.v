(* Distributed under the terms of the MIT license. *)
From MetaRocq.SafeChecker Require Import PCUICEqualityDec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Completeness of projection annotation recovery *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases PCUICEquality
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection
  PCUICWfUniverses PCUICCtxInst PCUICConversionBoundary PCUICGlobalEnv PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComplete PCUICAlphaCase PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateBidirectional
  TemplateAnnotationSearch TemplateAnnotationCompleteness TemplateMetadataCompleteness
  TemplateElaborationCompleteness TemplateCaseCompleteness.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.
From Stdlib Require Import ssreflect ssrbool Logic.Eqdep_dec.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section ProjectionCompleteness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotated_head_exposure (Σ))

  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

(** Records with projections have no indices: their saturated inductive
    telescope consists precisely of their parameters. *)
Lemma projection_parameter_telescope {p md id cd pd}
    (declared : declared_projection Σ p md id cd pd) u :
  ind_telescope md id u = subst_instance u md.(ind_params).
Proof.
  destruct (on_declared_projection declared) as [[_ _] [[[_ projections] _] _]].
  pose proof (empty := on_projs_noidx _ _ _ _ _ _ projections).
  apply length_zero_iff_nil in empty. unfold ind_telescope. now rw empty.
Qed.
End ProjectionCompleteness.
