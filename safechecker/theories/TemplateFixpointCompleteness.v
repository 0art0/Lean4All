(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Completeness of recursive definition reconstruction *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases PCUICEquality PCUICLiftSubst
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICConversionBoundary PCUICAlphaAdmissible
  PCUICGuardSpecification PCUICClosedTyp.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateBidirectional TemplateRecursiveTyping
  TemplateAnnotationSearch TemplateAnnotationCompleteness TemplateMetadataCompleteness TemplateElaborationCompleteness
  TemplateCaseCompleteness.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast TemplateBasicAst.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotated_head_exposure (Σ))

  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Definition recursive_wellformed kind ds : bool :=
  match kind with Fix => wf_fixpoint Σ ds | CoFix => wf_cofixpoint Σ ds end.

(** These hypotheses concern the kernel's abstract guard and its syntactic
    recursive-block checks. They supply neither typing nor search success.
    This readback-only premise is too strong for general guarded recursion:
    [TemplateRecursiveCompatibilityTests] proves that it excludes guarded
    cofix blocks with a saturated, nonempty inductive result. Equal erasures
    also admit an unsaturated application, rejected by [check_one_cofix].
    [PCUICRecursiveSkeleton] proves the syntactic transport with matching
    computational skeletons instead. The completeness results below remain
    conditional on this premise; they do not establish its realizability. *)
Definition annotation_recursive_compatibility : Type :=
  forall kind Γ Γ' raw ds out,
    conv_ctx Σ Γ' Γ ->
    All2 definition_readback raw (map translate_definition ds) ->
    All2 definition_readback raw (map translate_definition out) ->
    guard kind Σ Γ ds -> recursive_wellformed kind ds ->
    guard kind Σ Γ' out * recursive_wellformed kind out.

End Completeness.
