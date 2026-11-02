(* Distributed under the terms of the MIT license. *)
From MetaRocq.SafeChecker Require Import PCUICEqualityDec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Completeness of case annotation recovery components *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases PCUICEquality
  PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICAnnotatedBeta PCUICWfUniverses PCUICCtxInst
  PCUICConversionBoundary PCUICGlobalEnv PCUICContextSubst PCUICAnnotatedTypingBoundary PCUICLiftSubst PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete
  PCUICComputationalNormalSound PCUICAlphaCase PCUICNormalSound.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp PCUICContextConversionTyp PCUICWeakeningTyp PCUICSubstCongr PCUICClosedTyp.
From MetaRocq.PCUIC Require Import PCUICCaseInstantiation PCUICSubslet PCUICSubstitution.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require Import PCUICCaseParameters PCUICSafeConversionView TemplateBidirectional TemplateAnnotationSearch
  TemplateCaseTyping TemplateAnnotationCompleteness TemplateMetadataCompleteness TemplateElaborationCompleteness
   TemplateGlobalApplicationCompleteness.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Logic.Eqdep_dec.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section BranchCertificateChecking.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotated_head_exposure (Σ)).

(** Once the canonical constructor has the declaration's instantiated
    conclusion, the motive argument walk is obtained from that conclusion's
    inductive argument walk. No typing of the generated branch result type
    is required. *)
Lemma reconstructed_branch_spine {Γ ci md id p Δ indices c}
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (shape : wf_predicate md id p)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (hwPredicate : wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p))
    (hwΔ : wf_local Σ (Γ ,,, Δ))
    (conclusion : typing Σ (Γ ,,, Δ)
      (tInd ci.(ci_ind) p.(puinst) (map (lift0 #|Δ|) p.(pparams) ++ indices))
      (tSort id.(ind_sort)@[p.(puinst)]))
    (constructor : typing Σ (Γ ,,, Δ) c
      (tInd ci.(ci_ind) p.(puinst) (map (lift0 #|Δ|) p.(pparams) ++ indices))) :
    ctx_inst (typing Σ) (Γ ,,, Δ) (indices ++ [c])
      (List.rev (lift_context #|Δ| 0 (case_predicate_context ci.(ci_ind) md id p))).
Proof.
  pose (lifted := {| puinst := p.(puinst); pparams := map (lift0 #|Δ|) p.(pparams);
    pcontext := p.(pcontext); preturn := tRel 0; psort := p.(psort); pindices := indices |}).
  assert (lifted_shape : wf_predicate md id lifted).
  { destruct shape as [parameters names]. split; [now cbn; rw length_map|exact names]. }
  assert (context : case_predicate_context ci.(ci_ind) md id lifted =
    lift_context #|Δ| 0 (case_predicate_context ci.(ci_ind) md id p)).
  { symmetry. exact (lift_recovered_predicate_context wfΣ #|Δ| declared shape). }
  assert (hwLifted : wf_local Σ ((Γ ,,, Δ) ,,, case_predicate_context ci.(ci_ind) md id lifted)).
  { rw context. exact (weakening_wf_local (wfΣ := wfΣ) hwPredicate hwΔ). }
  rw -context.
  exact (predicate_ctx_inst (wfΣ := wfΣ) (p := lifted) hwΔ declared lifted_shape instance
    hwLifted cache (typed_inductive_arguments wfΣ declared conclusion) constructor).
Qed.
End BranchCertificateChecking.

Section EventualBranches.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (settings : validation_settings Σ)
  (infer : nat -> forall Γ, ∥ wf_local Σ Γ ∥ -> forall raw,
    option (inferred_term (Σ := Σ) Γ raw)).
Local Abbreviation hInj := settings.(validation_injectivity).
Local Abbreviation hNorm := settings.(validation_normalization).
Local Abbreviation hComparison := settings.(validation_comparison_injectivity).
Local Abbreviation normalize := settings.(validation_normalizer).

End EventualBranches.
