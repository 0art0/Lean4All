(** Completeness half of [TemplateGuardSpecification] (TO_REVIEW note 53):
    it states the Template guard against the completeness contract of the
    direct checker, which waits on the cumulativity comparison. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateStagedEnvironment
  TemplateDirectInductiveCheck TemplateDirectCheckRecursive TemplateDirectCheckAcceptanceHelpers
  TemplateRecursiveWellformed TemplateGuardSpecification.
Set Default Goal Selector "!".

Section Consequences.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {tgc : TemplateGuardChecker} {tgco : TemplateGuardCoincide} {tgob : TemplateGuardObligations}
  (Σ : global_env_ext) ds (translated : staged_declarations_translation Σ.1.(declarations) ds)
  (wfΣ : wf Σ).

Lemma template_guard_complete :
  direct_recursive_guard_complete (Σ := Σ)
    (template_recursive_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds).
Proof.
  intros is_cofix Γ mfix wfΓ types bodies guarded.
  apply Bool.andb_true_iff. destruct is_cofix; destruct guarded as [guarded wellformed]; split.
  - exact (proj2 (template_guard_coincides Σ ds true Γ mfix translated) guarded).
  - exact (direct_wf_cofixpoint_complete wfΣ translated types wellformed).
  - exact (proj2 (template_guard_coincides Σ ds false Γ mfix translated) guarded).
  - exact (direct_wf_fixpoint_complete wfΣ translated types wellformed).
Qed.

End Consequences.
