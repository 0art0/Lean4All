(** Completeness half of TemplateStagedConstructorCheck, kept apart from its soundness half (TO_REVIEW note 53). *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst UniversesDec Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICSubstitution PCUICConversionBoundary PCUICUnivSubst PCUICCtxInst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICUnivSubstitutionConv.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts TemplateDirectConversionModel TemplateDirectConstructorCheck TemplateDirectCheck TemplateDirectCheckEliminations TemplateStaged.
From MetaRocq.PCUIC Require Import PCUICConstructorType PCUICTelescopeType.
From MetaRocq.SafeChecker Require Import TemplateDirectCheckCompleteness.
From MetaRocq.TemplatePCUIC Require Import TemplateEnvWalk.
From MetaRocq.SafeChecker Require Import TemplateBidirectional.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SafeChecker Require TemplateStagedDirectCheckCompleteness.
From MetaRocq.SafeChecker Require Import TemplateDirectCheckCompleteness.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.
From MetaRocq.SafeChecker Require Import TemplateDirectConstructorCheck TemplateDirectCheckCompleteness TemplateDirectConstructorCheckCompleteness TemplateStagedDirectCheckCompleteness.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) {hretroW : RetroknowledgeWellformed Σ}
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) ds
  (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds)
  (valid_sort : sort -> bool) (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (sound_guard : direct_recursive_guard_spec (Σ := Σ) guard)
  (complete_guard : direct_recursive_guard_complete (Σ := Σ) guard).

Theorem check_template_staged_named_constructor_complete kn i u params indices args xs s r raw
    (wfargs : wf_local Σ (params ,,, args)) (wfindices : wf_local Σ (params ,,, indices))
    (inst : ctx_inst (typing Σ) (params ,,, args) xs (List.rev (lift_context #|args| 0 indices)))
    (typed : typing Σ [] (cstr_canonical u kn i params args xs s) (tSort r))
    (rawargs : raw.(Ast.Env.cstr_args) = trans_local args)
    (rawindices : raw.(Ast.Env.cstr_indices) = map trans xs)
    (rawtype : raw.(Ast.Env.cstr_type) = trans (cstr_canonical u kn i params args xs s))
    (rawarity : raw.(Ast.Env.cstr_arity) = context_assumptions args) certificate :
  exists ss, check_template_staged_named_constructor ds (global_ext_levels Σ) Σ Σ.1.(PCUICEnvironment.retroknowledge) valid_sort guard
    kn i u (trans_local params) (trans_local indices) raw certificate =
    Some {| direct_constructor_checked := raw; direct_constructor_sorts := ss |}.
Proof.
  pose (settings := TemplateStagedDirectCheckCompleteness.staged_direct_settings wfΣ hInj hHeads hNorm hComparison
    ds translated valid_sort sorts guard sound_guard complete_guard).
  destruct (direct_named_constructor_complete settings kn i u params indices args xs s r raw
    wfargs wfindices inst typed rawargs rawindices rawtype rawarity) as [ss computed].
  exists ss. try unfold check_template_staged_named_constructor; try (match goal with |- value _ ?d = _ => generalize d end); try unfold staged_named_constructor; try unfold staged_prepared_named_constructor; try rw (staged_quot_names_translated _ _ translated); try intro hdom. exact (proj1 (hasdef_equiv _ _ _) computed).
Qed.
End Completeness.
