(** Completeness half of TemplateStagedBlockConstructors, kept apart from its soundness half (TO_REVIEW note 53). *)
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
From MetaRocq.SafeChecker Require Import TemplateDirectConstructorCheck TemplateDirectCheckCompleteness TemplateDirectBlockConstructorsCompleteness TemplateStagedConstructorCheckCompleteness TemplateStagedDirectCheckCompleteness.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) {hretroW : RetroknowledgeWellformed Σ}
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) ds
  (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds)
  (valid_sort : sort -> bool) (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (sound_guard : direct_recursive_guard_spec (Σ := Σ) guard)
  (complete_guard : direct_recursive_guard_complete (Σ := Σ) guard).

Theorem check_template_staged_block_constructors_complete kn ninds i u params indices s cds
    (wfindices : wf_local Σ (params ,,, indices))
    (ready : All (fun cd => wf_local Σ (params ,,, cd.(cstr_args)) *
      ctx_inst (typing Σ) (params ,,, cd.(cstr_args)) cd.(cstr_indices)
        (List.rev (lift_context #|cd.(cstr_args)| 0 indices)) *
      (∑ r, typing Σ [] cd.(cstr_type) (tSort r)) *
      (cd.(cstr_type) = cstr_canonical u kn i params cd.(cstr_args) cd.(cstr_indices) s) *
      (context_assumptions cd.(cstr_args) = cd.(cstr_arity))) cds) certificate :
  exists datas, check_template_staged_block_constructors ds (global_ext_levels Σ) Σ Σ.1.(PCUICEnvironment.retroknowledge) valid_sort guard
    kn ninds i u (trans_local params) (trans_local indices)
    (map (trans_constructor_body kn ninds #|params| u) cds) certificate = Some datas /\
    map direct_constructor_checked datas = map (trans_constructor_body kn ninds #|params| u) cds.
Proof.
  pose (settings := TemplateStagedDirectCheckCompleteness.staged_direct_settings wfΣ hInj hHeads hNorm hComparison
    ds translated valid_sort sorts guard sound_guard complete_guard).
  destruct (direct_block_constructors_complete settings kn ninds i u params indices s cds wfindices ready)
    as [datas [computed erased]].
  exists datas. split; [|exact erased]. try unfold check_template_staged_block_constructors; try (match goal with |- value _ ?d = _ => generalize d end); try unfold staged_block_constructors; try unfold staged_prepared_block_constructors; try rw (staged_quot_names_translated _ _ translated); try intro hdom. exact (proj1 (hasdef_equiv _ _ _) computed).
Qed.
End Completeness.
