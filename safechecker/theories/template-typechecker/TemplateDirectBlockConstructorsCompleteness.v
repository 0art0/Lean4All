(** Completeness half of TemplateDirectBlockConstructors, kept apart from its soundness half (TO_REVIEW note 53). *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICCtxInst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts TemplateDirectConversionModel TemplateDirectConstructorCheck TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateBlockReadback TemplateIndCheck.
From MetaRocq.TemplatePCUIC Require Import TemplateEnvWalk.
From MetaRocq.SafeChecker Require Import TemplateBidirectional.
From MetaRocq.PCUIC Require Import PCUICConstructorType PCUICTelescopeType.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.
From MetaRocq.SafeChecker Require Import TemplateDirectConstructorCheck TemplateDirectCheckCompleteness TemplateDirectConstructorCheckCompleteness.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (settings : direct_complete_settings Σ).
Local Abbreviation declarations := settings.(direct_complete_declarations).
Local Abbreviation universes := (template_universes Σ).
#[local] Instance block_signatures : direct_signature_backend declarations := settings.(direct_complete_signatures).
#[local] Instance block_backend : template_split_backend declarations universes := settings.(direct_complete_backend).

Theorem direct_block_constructor_complete kn ninds i u params indices cd s r
    (wfargs : wf_local Σ (params ,,, cd.(cstr_args)))
    (wfindices : wf_local Σ (params ,,, indices))
    (inst : ctx_inst (typing Σ) (params ,,, cd.(cstr_args)) cd.(cstr_indices)
      (List.rev (lift_context #|cd.(cstr_args)| 0 indices)))
    (typed : typing Σ [] cd.(cstr_type) (tSort r))
    (shape : cd.(cstr_type) = cstr_canonical u kn i params cd.(cstr_args) cd.(cstr_indices) s)
    (arity : context_assumptions cd.(cstr_args) = cd.(cstr_arity)) :
  exists ss, direct_block_constructor declarations universes
    settings.(direct_complete_sort) settings.(direct_complete_instance) settings.(direct_complete_guard)
    kn ninds i u (trans_local params) (trans_local indices) (trans_constructor_body kn ninds #|params| u cd) ↦
    Some {| direct_constructor_checked := trans_constructor_body kn ninds #|params| u cd;
      direct_constructor_sorts := ss |}.
Proof.
  destruct (direct_named_constructor_complete settings kn i u params indices cd.(cstr_args)
    cd.(cstr_indices) s r (direct_named_constructor_erasure cd) wfargs wfindices inst
    ltac:(now rw -shape) eq_refl eq_refl ltac:(cbn; now rw shape) ltac:(cbn; symmetry; exact arity))
    as [ss computed].
  exists ss. unfold direct_block_constructor. rw trans_local_length direct_name_constructor_trans.
  eapply direct_bind_some; [exact computed|].
  cbn [direct_constructor_checked direct_constructor_sorts]. rw direct_abstract_constructor_trans.
  apply hasdef_ret.
Qed.
End Completeness.

Section ListCompleteness.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (settings : direct_complete_settings Σ).
Local Abbreviation declarations := settings.(direct_complete_declarations).
Local Abbreviation universes := (template_universes Σ).
#[local] Instance list_signatures : direct_signature_backend declarations := settings.(direct_complete_signatures).
#[local] Instance list_backend : template_split_backend declarations universes := settings.(direct_complete_backend).

Theorem direct_block_constructors_complete kn ninds i u params indices s cds
    (wfindices : wf_local Σ (params ,,, indices))
    (ready : All (fun cd => wf_local Σ (params ,,, cd.(cstr_args)) *
      ctx_inst (typing Σ) (params ,,, cd.(cstr_args)) cd.(cstr_indices)
        (List.rev (lift_context #|cd.(cstr_args)| 0 indices)) *
      (∑ r, typing Σ [] cd.(cstr_type) (tSort r)) *
      (cd.(cstr_type) = cstr_canonical u kn i params cd.(cstr_args) cd.(cstr_indices) s) *
      (context_assumptions cd.(cstr_args) = cd.(cstr_arity))) cds) :
  exists datas, direct_block_constructors declarations universes
    settings.(direct_complete_sort) settings.(direct_complete_instance) settings.(direct_complete_guard)
    kn ninds i u (trans_local params) (trans_local indices)
    (map (trans_constructor_body kn ninds #|params| u) cds) ↦ Some datas /\
    map direct_constructor_checked datas = map (trans_constructor_body kn ninds #|params| u) cds.
Proof.
  induction ready as [|cd cds [[[[wfargs inst] [r typed]] shape] arity] ready ih].
  - exists []. split; [apply hasdef_ret|reflexivity].
  - destruct (direct_block_constructor_complete settings kn ninds i u params indices cd s r
      wfargs wfindices inst typed shape arity) as [ss computed].
    destruct ih as [datas [tail erased]].
    exists ({| direct_constructor_checked := trans_constructor_body kn ninds #|params| u cd;
      direct_constructor_sorts := ss |} :: datas). split.
    + cbn [map direct_block_constructors].
      eapply direct_bind_some; [exact computed|]. eapply direct_bind_some; [exact tail|apply hasdef_ret].
    + cbn [map direct_constructor_checked]. now rw erased.
Qed.
End ListCompleteness.
