(** Completeness half of TemplateDirectConstructorCheck, kept apart from its soundness half (TO_REVIEW note 53). *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst
  PCUICCtxInst.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts TemplateDirectConversionModel TemplateDirectCheck TemplateDirectCheckApplication TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateDirectDeclarationCheck TemplateDirectArityCheck TemplateConstructorReadback TemplateIndCheck.
From MetaRocq.TemplatePCUIC Require Import TemplateEnvWalk.
From MetaRocq.PCUIC Require Import PCUICConstructorType PCUICTelescopeType.
From MetaRocq.SafeChecker Require Import TemplateBidirectional.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.
From MetaRocq.SafeChecker Require Import TemplateDirectConstructorCheck TemplateDirectCheckCompleteness TemplateDirectDeclarationCheckCompleteness TemplateDirectArityCheckCompleteness.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (settings : direct_complete_settings Σ).
Local Abbreviation declarations := settings.(direct_complete_declarations).
Local Abbreviation universes := (template_universes Σ).
#[local] Instance constructor_signatures : direct_signature_backend declarations := settings.(direct_complete_signatures).
#[local] Instance constructor_backend : template_split_backend declarations universes := settings.(direct_complete_backend).
Local Abbreviation valid_sort := settings.(direct_complete_sort).
Local Abbreviation valid_instance := settings.(direct_complete_instance).
Local Abbreviation guard := settings.(direct_complete_guard).
Local Abbreviation view := (direct_cast_view declarations valid_instance).
Local Abbreviation context_view := (direct_context_view declarations valid_instance).

Lemma direct_named_constructor_complete kn i u params indices args xs s r raw
    (wfargs : wf_local Σ (params ,,, args))
    (wfindices : wf_local Σ (params ,,, indices))
    (inst : ctx_inst (typing Σ) (params ,,, args) xs (List.rev (lift_context #|args| 0 indices)))
    (typed : typing Σ [] (cstr_canonical u kn i params args xs s) (tSort r))
    (rawargs : raw.(Ast.Env.cstr_args) = trans_local args)
    (rawindices : raw.(Ast.Env.cstr_indices) = map trans xs)
    (rawtype : raw.(Ast.Env.cstr_type) = trans (cstr_canonical u kn i params args xs s))
    (rawarity : raw.(Ast.Env.cstr_arity) = context_assumptions args) :
  exists ss, direct_named_constructor declarations universes valid_sort valid_instance guard
      kn i u (trans_local params) (trans_local indices) raw ↦
    Some {| direct_constructor_checked := raw; direct_constructor_sorts := ss |}.
Proof.
  destruct (direct_context_complete settings params args wfargs) as [args_view [ss contexts]].
  assert (ready : All (fun a => {A & direct_ready_at settings (params ,,, args) a A}) xs).
  { clear -gcc settings inst.
    induction inst as [|na sort A a ts Δ ha tail ih|na sort b A ts Δ tail ih].
    - constructor.
    - constructor; [exact (A; template_direct_terms_ready settings ha)|exact ih].
    - exact ih. }
  pose proof (indices_view := direct_ready_views settings ready).
  pose proof (type_view := direct_cast_view_typed_erasure settings typed).
  assert (wfcheck : wf_local Σ ((params ,,, args) ,,,
    List.rev (subst_telescope [] 0 (List.rev (lift_context #|args| 0 indices))))).
  { rw subst_telescope_empty List.rev_involutive.
    exact (weakening_wf_local (wfΣ := settings.(direct_complete_environment)) wfindices wfargs). }
  pose proof (arguments := direct_arguments_accepts settings.(direct_complete_environment)
    settings.(direct_complete_injectivity) (direct_complete_heads settings) settings.(direct_complete_normalization)
    settings.(direct_complete_comparison) settings.(direct_complete_translation) settings.(direct_complete_conversion)
    _ _ [] _ _ wfcheck ltac:(now rw subst_telescope_empty)
    (direct_ready_arguments settings ready)).
  destruct (direct_sort_accepts settings.(direct_complete_environment)
    settings.(direct_complete_injectivity) (direct_complete_heads settings) settings.(direct_complete_normalization)
    settings.(direct_complete_comparison) settings.(direct_complete_translation) settings.(direct_complete_conversion)
    _ _ _ _ typed (template_direct_infer_terms_complete settings typed).2)
    as [sort [sorted rest]].
  exists ss. unfold direct_named_constructor.
  eapply direct_bind_some; [now rw rawargs|].
  rw rawargs args_view rawarity.
  change (template_assumptions (trans_local args)) with (direct_context_assumptions (trans_local args)).
  rw direct_context_assumptions_trans eqb_refl.
  eapply direct_bind_some.
  - rw trans_local_length direct_lift_context_trans -map_rev -map_app rawindices.
    exact arguments.
  - eapply direct_bind_some; [now rw rawtype|].
    rw rawtype type_view rawindices indices_view (template_constructor_type_trans _ _ _ _ _ _ s) eqb_refl.
    replace {| Ast.Env.cstr_name := raw.(Ast.Env.cstr_name); Ast.Env.cstr_args := trans_local args;
      Ast.Env.cstr_indices := map trans xs; Ast.Env.cstr_type := trans (cstr_canonical u kn i params args xs s);
      Ast.Env.cstr_arity := context_assumptions args |} with raw.
    + apply hasdef_ret.
    + rw -rawargs -rawindices -rawtype -rawarity. now destruct raw.
Qed.
End Completeness.
