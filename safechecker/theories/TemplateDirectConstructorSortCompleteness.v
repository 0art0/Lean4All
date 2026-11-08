(* Distributed under the terms of the MIT license. *)
(** Completeness retains comparison of inferred and source argument sorts. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst
  PCUICCtxInst.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts
  TemplateDirectConversionModel TemplateDirectCheck TemplateDirectCheckArguments
  TemplateDirectCheckCasts TemplateDirectCheckRecursive TemplateDirectCheckAcceptance TemplateDirectCheckCompleteness TemplateDirectDeclarationCheck
  TemplateDirectArityCheck TemplateConstructorReadback TemplateIndCheck TemplateEnvWalk
  PCUICConstructorType PCUICTelescopeType TemplateBidirectional.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateDirectConstructorCheck TemplateDirectBlockConstructors TemplateDirectDeclarationCheckCompleteness.
Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (settings : direct_complete_settings Σ).
Local Abbreviation declarations := settings.(direct_complete_declarations).
Local Abbreviation universes := (template_universes Σ).
#[local] Instance constructor_signatures : direct_signature_backend declarations := settings.(direct_complete_signatures).
#[local] Instance constructor_backend : template_split_backend declarations universes := settings.(direct_complete_backend).
Local Abbreviation valid_sort := settings.(direct_complete_sort).
Local Abbreviation valid_instance := settings.(direct_complete_instance).
Local Abbreviation guard := settings.(direct_complete_guard).
Local Abbreviation view := (direct_cast_view declarations valid_instance).
Local Abbreviation context_view := (direct_context_view declarations valid_instance).

Lemma direct_context_complete_sorts Γ Δ (typed : wf_local Σ (Γ ,,, Δ)) :
  exists ss, direct_context declarations universes valid_sort valid_instance guard
    (trans_local Γ) (trans_local Δ) ↦ Some ss /\
    Forall2 (fun s r => leq_sort Σ r s) (map decl_sort Δ) ss.
Proof.
  induction Δ as [|[na b A s] Δ ih].
  - exists []. split; [apply hasdef_ret|constructor].
  - destruct (All_local_env_tip typed) as [tail decl].
    destruct (ih tail) as [ss [computed sameTail]].
    destruct (direct_declaration_complete settings _ _ _ _ _ decl) as [r [checked same]].
    pose proof (erased := proj1 (direct_context_complete settings Γ Δ tail)).
    exists (r :: ss). split.
    + cbn [trans_local map direct_context].
      eapply direct_bind_some; [exact computed|]. rw erased -map_app.
      eapply direct_bind_some; [exact checked|apply hasdef_ret].
    + constructor; assumption.
Qed.

Lemma direct_named_constructor_complete_sorts kn i u params indices args xs s r raw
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
    Some {| direct_constructor_checked := raw; direct_constructor_sorts := ss |} /\
    Forall2 (fun s r => leq_sort Σ r s) (map decl_sort args) ss.
Proof.
  pose proof (args_view := proj1 (direct_context_complete settings params args wfargs)).
  destruct (direct_context_complete_sorts params args wfargs) as [ss [contexts same]].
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
  exists ss. split; [|exact same]. unfold direct_named_constructor.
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

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (settings : direct_complete_settings Σ).
Local Abbreviation declarations := settings.(direct_complete_declarations).
Local Abbreviation universes := (template_universes Σ).
#[local] Instance block_signatures : direct_signature_backend declarations := settings.(direct_complete_signatures).
#[local] Instance block_backend : template_split_backend declarations universes := settings.(direct_complete_backend).

Theorem direct_block_constructor_complete_sorts kn ninds i u params indices cd s r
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
      direct_constructor_sorts := ss |} /\
    Forall2 (fun s r => leq_sort Σ r s) (map decl_sort cd.(cstr_args)) ss.
Proof.
  destruct (direct_named_constructor_complete_sorts settings kn i u params indices cd.(cstr_args)
    cd.(cstr_indices) s r (direct_named_constructor_erasure cd) wfargs wfindices inst
    ltac:(now rw -shape) eq_refl eq_refl ltac:(cbn; now rw shape) ltac:(cbn; symmetry; exact arity))
    as [ss [computed same]].
  exists ss. split; [|exact same]. unfold direct_block_constructor. rw trans_local_length direct_name_constructor_trans.
  eapply direct_bind_some; [exact computed|].
  cbn [direct_constructor_checked direct_constructor_sorts]. rw direct_abstract_constructor_trans.
  apply hasdef_ret.
Qed.
End Completeness.

Section ListCompleteness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (settings : direct_complete_settings Σ).
Local Abbreviation declarations := settings.(direct_complete_declarations).
Local Abbreviation universes := (template_universes Σ).
#[local] Instance list_signatures : direct_signature_backend declarations := settings.(direct_complete_signatures).
#[local] Instance list_backend : template_split_backend declarations universes := settings.(direct_complete_backend).

Theorem direct_block_constructors_complete_sorts kn ninds i u params indices s cds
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
    Forall2 (fun cd data => trans_constructor_body kn ninds #|params| u cd = data.(direct_constructor_checked) /\
      Forall2 (fun s r => leq_sort Σ r s) (map decl_sort cd.(cstr_args)) data.(direct_constructor_sorts)) cds datas.
Proof.
  induction ready as [|cd cds [[[[wfargs inst] [r typed]] shape] arity] ready ih].
  - exists []. split; [apply hasdef_ret|constructor].
  - destruct (direct_block_constructor_complete_sorts settings kn ninds i u params indices cd s r
      wfargs wfindices inst typed shape arity) as [ss [computed same]].
    destruct ih as [datas [tail erased]].
    exists ({| direct_constructor_checked := trans_constructor_body kn ninds #|params| u cd;
      direct_constructor_sorts := ss |} :: datas). split.
    + cbn [map direct_block_constructors].
      eapply direct_bind_some; [exact computed|]. eapply direct_bind_some; [exact tail|apply hasdef_ret].
    + constructor; [now split|exact erased].
Qed.
End ListCompleteness.
