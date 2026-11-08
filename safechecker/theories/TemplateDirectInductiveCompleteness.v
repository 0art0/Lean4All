(* Distributed under the terms of the MIT license. *)
(** Completed declarations in the ordinary-positivity fragment are accepted
    without recovering annotations. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICCtxInst.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivityCorrectness PCUICConstructorType.
From MetaRocq.SafeChecker Require Import TemplateDirectInductiveAssembly TemplateDirectInductiveCheck
  TemplateDirectInductiveMetadata TemplateDirectInductiveTyping TemplateDirectInductiveCorrectness
  TemplateDirectArityCheck TemplateDirectEnvCheck TemplateDirectEnvCheckCompleteness TemplateEnvUniverses TemplateStagedEnvironment
  TemplateDirectConstructorSortCompleteness TemplateDirectInductiveSortTransport
  TemplateDirectInductiveSorts TemplateDirectProjectionFields TemplateDirectBlockPositivity
  TemplateDirectConstructorCheck TemplateDirectBlockConstructors TemplateDirectCheck
  TemplateDirectCheckRecursive TemplateDirectCheckAcceptanceHelpers TemplateDirectCheckCompleteness TemplateStagedDirectCheck TemplateDirectConversionModel
  TemplateConversionEnvironmentModel
  TemplateConstructorCompleteness TemplateConstructorSortCompleteness TemplateIndCheck PCUICTelescopeType PCUICConstructorType.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SafeChecker Require TemplateStagedDirectCheckCompleteness.
From MetaRocq.SafeChecker Require Import TemplateDirectArityCheckCompleteness.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** The executable positivity checker still implements ordinary positivity.
    Its completeness statement therefore names that supported fragment; typing
    itself also admits nested containers. *)
Definition direct_ordinary_positivity (Σ : global_env_ext) kn md :=
  Alli (fun i body => All (fun cd => positive_cstr Σ kn md i [] cd.(cstr_type))
    body.(ind_ctors)) 0 md.(ind_bodies).

Section Bodies.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (Σ : global_env_ext) kn md
  (wfΣ : wf Σ) {hretroW : RetroknowledgeWellformed Σ} (wfAr : wf (arities_env Σ kn md))
  (own : md.(ind_universes) = Σ.2)
  (hInj : Property1 (arities_env Σ kn md)) (hHeads : DeclarativeNeutralInjectivity (arities_env Σ kn md))
  (hNorm : TypingCertificates.DeepNormalizationIn (arities_env Σ kn md))
  (hComparison : DeclarativeComparisonInjectivity (arities_env Σ kn md))
  ds (translated : staged_declarations_translation (arities_env Σ kn md).1.(declarations) ds).
Local Definition view := @direct_environment_view _ _ _ _ (staged_direct_environment_contract wfAr ds translated).

Lemma direct_finish_constructor_metadata_complete i body raw datas
    (valid : on_ind_body (lift_typing typing) Σ kn md i body)
    (erased : trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) body = Some raw)
    (same : Forall2 (fun cd data => trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)|
        (abstract_ind_instance md) cd = data.(direct_constructor_checked) /\
      Forall2 (direct_sort_below (arities_env Σ kn md)) (map decl_sort cd.(cstr_args)) data.(direct_constructor_sorts)) body.(ind_ctors) datas) :
  direct_finish_constructor_metadata Σ kn (trans_mutual_signature md) i
    (trans_inductive_signature body) raw datas true ↦ Some raw.
Proof.
  assert (sorts : direct_block_sorts kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md)
      Σ body.(ind_kelim) datas md.(ind_finite) body.(ind_sort) = true).
  { eapply direct_block_sorts_complete_below; [exact same|].
    rw (source_constructor_sorts _ _ _ _ _ _ _ _ (onConstructors valid)). exact (ind_sorts valid). }
  assert (names : map (fun data => direct_name_constructor kn #|md.(ind_bodies)| #|md.(ind_params)|
      (abstract_ind_instance md) data.(direct_constructor_checked)) datas = map direct_named_constructor_erasure body.(ind_ctors)).
  { clear -same. induction same as [|cd data cds datas [encoded _] same ih]; cbn; [reflexivity|].
    now rw -encoded direct_name_constructor_trans ih. }
  assert (projections : direct_block_projections kn #|md.(ind_bodies)| i (abstract_ind_instance md) md.(ind_npars)
    (trans_local md.(ind_params)) (trans_local body.(ind_indices)) body.(ind_kelim) md.(ind_finite) datas
    (map trans_projection_body body.(ind_projs)) = true).
  { unfold direct_block_projections. rw trans_local_length names.
    exact (direct_projections_complete md body kn i body.(ind_indices) (onProjections valid)). }
  assert (fields : map direct_constructor_checked datas =
    map (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md)) body.(ind_ctors)).
  { clear -same. induction same as [|cd data cds datas [encoded _] same ih]; cbn; [reflexivity|]. now rw -encoded ih. }
  unfold trans_one_ind_body in erased. destruct body.(ind_kelim) as [kelim|] eqn:elimination; [|discriminate].
  cbn in erased. injection erased as <-.
  unfold direct_finish_constructor_metadata, direct_prepared_finish_constructor_metadata.
  cbv beta iota zeta delta [TemplateDirectInductiveCheck.ninds TemplateDirectInductiveCheck.params TemplateDirectInductiveCheck.u
    TemplateDirectInductiveCheck.arities trans_mutual_signature trans_inductive_signature signature_bodies signature_params signature_universes
    signature_finite signature_npars signature_sort signature_indices].
  rw ?length_map ?trans_local_length.
  fold (abstract_ind_instance md).
  rw ?elimination in sorts, projections. cbn. unfold direct_block_sorts in sorts. rw sorts projections.
  unfold direct_finished_body, trans_inductive_signature. cbn. rw fields. apply hasdef_ret.
Qed.

Lemma direct_finish_constructor_checks_complete i body raw datas
    (valid : on_ind_body (lift_typing typing) Σ kn md i body)
    (ordinary : All (fun cd => positive_cstr Σ kn md i [] cd.(cstr_type)) body.(ind_ctors))
    (erased : trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) body = Some raw)
    (same : Forall2 (fun cd data => trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)|
        (abstract_ind_instance md) cd = data.(direct_constructor_checked) /\
      Forall2 (direct_sort_below (arities_env Σ kn md)) (map decl_sort cd.(cstr_args)) data.(direct_constructor_sorts)) body.(ind_ctors) datas) :
  direct_finish_constructor_checks ds Σ kn (trans_mutual_signature md) i
    (trans_inductive_signature body) raw datas ↦ Some raw.
Proof.
  assert (typed : All (fun cd => (∑ s, typing (arities_env Σ kn md) [] cd.(cstr_type) (tSort s)) *
      constructor_spine_shaped cd.(cstr_type)) body.(ind_ctors)).
  { pose proof (constructors := onConstructors valid). clear -constructors.
    induction constructors as [|cd us cds sortss formed rest ih]; [constructor|].
    constructor; [|exact ih]. destruct (on_ctype formed) as [_ [s [typed _]]]. split; [now exists s|].
    rw (cstr_eq formed). unfold cstr_canonical.
    apply constructor_spine_shaped_it_mkProd_or_LetIn, constructor_spine_shaped_it_mkProd_or_LetIn. exact I. }
  assert (inputs : ∥ All2 (direct_positive_constructor_input (arities_env Σ kn md)
    kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md)) body.(ind_ctors) datas ∥).
  { clear -typed same. induction same as [|cd data cds datas [encoded sorts] same ih]; [apply sq; constructor|].
    destruct (ih (TemplateDirectBlockPositivity.All_tl typed)) as [tail]. apply sq. constructor; [|exact tail].
    split; [split; [exact (TemplateDirectBlockPositivity.All_hd typed).1|exact encoded]|exact (TemplateDirectBlockPositivity.All_hd typed).2]. }
  destruct inputs as [inputs].
  assert (positive : All (fun cd => positive_cstr (arities_env Σ kn md) kn md i [] cd.(cstr_type)) body.(ind_ctors)).
  { clear -ordinary wfAr.
    induction ordinary as [|cd cds positive rest ih]; [constructor|].
    constructor; [|exact ih]. eapply positive_cstr_red_impl; [|exact positive].
    intros Γ t u reduction. destruct Σ as [env universes]. eapply weakening_env_positivity_reduction;
      [exact wfAr|apply extends_add_global_decl|exact reduction]. }
  pose proof (positivity := direct_block_positivity_complete wfAr hInj hHeads hNorm view kn md
    #|md.(ind_bodies)| #|md.(ind_params)| i _ _ inputs positive).
  unfold direct_finish_constructor_checks, direct_prepared_finish_constructor_checks.
  cbv beta iota zeta delta [TemplateDirectInductiveCheck.ninds TemplateDirectInductiveCheck.params TemplateDirectInductiveCheck.u
    TemplateDirectInductiveCheck.arities trans_mutual_signature trans_inductive_signature signature_bodies signature_params signature_universes].
  rw ?length_map ?trans_local_length (direct_arities_signature_counts Σ kn md (direct_arities_formation Σ kn md own wfAr)).
  fold (abstract_ind_instance md). eapply hasdef_bind with(w:=true); [exact positivity|].
  exact(direct_finish_constructor_metadata_complete i body raw datas valid erased same).
Qed.

Context (valid_sort : sort -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort (arities_env Σ kn md) s)
  guard (guarded : direct_recursive_guard_spec (Σ := arities_env Σ kn md) guard)
  (complete_guard : direct_recursive_guard_complete (Σ := arities_env Σ kn md) guard).
Local Definition settings := TemplateStagedDirectCheckCompleteness.staged_direct_settings wfAr hInj hHeads hNorm hComparison ds translated valid_sort sorts guard guarded complete_guard.

Theorem direct_inductive_body_complete i body raw
    (selected : nth_error md.(ind_bodies) i = Some body)
    (valid : on_ind_body (lift_typing typing) Σ kn md i body)
    (ordinary : All (fun cd => positive_cstr Σ kn md i [] cd.(cstr_type)) body.(ind_ctors))
    (erased : trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) body = Some raw) :
  direct_inductive_body ds (global_ext_levels (arities_env Σ kn md)) (arities_env Σ kn md) (arities_env Σ kn md).1.(retroknowledge)
    valid_sort guard kn (trans_mutual_signature md) i (trans_inductive_signature body) raw ↦ Some raw.
Proof.
  destruct (direct_pending_metadata Σ kn md wfΣ wfAr own i body selected) as [metadata].
  assert (ready : All (fun cd => wf_local (arities_env Σ kn md) (md.(ind_params) ,,, cd.(cstr_args)) *
      ctx_inst (typing (arities_env Σ kn md)) (md.(ind_params) ,,, cd.(cstr_args)) cd.(cstr_indices)
        (List.rev (lift_context #|cd.(cstr_args)| 0 body.(ind_indices))) *
      (∑ r, typing (arities_env Σ kn md) [] cd.(cstr_type) (tSort r)) *
      (cd.(cstr_type) = cstr_canonical (abstract_ind_instance md) kn i md.(ind_params) cd.(cstr_args) cd.(cstr_indices) body.(ind_sort)) *
      (context_assumptions cd.(cstr_args) = cd.(cstr_arity))) body.(ind_ctors)).
  { pose proof (constructors := onConstructors valid). clear -constructors wfAr gcc pc pst.
    induction constructors as [|cd us cds sortss formed rest ih]; [constructor|]. constructor; [|exact ih].
    pose proof (ctx := source_constructor_context wfAr formed).
    pose proof (inst := source_constructor_indices_typing formed).
    pose proof (shape := cstr_eq formed). pose proof (arity := cstr_args_length formed).
    destruct (on_ctype formed) as [_ [r [typed _]]]. repeat split; try assumption. now exists r. }
  destruct (direct_block_constructors_complete_sorts settings kn #|md.(ind_bodies)| i (abstract_ind_instance md)
    md.(ind_params) body.(ind_indices) body.(ind_sort) body.(ind_ctors)
    (pending_indices_typed _ _ _ _ _ metadata) ready) as [datas [checked same]].
  pose proof (finished := direct_finish_constructor_checks_complete i body raw datas valid ordinary erased same).
  assert (rawctors : raw.(Ast.Env.ind_ctors) = map (trans_constructor_body kn #|md.(ind_bodies)|
    #|md.(ind_params)| (abstract_ind_instance md)) body.(ind_ctors)).
  { unfold trans_one_ind_body in erased. destruct body.(ind_kelim); [|discriminate].
    cbn in erased. now injection erased as <-. }
  unfold direct_inductive_body. eapply direct_bind_some; [|exact finished].
  cbv beta iota zeta delta [TemplateDirectInductiveCheck.ninds TemplateDirectInductiveCheck.u
    TemplateDirectInductiveCheck.params trans_mutual_signature trans_inductive_signature
    signature_bodies signature_params signature_universes signature_indices].
  try unfold TemplateStagedBlockConstructors.staged_prepared_block_constructors. try rw (staged_quot_names_translated _ _ translated). rw length_map rawctors. exact checked.
Qed.

Theorem direct_inductive_bodies_complete i bodies raws
    (selected : Alli (fun i body => nth_error md.(ind_bodies) i = Some body) i bodies)
    (valid : Alli (on_ind_body (lift_typing typing) Σ kn md) i bodies)
    (ordinary : Alli (fun i body => All (fun cd => positive_cstr Σ kn md i [] cd.(cstr_type)) body.(ind_ctors)) i bodies)
    (erased : All2 (fun body raw => trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
      (abstract_ind_instance md) body = Some raw) bodies raws) :
  direct_inductive_bodies ds (global_ext_levels (arities_env Σ kn md)) (arities_env Σ kn md) (arities_env Σ kn md).1.(retroknowledge)
    valid_sort guard kn (trans_mutual_signature md) i (map trans_inductive_signature bodies) raws ↦ Some raws.
Proof.
  induction erased as [|body raw bodies raws erased rest ih] in i, selected, valid, ordinary |- *.
  - apply hasdef_ret.
  - inversion selected; subst. inversion valid; subst. inversion ordinary; subst. cbn [map direct_inductive_bodies].
    eapply direct_bind_some; [eapply direct_inductive_body_complete; eassumption|].
    eapply direct_bind_some; [apply ih; assumption|apply hasdef_ret].
Qed.
End Bodies.

Definition direct_inductive_guard_complete {pc : PositivityCriterion} {pst : PositivityStable} {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (guard : direct_staged_guard) : Prop :=
  forall (Σ : global_env_ext) ds, wf Σ -> staged_declarations_translation Σ.1.(declarations) ds ->
    ∥ direct_recursive_guard_complete (Σ := Σ) (guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds) ∥.

Lemma direct_translated_bodies kn md raw (erased : trans_minductive_body kn md = Some raw) :
  All2 (fun body rawbody => trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
    (abstract_ind_instance md) body = Some rawbody) md.(ind_bodies) raw.(Ast.Env.ind_bodies).
Proof.
  unfold trans_minductive_body in erased. destruct (map_option_out _) as [bodies|] eqn:translated; [|discriminate].
  cbn in erased. injection erased as <-. cbn.
  exact (All2_map_left' _ _ _ _ (map_option_Some _ _ _ translated)).
Qed.

Theorem direct_inductive_complete {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
    (resources : direct_inductive_resources guard) (guards_complete : direct_inductive_guard_complete guard)
    (Σ : global_env_ext) decls (wfΣ : wf Σ) {hretroW : RetroknowledgeWellformed Σ}
    (translated : trans_global_decls Σ.1.(declarations) = Some decls)
    kn md raw (own : md.(ind_universes) = Σ.2)
    (fresh : fresh_global kn Σ.1.(declarations)) (universesValid : on_udecl Σ.1.(universes) md.(ind_universes))
    (valid : on_inductive (lift_typing typing) Σ kn md)
    (ordinary : direct_ordinary_positivity Σ kn md)
    (erased : trans_minductive_body kn md = Some raw) :
  direct_inductive use_sprop guard (direct_raw_ext Σ decls) kn raw ↦ Some raw.
Proof.
  assert (wfAr : wf (arities_env Σ kn md)).
  { destruct Σ as [[univs source retro] udecl]. cbn in *. subst udecl.
    exact (wf_arities_env (unbox wfΣ.1) wfΣ.2 fresh universesValid valid). }
  pose proof (signature := completed_mutual_signature_trans kn md raw erased).
  assert (rawown : raw.(Ast.Env.ind_universes) = Σ.2).
  { pose proof (equal := f_equal signature_universes signature). cbn in equal. now rw equal. }
  destruct resources as [injectivity normalization comparison guarded].
  destruct (injectivity Σ wfΣ) as [hInj], (normalization Σ wfΣ) as [hNorm], (comparison Σ wfΣ) as [hComparison].
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  pose proof (prefix := staged_translation_completed _ _ translated).
  destruct (guarded Σ _ wfΣ prefix) as [guardPrefix], (guards_complete Σ _ wfΣ prefix) as [completePrefix].
  pose (settings := TemplateDirectCheckCompleteness.public_direct_settings wfΣ hInj hHeads hNorm hComparison translated
    (direct_sortb use_sprop (global_ext_levels Σ)) (direct_sortb_spec Σ) _ guardPrefix completePrefix).
  pose proof (arity := direct_arities_complete settings translated kn md raw valid fresh ltac:(now rw rawown -own) signature).
  pose proof (pending := stage_arities_translation Σ decls kn md translated).
  destruct (injectivity _ wfAr) as [hInjAr], (normalization _ wfAr) as [hNormAr], (comparison _ wfAr) as [hComparisonAr],
    (guarded _ _ wfAr pending) as [guardPending], (guards_complete _ _ wfAr pending) as [completePending].
  pose proof (hQuotAr := comparison_neutral_injectivity hComparisonAr).
  pose proof (bodies := direct_inductive_bodies_complete Σ kn md wfΣ wfAr own hInjAr hQuotAr hNormAr hComparisonAr _ pending
    (direct_sortb use_sprop (global_ext_levels (arities_env Σ kn md))) (direct_sortb_spec (arities_env Σ kn md))
    _ guardPending completePending 0 md.(ind_bodies) raw.(Ast.Env.ind_bodies)
    (direct_all_bodies_selected md.(ind_bodies)) (onInductives valid) ordinary (direct_translated_bodies kn md raw erased)).
  unfold direct_inductive, direct_raw_ext, direct_prefix. cbn.
  unfold direct_arities_worker, direct_prepared_arities_worker. rw direct_arities_with_prepared_universes. rw rawown. try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated).
  eapply direct_bind_some; [exact arity|]. eapply direct_bind_some; [exact bodies|].
  unfold direct_finished_block. rw -signature. destruct raw. apply hasdef_ret.
Qed.
