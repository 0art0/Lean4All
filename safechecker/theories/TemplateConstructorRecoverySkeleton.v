(* Distributed under the terms of the MIT license. *)
(** Completeness of constructor checking in a matching arities environment. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICCtxInst PCUICUnivSubst PCUICWfUniverses PCUICWeakeningEnv PCUICUnivSubstitutionConv
  PCUICConversionBoundary PCUICTelescopeWf.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICWeakeningEnvTyp PCUICClosedTyp.
From MetaRocq.SafeChecker Require Import TemplateEnvWalk TemplateEnvCheck
  PCUICEqualityDec TemplateAnnotationSearch TemplateAnnotationCompleteness
  TemplateElaborationCompleteness TemplateGlobalHeadCompleteness
  TemplateIndCheck TemplateBlockReadback TemplateConstructorReadback
  TemplateConstructorCertification TemplateConstructorCompleteness
  TemplateTelescopeCompleteness TemplateMetadataCompleteness TemplateFixpointCompleteness
  TemplateUnboundedChecker PCUICTelescopeType PCUICAbstractUniverseIdentity
  TemplateArityTransport PCUICArityContextTransport.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateFieldRecoverySkeleton PCUICPositivityAnnotations TemplateConstructorCheckingCompleteness.
From MetaRocq.Template Require Ast.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Corollary check_recovered_constructor_complete_with_skeleton {cf : checker_flags}
    {Σ : global_env_ext} {kn raw}
    (ar : checked_arities (Σ := Σ) kn raw)
    (source : mutual_inductive_body) (body : one_inductive_body)
    (res : elaboration_resources cf)
    (rec_compat : annotation_recursive_compatibility
      (Σ := recovered_arities_environment ar))
    (one_body : source.(ind_bodies) = [body])
    (fresh : fresh_global kn Σ.1.(declarations))
    (source_universes : source.(ind_universes) = Σ.2)
    (target_universes : raw.(Ast.Env.ind_universes) = Σ.2)
    (valid : on_udecl_prop Σ.1 Σ.2)
    (source_context : wf_local Σ (source.(ind_params) ,,, body.(ind_indices)))
    (same_sort : body.(ind_sort) = ar.(ar_body).(Ast.Env.ind_sort))
    (parameters_related : ∥ conv_ctx Σ ar.(ar_params) source.(ind_params) ∥)
    (arity_related : ∥ conv_ctx Σ
      (ar.(ar_params) ,,, ar.(ar_shape).(cb_indices))
      (source.(ind_params) ,,, body.(ind_indices)) ∥)
    (compatible : arity_guard_compatibility source ar)
    {cd universes}
    (typed : on_constructor (lift_typing typing) Σ kn source 0 body
      body.(ind_indices) cd universes)
    (relevant : isSortRel body.(ind_sort) body.(ind_relevance))
    ninds hp hi readparams :
  exists bound, forall fuel, bound <= fuel -> exists result,
    check_constructor (resources_at_fuel (resources_without_fuel res) fuel) ar.(ar_wf)
      kn ninds 0 (abstract_ind_instance source) ar.(ar_params) ar.(ar_shape).(cb_indices)
      body.(ind_sort) body.(ind_relevance) hp hi (trans_local source.(ind_params)) readparams
      (trans_constructor_body kn ninds #|source.(ind_params)| (abstract_ind_instance source) cd)
      = Some result /\
    ∥ conv_ctx (recovered_arities_environment ar)
      (ar.(ar_params) ,,, result.(cc_args)) (source.(ind_params) ,,, cd.(cstr_args)) ∥ /\
    ∥ same_annotation_fields cd.(cstr_args) result.(cc_args) *
      (map annotation_skeleton cd.(cstr_indices) = map annotation_skeleton result.(cc_indices)) ∥.
Proof.
  pose proof (target_wf := ar.(ar_wf)). destruct target_wf as [target_wf].
  pose proof (fields := recovered_constructor_fields ar source body one_body fresh
    source_universes target_universes valid source_context same_sort arity_related compatible typed).
  destruct fields as [[arguments indices_typed]].
  pose proof (target_context := ar.(ar_shape).(cb_indices_wf)).
  destruct target_context as [target_context].
  pose proof (target_arity := weakening_env_wf_local Σ _ target_context _ target_wf
    (extends_add_global_decl _ _)).
  pose proof (source_arity := weakening_env_wf_local Σ _ source_context _ target_wf
    (extends_add_global_decl _ _)).
  pose proof (target_related := recovered_arities_context_agreement ar arity_related).
  destruct parameters_related as [parameters_related].
  pose proof (parameter_agreement := sq (conv_ctx_extend_environment target_wf
    (extends_add_global_decl _ _) parameters_related)).
  assert (instance_same : abstract_ind_instance (recovered_arities_block ar) =
    abstract_ind_instance source).
  { unfold abstract_ind_instance. cbn. now rw target_universes source_universes. }
  destruct (abstract_arities_metadata target_wf (m := recovered_arities_block ar)
    (i := 0) eq_refl ltac:(symmetry; exact target_universes)
    valid target_arity ar.(ar_shape).(cb_sort_wf))
    as [declared [consistent [parameters [indices sorted]]]].
  rw instance_same in consistent, parameters, indices, sorted.
  rw -same_sort in sorted.
  eapply check_constructor_fields_complete_with_skeleton; try eassumption.
  - exact typed.(cstr_eq).
  - exact typed.(cstr_args_length).
  - cbn in sorted |- *. rw -same_sort. exact sorted.
Qed.

Corollary check_recovered_constructors_complete_with_skeleton {cf : checker_flags}
    {Σ : global_env_ext} {kn raw}
    (ar : checked_arities (Σ := Σ) kn raw)
    (source : mutual_inductive_body) (body : one_inductive_body)
    (res : elaboration_resources cf)
    (rec_compat : annotation_recursive_compatibility
      (Σ := recovered_arities_environment ar))
    (one_body : source.(ind_bodies) = [body])
    (fresh : fresh_global kn Σ.1.(declarations))
    (source_universes : source.(ind_universes) = Σ.2)
    (target_universes : raw.(Ast.Env.ind_universes) = Σ.2)
    (valid : on_udecl_prop Σ.1 Σ.2)
    (source_context : wf_local Σ (source.(ind_params) ,,, body.(ind_indices)))
    (same_sort : body.(ind_sort) = ar.(ar_body).(Ast.Env.ind_sort))
    (parameters_related : ∥ conv_ctx Σ ar.(ar_params) source.(ind_params) ∥)
    (arity_related : ∥ conv_ctx Σ
      (ar.(ar_params) ,,, ar.(ar_shape).(cb_indices))
      (source.(ind_params) ,,, body.(ind_indices)) ∥)
    (parameter_shapes : same_annotation_fields source.(ind_params) ar.(ar_params))
    (compatible : arity_guard_compatibility source ar)
    {cds}
    (typed : All (fun cd => {universes &
      on_constructor (lift_typing typing) Σ kn source 0 body
        body.(ind_indices) cd universes}) cds)
    (relevant : isSortRel body.(ind_sort) body.(ind_relevance))
    ninds hp hi readparams :
  exists bound, forall fuel, bound <= fuel -> exists result,
    check_constructors (resources_at_fuel (resources_without_fuel res) fuel) ar.(ar_wf)
      kn ninds 0 (abstract_ind_instance source) ar.(ar_params) ar.(ar_shape).(cb_indices)
      body.(ind_sort) body.(ind_relevance) hp hi (trans_local source.(ind_params)) readparams
      (map (trans_constructor_body kn ninds #|source.(ind_params)|
        (abstract_ind_instance source)) cds)
      = Some result /\
    ∥ All2 (fun original rebuilt =>
      same_computational_annotations original.(cstr_type) rebuilt.(cstr_type) *
      closedn 0 rebuilt.(cstr_type)) cds
      (cstrs_bodies (map (trans_constructor_body kn ninds #|source.(ind_params)|
        (abstract_ind_instance source)) cds) result) ∥.
Proof.
  induction typed as [|cd cds [universes typed] tail ih].
  - exists 0. intros fuel enough. eexists. split; [reflexivity|exact (sq All2_nil)].
  - destruct (check_recovered_constructor_complete_with_skeleton ar source body res rec_compat
      one_body fresh source_universes target_universes valid source_context same_sort
      parameters_related arity_related compatible typed relevant ninds hp hi readparams)
      as [head_bound head_complete].
    destruct ih as [tail_bound tail_complete].
    exists (Nat.max head_bound tail_bound). intros fuel enough.
    destruct (head_complete fuel ltac:(lia)) as [head [found_head [head_agreement head_shapes]]].
    destruct (tail_complete fuel ltac:(lia)) as [rest [found_rest rest_shapes]].
    cbn [map check_constructors]. rw found_head found_rest.
    eexists. split; [reflexivity|].
    cbn [cstrs_bodies All_hd All_tl cstr_decl].
    destruct head_shapes as [[argument_shapes index_shapes]].
    destruct rest_shapes as [rest_shapes].
    apply sq. constructor; [|exact rest_shapes]. split.
    + rw typed.(cstr_eq).
      exact (same_annotation_canonical _ _ _ _ _ _ _ _ _ _ _
        parameter_shapes argument_shapes index_shapes).
    + pose proof (sorted := head.(cc_type_rel)).
      destruct sorted as [[unused [s [sorted conditions]]]].
      pose proof (w := ar.(ar_wf)). destruct w as [w].
      exact (subject_closed (wfΣ := w) sorted).
Qed.
