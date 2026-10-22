(* Distributed under the terms of the MIT license. *)
(** Assemble the constructor, positivity and metadata checks of an inductive. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWeakeningEnv
  PCUICCumulativitySpec PCUICTelescopeWf.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningEnvTyp PCUICContextConversionTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateAnnotatedTypingCompleteness PCUICGuardAnnotationInterface
  TemplateEnvWalk TemplateEnvCheck
  TemplateBidirectional TemplateAnnotationSearch TemplateIndCheck TemplateArityTransport
  PCUICIndProjCheck PCUICTelescopeType
  TemplateProjectionFieldCompleteness TemplateConstructorSortCompleteness
  TemplateFixpointCompleteness TemplateUnboundedChecker TemplateArityStability
  TemplateConstructorCheckingCompleteness TemplateRecoveredPositivityCompleteness
  PCUICPositivityAnnotations PCUICArityContextTransport
  TemplateArityRecoverySkeleton TemplateArityStageCompleteness TemplateArityGuardAnnotations.
From MetaRocq.Template Require Ast.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Section Assembly.
Context {cf : checker_flags}
  {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥) {kn raw}
  (ar : checked_arities (Σ := Σ) kn raw).
Let params := ar.(ar_params).
Let indices := ar.(ar_shape).(cb_indices).
Let rawb := ar.(ar_body).
Let u := abstract_ind_instance (recovered_arities_block ar).
Let hp := sq2 (fun h w => weakening_env_wf_local Σ params h _ w
  (extends_add_global_decl _ _)) ar.(ar_params_wf) ar.(ar_wf).
Let hi := sq2 (fun h w => weakening_env_wf_local Σ (params ,,, indices) h _ w
  (extends_add_global_decl _ _)) ar.(ar_shape).(cb_indices_wf) ar.(ar_wf).

(** Once the decisions accept, the implementation constructs the result and
    its typing/readback certificate without another fallible operation. *)
Lemma check_block_second_finish (res : elaboration_resources cf)
    (ccs : All (@checked_constructor cf (recovered_arities_environment ar)
      kn 1 0 u params indices rawb.(Ast.Env.ind_sort) rawb.(Ast.Env.ind_relevance))
      rawb.(Ast.Env.ind_ctors))
    (constructors : check_constructors res ar.(ar_wf) kn 1 0 u params indices
      rawb.(Ast.Env.ind_sort) rawb.(Ast.Env.ind_relevance) hp hi
      raw.(Ast.Env.ind_params) ar.(ar_params_read) rawb.(Ast.Env.ind_ctors) = Some ccs)
    projs
    (projections : proj_bodies_of kn u params raw.(Ast.Env.ind_npars)
      (cstrs_bodies rawb.(Ast.Env.ind_ctors) ccs) rawb.(Ast.Env.ind_projs) = Some projs)
    (positive : exists accepted, check_positives Σ kn
      (arities_block raw params [full_body params rawb indices
        (cstrs_bodies rawb.(Ast.Env.ind_ctors) ccs) projs.π1]) (res_fuel res) 0
      (cstrs_bodies rawb.(Ast.Env.ind_ctors) ccs) = Some accepted)
    (sorts : check_ind_sorts Σ (Some rawb.(Ast.Env.ind_kelim))
      (cstrs_bodies rawb.(Ast.Env.ind_ctors) ccs)
      (cstrs_univs rawb.(Ast.Env.ind_ctors) ccs) raw.(Ast.Env.ind_finite)
      rawb.(Ast.Env.ind_sort))
    (fields : exists accepted, on_projections_field_dec
      (arities_block raw params [full_body params rawb indices
        (cstrs_bodies rawb.(Ast.Env.ind_ctors) ccs) projs.π1]) kn 0
      (full_body params rawb indices (cstrs_bodies rawb.(Ast.Env.ind_ctors) ccs) projs.π1)
      indices = inl accepted) :
  exists result, check_block_second res wfΣ kn raw params ar.(ar_params_wf)
    ar.(ar_params_read) ar.(ar_npars) rawb ar.(ar_bodies_eq) indices
    ar.(ar_shape).(cb_indices_wf) ar.(ar_shape).(cb_indices_read)
    ar.(ar_shape).(cb_sort_wf) ar.(ar_shape).(cb_relevance) ar.(ar_wf) = Some result.
Proof.
  unfold check_block_second. fold params indices rawb u hp hi.
  rw constructors projections. destruct projs as [projs names]. cbn in positive, fields |- *.
  destruct positive as [positive accepted]. rw accepted.
  destruct (constructor_sort_decision_complete _ _ _ _ _ _ sorts) as [checked accepted_sorts].
  rw accepted_sorts. destruct fields as [fields accepted_fields]. rw accepted_fields.
  eexists. reflexivity.
Qed.

(** Source typing supplies both metadata decisions for the recovered fields. *)
Lemma recovered_block_metadata_complete source body
    (typed : on_ind_body (lift_typing typing) Σ kn source 0 body)
    (parameters : ∥ conv_ctx (recovered_arities_environment ar) params source.(ind_params) ∥)
    (parameters_read : ∥ context_adaptation template_adaptation
      (trans_local source.(ind_params)) (trans_local params) ∥)
    (indices_read : ∥ context_adaptation template_adaptation
      (trans_local body.(ind_indices)) (trans_local indices) ∥)
    (same_sort : body.(ind_sort) = rawb.(Ast.Env.ind_sort))
    (same_finite : source.(ind_finite) = raw.(Ast.Env.ind_finite))
    (same_permission : body.(ind_kelim) = Some rawb.(Ast.Env.ind_kelim))
    (raw_constructors : rawb.(Ast.Env.ind_ctors) =
      map (trans_constructor_body kn 1 #|source.(ind_params)| u) body.(ind_ctors))
    (raw_projections : rawb.(Ast.Env.ind_projs) = map trans_projection_body body.(ind_projs))
    (ccs : All (@checked_constructor cf (recovered_arities_environment ar)
      kn 1 0 u params indices rawb.(Ast.Env.ind_sort) rawb.(Ast.Env.ind_relevance))
      rawb.(Ast.Env.ind_ctors))
    (arguments : ∥ All2 (fun rebuilt original =>
      conv_ctx (recovered_arities_environment ar) (params ,,, rebuilt.(cstr_args))
        (source.(ind_params) ,,, original.(cstr_args)))
      (cstrs_bodies rawb.(Ast.Env.ind_ctors) ccs) body.(ind_ctors) ∥) :
  ∥ check_ind_sorts Σ (Some rawb.(Ast.Env.ind_kelim))
    (cstrs_bodies rawb.(Ast.Env.ind_ctors) ccs)
    (cstrs_univs rawb.(Ast.Env.ind_ctors) ccs) raw.(Ast.Env.ind_finite)
    rawb.(Ast.Env.ind_sort) ∥ /\
  exists projs,
    proj_bodies_of kn u params raw.(Ast.Env.ind_npars)
      (cstrs_bodies rawb.(Ast.Env.ind_ctors) ccs) rawb.(Ast.Env.ind_projs) = Some projs /\
    exists accepted, on_projections_field_dec
      (arities_block raw params [full_body params rawb indices
        (cstrs_bodies rawb.(Ast.Env.ind_ctors) ccs) projs.π1]) kn 0
      (full_body params rawb indices (cstrs_bodies rawb.(Ast.Env.ind_ctors) ccs) projs.π1)
      indices = inl accepted.
Proof.
  destruct parameters as [parameters], arguments as [arguments].
  split.
  - apply sq.
    pose proof (sorts := checked_constructor_sort_check Σ kn source (recovered_arities_block ar)
      0 body body.(ind_indices) body.(ind_ctors) typed.(ind_cunivs)
      1 u params indices rawb.(Ast.Env.ind_sort) rawb.(Ast.Env.ind_relevance)
      rawb.(Ast.Env.ind_ctors) ccs typed.(onConstructors) parameters arguments
      raw_constructors typed.(ind_sorts)).
    now rw same_sort same_finite same_permission in sorts.
  - rw raw_projections.
    assert (field_reads : ∥ All2 (fun cd cd' => context_adaptation template_adaptation
        (trans_local cd.(cstr_args)) (trans_local cd'.(cstr_args)))
        body.(ind_ctors) (cstrs_bodies rawb.(Ast.Env.ind_ctors) ccs) ∥).
    { generalize ccs. rw raw_constructors. intros checked.
      apply checked_constructor_fields_readback.
      exact (All2_fold_length parameters). }
    destruct field_reads as [field_reads], parameters_read as [parameters_read],
      indices_read as [indices_read].
    pose (projs := match cstrs_bodies rawb.(Ast.Env.ind_ctors) ccs with
      | [cd] => proj_bodies kn 0 u params cd.(cstr_args) raw.(Ast.Env.ind_npars)
          (map trans_projection_body body.(ind_projs))
      | _ => [] end).
    pose (full := full_body params rawb indices
      (cstrs_bodies rawb.(Ast.Env.ind_ctors) ccs) projs).
    pose (target := arities_block raw params [full]).
    destruct (recovered_projection_pass source body kn body.(ind_indices) target full indices
      typed.(onProjections) parameters_read field_reads indices_read
      (eq_sym same_permission) (eq_sym same_finite) eq_refl) as [[result [generated same]] [accepted fields]].
    exists result. split.
    + exact generated.
    + rw same. exists accepted. exact fields.
Qed.

(** All second-stage checks succeed at one bound in a fixed recovered arity
    environment. The compatibility hypotheses are those of field recovery. *)
Theorem check_inductive_at_complete_from_fixed_arities (res : elaboration_resources cf) source body
    (guard_annotations : @GuardCheckerCorrect cf)
    (one_body : source.(ind_bodies) = [body])
    (fresh : fresh_global kn Σ.1.(declarations))
    (source_universes : source.(ind_universes) = Σ.2)
    (target_universes : raw.(Ast.Env.ind_universes) = Σ.2)
    (valid : on_udecl_prop Σ.1 Σ.2)
    (source_context : wf_local Σ (source.(ind_params) ,,, body.(ind_indices)))
    (same_sort : body.(ind_sort) = rawb.(Ast.Env.ind_sort))
    (same_relevance : body.(ind_relevance) = rawb.(Ast.Env.ind_relevance))
    (same_finite : source.(ind_finite) = raw.(Ast.Env.ind_finite))
    (same_permission : body.(ind_kelim) = Some rawb.(Ast.Env.ind_kelim))
    (parameters_related : ∥ conv_ctx Σ params source.(ind_params) ∥)
    (arity_related : ∥ conv_ctx Σ (params ,,, indices)
      (source.(ind_params) ,,, body.(ind_indices)) ∥)
    (parameter_shapes : same_annotation_fields source.(ind_params) params)
    (compatible : arity_guard_compatibility source ar)
    (typed : on_ind_body (lift_typing typing) Σ kn source 0 body)
    (indices_read : ∥ context_adaptation template_adaptation
      (trans_local body.(ind_indices)) (trans_local indices) ∥)
    (raw_parameters : raw.(Ast.Env.ind_params) = trans_local source.(ind_params))
    (raw_constructors : rawb.(Ast.Env.ind_ctors) =
      map (trans_constructor_body kn 1 #|source.(ind_params)| u) body.(ind_ctors))
    (raw_projections : rawb.(Ast.Env.ind_projs) = map trans_projection_body body.(ind_projs))
    (arity_ready : check_arities wfΣ (res_inj res Σ wfΣ) (res_norm res Σ wfΣ)
      (res_comparison_injectivity res Σ wfΣ) (res_guard res Σ)
      (recovery_arity_depth raw) kn raw = Some ar) :
  exists bound, forall fuel, bound <= fuel -> exists result,
    check_inductive_at (resources_at_fuel (resources_without_fuel res) fuel)
      wfΣ kn raw = Some result.
Proof.
  assert (typed_constructors : All (fun cd => {universes &
    on_constructor (lift_typing typing) Σ kn source 0 body
      body.(ind_indices) cd universes}) body.(ind_ctors)).
  { eapply All2_All_left; [exact typed.(onConstructors)|].
    intros cd universes cert. exists universes. exact cert. }
  assert (instance_same : u = abstract_ind_instance source).
  { unfold u, abstract_ind_instance. cbn. now rw source_universes target_universes. }
  assert (parameters_read : ∥ context_adaptation template_adaptation
      (trans_local source.(ind_params)) (trans_local params) ∥).
  { rw -raw_parameters. exact ar.(ar_params_read). }
  assert (target_parameters : ∥ conv_ctx (recovered_arities_environment ar)
      params source.(ind_params) ∥).
  { destruct parameters_related as [parameters], ar.(ar_wf) as [w].
    apply sq. exact (conv_ctx_extend_environment w (extends_add_global_decl _ _) parameters). }
  assert (complete : exists bound, forall fuel, bound <= fuel -> exists ccs,
    check_constructors (Σ' := recovered_arities_environment ar)
      (resources_at_fuel (resources_without_fuel res) fuel)
      ar.(ar_wf) kn 1 0 u params indices rawb.(Ast.Env.ind_sort)
      rawb.(Ast.Env.ind_relevance) hp hi raw.(Ast.Env.ind_params)
      ar.(ar_params_read) rawb.(Ast.Env.ind_ctors) = Some ccs /\
    ∥ All2 (fun rebuilt original => conv_ctx (recovered_arities_environment ar)
        (params ,,, rebuilt.(cstr_args)) (source.(ind_params) ,,, original.(cstr_args)))
      (cstrs_bodies rawb.(Ast.Env.ind_ctors) ccs) body.(ind_ctors) ∥ /\
    forall projs, exists accepted, check_positives Σ kn
      (arities_block raw params [full_body params rawb indices
        (cstrs_bodies rawb.(Ast.Env.ind_ctors) ccs) projs]) fuel 0
      (cstrs_bodies rawb.(Ast.Env.ind_ctors) ccs) = Some accepted).
  { generalize ar.(ar_params_read). rw raw_parameters. intros readparams.
    rw raw_constructors instance_same -same_sort -same_relevance.
    destruct (check_recovered_constructors_complete_with_agreement ar source body res
      guard_annotations one_body fresh source_universes target_universes valid source_context
      same_sort parameters_related arity_related compatible typed_constructors
      typed.(ind_relevance_compat) 1 hp hi readparams) as [first agreement].
    destruct (check_rebuilt_block_positivity_complete ar source body res guard_annotations
      one_body fresh source_universes target_universes valid source_context same_sort
      parameters_related arity_related parameter_shapes compatible typed_constructors
      typed.(ind_relevance_compat) typed.(ind_arity_eq) indices_read 1 hp hi readparams)
      as [second positivity].
    exists (Nat.max first second). intros fuel enough.
    destruct (agreement fuel ltac:(lia)) as [ccs [found related]].
    destruct (positivity fuel ltac:(lia)) as [ccs' [found' positive]].
    rw found in found'. injection found' as <-.
    exists ccs. split; [exact found|]. split; [exact related|exact positive]. }
  destruct complete as [bound complete].
  exists (Nat.max (recovery_arity_depth raw) bound). intros fuel enough.
  unfold check_inductive_at.
  rw (check_arities_stable wfΣ (res_inj res Σ wfΣ) (res_norm res Σ wfΣ)
    (res_comparison_injectivity res Σ wfΣ) (res_guard res Σ) kn raw fuel
    (recovery_arity_depth raw) ltac:(lia) (Nat.le_refl _)) arity_ready.
  destruct (complete fuel ltac:(lia)) as [ccs [found [arguments positive]]].
  destruct (recovered_block_metadata_complete source body typed target_parameters
    parameters_read indices_read same_sort same_finite same_permission
    raw_constructors raw_projections ccs arguments) as [[sorts] [projs [generated fields]]].
  eapply check_block_second_finish; [exact found|exact generated| |exact sorts|exact fields].
  exact (positive projs.π1).
Qed.

End Assembly.

(** Completeness for the singleton blocks supported by the implementation.
    Recursive recovery and abstract guard transport remain explicit, as in
    the component completeness theorems. *)
Theorem check_inductive_at_typed_complete {cf : checker_flags}
    (res : environment_resources cf) {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
    kn source body kelim raw
    (typed : on_inductive (lift_typing typing) Σ kn source)
    (one_body : source.(ind_bodies) = [body])
    (completed : body.(ind_kelim) = Some kelim)
    (translated : trans_minductive_body kn source = Some raw)
    (same_universes : Σ.2 = source.(ind_universes))
    (fresh : fresh_global kn Σ.1.(declarations))
    (valid_universes : on_udecl Σ.1.(universes) source.(ind_universes))
    (guard_annotations : @GuardCheckerCorrect cf) :
  exists bound, forall fuel, bound <= fuel -> exists result,
    check_inductive_at (resources_at_fuel res fuel) wfΣ kn raw = Some result.
Proof.
  destruct wfΣ as [w].
  destruct (env_inj res Σ (sq w)) as [inj] eqn:injection_resource.
  destruct (env_norm res Σ (sq w)) as [norm] eqn:normalization_resource.
  destruct (env_comparison_injectivity res Σ (sq w)) as [comparison] eqn:comparison_resource.
  destruct (check_arities_typed_skeleton_fixed w inj norm comparison
    (env_guard res Σ) guard_annotations kn source body kelim raw typed one_body completed
    translated same_universes fresh valid_universes)
    as [ar [found [[parameters [sorts contexts]] [parameter_shapes index_shapes]]]].
  pose proof (bodies := typed.(onInductives)). rw one_body in bodies.
  depelim bodies. rename o into body_typed.
  pose proof (arity := body_typed.(onArity)).
  destruct arity as [unused [arity_sort [sorted conditions]]].
  rw body_typed.(ind_arity_eq) in sorted.
  destruct (it_mkProd_or_LetIn_body (wfΣ := w) _ _ _ _ _ sorted) as [T inner].
  rw app_context_nil_l in inner.
  pose proof (context_typed := it_mkProd_or_LetIn_wf_local (wfΣ := w) _ _ _ _ _ inner).
  assert (raw_fields :
    raw.(Ast.Env.ind_params) = trans_local source.(ind_params) /\
    raw.(Ast.Env.ind_finite) = source.(ind_finite) /\
    ar.(ar_body).(Ast.Env.ind_indices) = trans_local body.(ind_indices) /\
    ar.(ar_body).(Ast.Env.ind_relevance) = body.(ind_relevance) /\
    ar.(ar_body).(Ast.Env.ind_kelim) = kelim /\
    ar.(ar_body).(Ast.Env.ind_ctors) =
      map (trans_constructor_body kn 1 #|source.(ind_params)|
        (abstract_ind_instance source)) body.(ind_ctors) /\
    ar.(ar_body).(Ast.Env.ind_projs) = map trans_projection_body body.(ind_projs) /\
    raw.(Ast.Env.ind_npars) = source.(ind_npars) /\
    raw.(Ast.Env.ind_variance) = source.(ind_variance) /\
    ar.(ar_body).(Ast.Env.ind_name) = body.(ind_name)).
  { generalize ar.(ar_bodies_eq). generalize ar.(ar_body). intros rawb raw_one.
    destruct body as [name indices s ty ts permission ctors projs rel].
    cbn in completed. subst permission.
    unfold trans_minductive_body in translated.
    rw one_body in translated. cbn [trans_one_ind_body] in translated.
    injection translated as <-. cbn [Ast.Env.ind_bodies] in raw_one.
    injection raw_one as <-. repeat split; reflexivity. }
  destruct raw_fields as [raw_parameters [raw_finite [raw_indices
    [raw_relevance [raw_permission [raw_constructors
      [raw_projections [raw_npars [raw_variance raw_name]]]]]]]]].
  assert (target_universes : raw.(Ast.Env.ind_universes) = Σ.2).
  { rw (translated_block_universes kn source raw translated). symmetry. exact same_universes. }
  eapply (check_inductive_at_complete_from_fixed_arities (sq w) ar
    (resources_at_fuel res 0) source body).
  - exact guard_annotations.
  - exact one_body.
  - exact fresh.
  - symmetry. exact same_universes.
  - exact target_universes.
  - unfold on_udecl_prop. rw same_universes. exact (proj1 (proj2 valid_universes)).
  - exact context_typed.
  - exact sorts.
  - symmetry. exact raw_relevance.
  - symmetry. exact raw_finite.
  - now rw raw_permission.
  - exact parameters.
  - exact contexts.
  - exact parameter_shapes.
  - exact (recovered_singleton_arity_guard_compatibility guard_annotations kn raw ar source body
      one_body body_typed.(ind_arity_eq) parameter_shapes index_shapes sorts raw_finite raw_npars
      (translated_block_universes kn source raw translated) raw_variance raw_name raw_relevance).
  - exact body_typed.
  - rw -raw_indices. exact ar.(ar_shape).(cb_indices_read).
  - exact raw_parameters.
  - unfold abstract_ind_instance, recovered_arities_block. cbn.
    rw target_universes same_universes. exact raw_constructors.
  - exact raw_projections.
  - cbn. rw injection_resource normalization_resource comparison_resource.
    exact (found _ (Nat.le_refl _)).
Qed.
