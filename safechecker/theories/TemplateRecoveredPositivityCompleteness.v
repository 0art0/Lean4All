(* Distributed under the terms of the MIT license. *)
(** Positivity checking after fieldwise constructor recovery. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICWfUniverses PCUICWeakeningEnv.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateEnvWalk TemplateEnvCheck
  TemplateIndCheck PCUICTelescopeType TemplateFixpointCompleteness TemplateUnboundedChecker
  TemplateArityTransport PCUICArityContextTransport TemplateConstructorRecoverySkeleton
  PCUICPositivityAnnotations PCUICPositivityUniformCompleteness TemplatePositivityPreservation TemplateArityStability.
From MetaRocq.Template Require Ast.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

(** Constructor recovery and positivity checking share one fuel bound.
    The bound is independent of the completed block's recovered annotations. *)
Corollary check_recovered_constructors_positive_complete {cf : checker_flags}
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
    forall target,
      source.(ind_universes) = target.(ind_universes) ->
      All2 (fun b b' => ind_realargs b = ind_realargs b')
        source.(ind_bodies) target.(ind_bodies) ->
      exists certified,
        check_positives Σ kn target fuel 0
          (cstrs_bodies (map (trans_constructor_body kn ninds #|source.(ind_params)|
            (abstract_ind_instance source)) cds) result) = Some certified.
Proof.
  destruct (check_recovered_constructors_complete_with_skeleton ar source body res rec_compat
    one_body fresh source_universes target_universes valid source_context same_sort
    parameters_related arity_related parameter_shapes compatible typed relevant
    ninds hp hi readparams) as [recovery_bound recovery_complete].
  assert (positive : All (fun cd => positive_cstr Σ kn source 0 [] cd.(cstr_type)) cds).
  { eapply All_impl; [exact typed|]. intros cd [universes certificate].
    exact certificate.(on_ctype_positive). }
  destruct (check_positives_uniform_complete Σ kn source 0 cds positive)
    as [positivity_bound positivity_complete].
  exists (Nat.max recovery_bound positivity_bound). intros fuel enough.
  destruct (recovery_complete fuel ltac:(lia)) as [result [accepted shapes]].
  exists result. split; [exact accepted|].
  intros target universes arities. destruct shapes as [shapes].
  destruct (positivity_complete fuel ltac:(lia) target universes arities _ shapes)
    as [certified checked].
  exists certified. exact checked.
Qed.

(** The completed block uses the arity counts certified by its readbacks. *)
Corollary check_rebuilt_block_positivity_complete {cf : checker_flags}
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
    (shape : body.(ind_type) = ind_arity source.(ind_params) body.(ind_indices) body.(ind_sort))
    (indices_read : ∥ context_adaptation TemplateBidirectional.template_adaptation
      (trans_local body.(ind_indices)) (trans_local ar.(ar_shape).(cb_indices)) ∥)
    ninds hp hi readparams :
  exists bound, forall fuel, bound <= fuel -> exists result,
    check_constructors (resources_at_fuel (resources_without_fuel res) fuel) ar.(ar_wf)
      kn ninds 0 (abstract_ind_instance source) ar.(ar_params) ar.(ar_shape).(cb_indices)
      body.(ind_sort) body.(ind_relevance) hp hi (trans_local source.(ind_params)) readparams
      (map (trans_constructor_body kn ninds #|source.(ind_params)|
        (abstract_ind_instance source)) cds)
      = Some result /\
    forall projs, exists certified,
      check_positives Σ kn
        (arities_block raw ar.(ar_params)
          [full_body ar.(ar_params) ar.(ar_body) ar.(ar_shape).(cb_indices)
            (cstrs_bodies (map (trans_constructor_body kn ninds #|source.(ind_params)|
              (abstract_ind_instance source)) cds) result) projs]) fuel 0
        (cstrs_bodies (map (trans_constructor_body kn ninds #|source.(ind_params)|
          (abstract_ind_instance source)) cds) result) = Some certified.
Proof.
  destruct (check_recovered_constructors_positive_complete ar source body res rec_compat
    one_body fresh source_universes target_universes valid source_context same_sort
    parameters_related arity_related parameter_shapes compatible typed relevant
    ninds hp hi readparams) as [bound complete].
  exists bound. intros fuel enough.
  destruct (complete fuel enough) as [result [accepted positives]].
  exists result. split; [exact accepted|]. intros projs.
  apply positives.
  - cbn. now rw source_universes target_universes.
  - exact (rebuilt_block_positivity_arities ar source body one_body shape
      readparams indices_read _ projs).
Qed.

(** The arity certificate and its environment stay fixed while the constructor
    and positivity checks run at the same, sufficiently large fuel. *)
Corollary check_rebuilt_block_positivity_complete_with_arities {cf : checker_flags}
    {Σ : global_env_ext} {kn raw}
    (wfΣ : ∥ wf Σ ∥)
    (ar : checked_arities (Σ := Σ) kn raw)
    (source : mutual_inductive_body) (body : one_inductive_body)
    (res : elaboration_resources cf)
    (arity_ready : check_arities wfΣ (res_inj res Σ wfΣ) (res_norm res Σ wfΣ)
      (res_comparison_injectivity res Σ wfΣ) (res_guard res Σ)
      (recovery_arity_depth raw) kn raw = Some ar)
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
    (shape : body.(ind_type) = ind_arity source.(ind_params) body.(ind_indices) body.(ind_sort))
    (indices_read : ∥ context_adaptation TemplateBidirectional.template_adaptation
      (trans_local body.(ind_indices)) (trans_local ar.(ar_shape).(cb_indices)) ∥)
    ninds hp hi readparams :
  exists bound, forall fuel, bound <= fuel ->
    check_arities wfΣ (res_inj res Σ wfΣ) (res_norm res Σ wfΣ)
      (res_comparison_injectivity res Σ wfΣ) (res_guard res Σ)
      fuel kn raw = Some ar /\
    exists result,
    check_constructors (resources_at_fuel (resources_without_fuel res) fuel) ar.(ar_wf)
      kn ninds 0 (abstract_ind_instance source) ar.(ar_params) ar.(ar_shape).(cb_indices)
      body.(ind_sort) body.(ind_relevance) hp hi (trans_local source.(ind_params)) readparams
      (map (trans_constructor_body kn ninds #|source.(ind_params)|
        (abstract_ind_instance source)) cds)
      = Some result /\
    forall projs, exists certified,
      check_positives Σ kn
        (arities_block raw ar.(ar_params)
          [full_body ar.(ar_params) ar.(ar_body) ar.(ar_shape).(cb_indices)
            (cstrs_bodies (map (trans_constructor_body kn ninds #|source.(ind_params)|
              (abstract_ind_instance source)) cds) result) projs]) fuel 0
        (cstrs_bodies (map (trans_constructor_body kn ninds #|source.(ind_params)|
          (abstract_ind_instance source)) cds) result) = Some certified.
Proof.
  destruct (check_rebuilt_block_positivity_complete ar source body res rec_compat
    one_body fresh source_universes target_universes valid source_context same_sort
    parameters_related arity_related parameter_shapes compatible typed relevant shape
    indices_read ninds hp hi readparams) as [bound complete].
  exists (Nat.max (recovery_arity_depth raw) bound). intros fuel enough.
  split.
  - rw (check_arities_stable wfΣ (res_inj res Σ wfΣ) (res_norm res Σ wfΣ)
      (res_comparison_injectivity res Σ wfΣ) (res_guard res Σ) kn raw fuel
      (recovery_arity_depth raw) ltac:(lia) (Nat.le_refl _)).
    exact arity_ready.
  - exact (complete fuel ltac:(lia)).
Qed.
