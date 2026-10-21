(* Distributed under the terms of the MIT license. *)
(** Completeness of constructor checking in a matching arities environment. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICCtxInst PCUICUnivSubst PCUICWfUniverses PCUICWeakeningEnv PCUICUnivSubstitutionConv
  PCUICConversionBoundary PCUICTelescopeWf.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import TemplateEnvWalk TemplateEnvCheck
  PCUICEqualityDec TemplateAnnotationSearch TemplateAnnotationCompleteness
  TemplateElaborationCompleteness TemplateGlobalHeadCompleteness
  TemplateIndCheck TemplateBlockReadback TemplateConstructorReadback
  TemplateConstructorCertification TemplateConstructorCompleteness
  TemplateTelescopeCompleteness TemplateMetadataCompleteness TemplateFixpointCompleteness
  TemplateUnboundedChecker PCUICTelescopeType PCUICAbstractUniverseIdentity
  TemplateArityTransport PCUICArityContextTransport.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateFieldRecoverySkeleton PCUICPositivityAnnotations.
From MetaRocq.Template Require Ast.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

(** Constructor checking depends on typing of its fields in the checking
    environment, and conversion of the recovered telescopes. The source and
    checking arity declarations need not have identical annotations. *)
Theorem check_constructor_fields_complete_with_skeleton {cf : checker_flags} {Σ : global_env_ext}
    {kn i u cd sourceparams sourceindices params indices s r md declared_body}
    (res : elaboration_resources cf) (environment : ∥ wf Σ ∥)
    (rec_compat : annotation_recursive_compatibility (Σ := Σ))
    (arguments : wf_local Σ (sourceparams ,,, cd.(cstr_args)))
    (indices_typed : ctx_inst (typing Σ) (sourceparams ,,, cd.(cstr_args))
      cd.(cstr_indices) (List.rev (lift_context #|cd.(cstr_args)| 0 sourceindices)))
    (sourcearity : wf_local Σ (sourceparams ,,, sourceindices))
    (parameter_agreement : ∥ conv_ctx Σ params sourceparams ∥)
    (arity_agreement : ∥ conv_ctx Σ (params ,,, indices) (sourceparams ,,, sourceindices) ∥)
    (arity : wf_local Σ (params ,,, indices))
    (source_shape : cd.(cstr_type) = it_mkProd_or_LetIn sourceparams
      (it_sort_of_prod cd.(cstr_args) s)
      (it_mkProd_or_LetIn cd.(cstr_args) s
        (tInd (mkInd kn i) u
          (to_extended_list_k sourceparams #|cd.(cstr_args)| ++ cd.(cstr_indices)))))
    (argument_arity : context_assumptions cd.(cstr_args) = cd.(cstr_arity))
    (declared : declared_inductive Σ (mkInd kn i) md declared_body)
    (consistent : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : md.(ind_params)@[u] = params)
    (arity_indices : declared_body.(ind_indices)@[u] = indices)
    (same_sort : declared_body.(ind_sort)@[u] = s)
    (relevant : isSortRel s r)
    ninds hp hi readparams :
  exists bound, forall fuel, bound <= fuel -> exists result,
    check_constructor (resources_at_fuel (resources_without_fuel res) fuel) environment
      kn ninds i u params indices s r hp hi (trans_local sourceparams) readparams
      (trans_constructor_body kn ninds #|sourceparams| u cd) = Some result /\
    ∥ conv_ctx Σ (params ,,, result.(cc_args)) (sourceparams ,,, cd.(cstr_args)) ∥ /\
    ∥ same_annotation_fields cd.(cstr_args) result.(cc_args) *
      (map annotation_skeleton cd.(cstr_indices) = map annotation_skeleton result.(cc_indices)) ∥.
Proof.
  destruct environment as [w].
  remember (res_inj res Σ (sq w)) as hi_resource eqn:inj_resource.
  remember (res_norm res Σ (sq w)) as hn_resource eqn:norm_resource.
  remember (res_comparison_injectivity res Σ (sq w))
    as hc_resource eqn:comparison_resource.
  destruct hi_resource as [inj]. destruct hn_resource as [norm]. destruct hc_resource as [comparison].
  destruct (named_constructor_arguments_skeleton_complete w inj norm comparison
    (res_guard res Σ) rec_compat
    sourceparams kn ninds u cd arguments) as [arguments_bound arguments_complete].
  destruct (named_constructor_indices_typed_complete w inj norm comparison
    (res_guard res Σ) rec_compat
    (kn := kn) (ninds := ninds) (u := u) indices_typed arguments sourcearity) as [indices_bound indices_complete].
  destruct (check_ctx_inst_skeleton w inj norm comparison (res_guard res Σ) rec_compat indices_typed)
    as [index_shape_bound index_shapes].
  exists (Nat.max arguments_bound (Nat.max indices_bound index_shape_bound)). intros fuel enough.
  destruct (arguments_complete fuel ltac:(lia) params parameter_agreement hp)
    as [[args arguments_read] [found_arguments [compared_arguments argument_shapes]]].
  assert (parameter_lengths : #|params| = #|sourceparams|).
  { destruct parameter_agreement as [related]. exact (All2_fold_length related). }
  unfold check_constructor.
  cbv beta iota zeta delta [resources_at_fuel resources_without_fuel
    res_fuel res_inj res_norm res_comparison_injectivity res_guard
    env_inj env_norm env_comparison_injectivity env_guard].
  fold (res_inj res) (res_norm res) (res_comparison_injectivity res)
    (res_guard res).
  rw -inj_resource -norm_resource -comparison_resource found_arguments.
  assert (argument_count : context_assumptions args = cd.(cstr_arity)).
  { pose proof (read := map_squash snd arguments_read). destruct read as [read0].
    rw parameter_lengths (proj1 (translated_constructor_naming kn ninds #|sourceparams|
      u cd)) in read0.
    rw -(adapted_context_assumptions _ _ read0). exact argument_arity. }
  destruct (Classes.eq_dec (context_assumptions args) cd.(cstr_arity)) as [count|bad_count];
    [|contradiction].
  match goal with
  | |- context [check_ctx_inst _ _ _ _ _ _ _ ?hwΓ _ _ _ _ ?htele _] =>
    destruct (indices_complete fuel ltac:(lia) params args indices
      parameter_agreement compared_arguments arity_agreement (sq arity) hwΓ htele)
      as [[values values_read] [found_indices compared_indices]]
  end.
  assert (index_shapes_found : map annotation_skeleton cd.(cstr_indices) =
      map annotation_skeleton values).
  { eapply (index_shapes fuel ltac:(lia) _ compared_arguments _ _ _ _ _ _ _
      (existT _ values values_read)); [|exact found_indices].
    rw parameter_lengths.
    exact (proj1 (proj2 (translated_constructor_naming kn ninds #|sourceparams| u cd))). }
  rw found_indices.
  match goal with
  | |- context [certify_constructor_shape _ _ _ _ _ _ _ _ _ ?hargs ?hvalues
      ?rawparams ?rawargs ?rawvalues ?readparams' ?readargs ?readvalues ?rawtype] =>
    destruct (certify_constructor_shape_complete w (sq w) declared consistent parameters
      arity_indices same_sort hargs hvalues readparams' readargs readvalues
      ltac:(rw parameter_lengths;
        exact (translated_constructor_type_shape kn ninds i sourceparams u cd s source_shape)))
      as [[result_sort certificate] found_type]
  end.
  rw found_type.
  assert (result_relevance : relevance_of_sort result_sort = r).
  { destruct certificate as [[sorted read0]].
    (* The field path returns the product sort determined by the declaration. *)
    unfold certify_constructor_shape in found_type.
    destruct (computable_eq_dec _ _) as [shape|wrong_shape]; [|discriminate].
    unfold certify_constructor_readback in found_type.
    destruct (from_some_result _ _ _ found_type) as [[md' body'] [lookup accepted]].
    cbn [fst snd] in accepted.
    destruct (instance_dec (Σ := Σ) _ _) as [instance|invalid];
      [|discriminate].
    destruct (computable_eq_dec _ _) as [params_eq|bad_params]; [|discriminate].
    destruct (computable_eq_dec _ _) as [indices_eq|bad_indices]; [|discriminate].
    destruct (computable_eq_dec _ _) as [sort_eq|bad_sort]; [|discriminate].
    injection accepted as result_eq. inversion result_eq.
    rw !relevance_it_sort_of_prod. exact relevant. }
  destruct (Classes.eq_dec (relevance_of_sort result_sort) r)
    as [yes_relevance|no_relevance]; [|contradiction].
  change (Ast.Env.cstr_arity (trans_constructor_body kn ninds #|sourceparams|
    u cd)) with cd.(cstr_arity).
  destruct (Classes.eq_dec (context_assumptions args) cd.(cstr_arity))
    as [yes_count|no_count]; [|contradiction].
  eexists. split; [reflexivity|]. split; [exact compared_arguments|].
  exact (sq (argument_shapes, index_shapes_found)).
Qed.

(** Context agreement follows by forgetting the computational structure. *)
Theorem check_constructor_fields_complete_with_agreement {cf : checker_flags} {Σ : global_env_ext}
    {kn i u cd sourceparams sourceindices params indices s r md declared_body}
    (res : elaboration_resources cf) (environment : ∥ wf Σ ∥)
    (rec_compat : annotation_recursive_compatibility (Σ := Σ))
    (arguments : wf_local Σ (sourceparams ,,, cd.(cstr_args)))
    (indices_typed : ctx_inst (typing Σ) (sourceparams ,,, cd.(cstr_args))
      cd.(cstr_indices) (List.rev (lift_context #|cd.(cstr_args)| 0 sourceindices)))
    (sourcearity : wf_local Σ (sourceparams ,,, sourceindices))
    (parameter_agreement : ∥ conv_ctx Σ params sourceparams ∥)
    (arity_agreement : ∥ conv_ctx Σ (params ,,, indices) (sourceparams ,,, sourceindices) ∥)
    (arity : wf_local Σ (params ,,, indices))
    (source_shape : cd.(cstr_type) = it_mkProd_or_LetIn sourceparams
      (it_sort_of_prod cd.(cstr_args) s)
      (it_mkProd_or_LetIn cd.(cstr_args) s
        (tInd (mkInd kn i) u
          (to_extended_list_k sourceparams #|cd.(cstr_args)| ++ cd.(cstr_indices)))))
    (argument_arity : context_assumptions cd.(cstr_args) = cd.(cstr_arity))
    (declared : declared_inductive Σ (mkInd kn i) md declared_body)
    (consistent : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : md.(ind_params)@[u] = params)
    (arity_indices : declared_body.(ind_indices)@[u] = indices)
    (same_sort : declared_body.(ind_sort)@[u] = s)
    (relevant : isSortRel s r)
    ninds hp hi readparams :
  exists bound, forall fuel, bound <= fuel -> exists result,
    check_constructor (resources_at_fuel (resources_without_fuel res) fuel) environment
      kn ninds i u params indices s r hp hi (trans_local sourceparams) readparams
      (trans_constructor_body kn ninds #|sourceparams| u cd) = Some result /\
    ∥ conv_ctx Σ (params ,,, result.(cc_args)) (sourceparams ,,, cd.(cstr_args)) ∥.
Proof.
  destruct (check_constructor_fields_complete_with_skeleton res environment rec_compat
    arguments indices_typed sourcearity parameter_agreement arity_agreement arity
    source_shape argument_arity declared consistent parameters arity_indices same_sort
    relevant ninds hp hi readparams) as [bound complete].
  exists bound. intros fuel enough.
  destruct (complete fuel enough) as [result [accepted [agreement shapes]]].
  exists result. split; assumption.
Qed.

Theorem check_constructor_fields_complete {cf : checker_flags} {Σ : global_env_ext}
    {kn i u cd sourceparams sourceindices params indices s r md declared_body}
    (res : elaboration_resources cf) (environment : ∥ wf Σ ∥)
    (rec_compat : annotation_recursive_compatibility (Σ := Σ))
    (arguments : wf_local Σ (sourceparams ,,, cd.(cstr_args)))
    (indices_typed : ctx_inst (typing Σ) (sourceparams ,,, cd.(cstr_args))
      cd.(cstr_indices) (List.rev (lift_context #|cd.(cstr_args)| 0 sourceindices)))
    (sourcearity : wf_local Σ (sourceparams ,,, sourceindices))
    (parameter_agreement : ∥ conv_ctx Σ params sourceparams ∥)
    (arity_agreement : ∥ conv_ctx Σ (params ,,, indices) (sourceparams ,,, sourceindices) ∥)
    (arity : wf_local Σ (params ,,, indices))
    (source_shape : cd.(cstr_type) = it_mkProd_or_LetIn sourceparams
      (it_sort_of_prod cd.(cstr_args) s)
      (it_mkProd_or_LetIn cd.(cstr_args) s
        (tInd (mkInd kn i) u
          (to_extended_list_k sourceparams #|cd.(cstr_args)| ++ cd.(cstr_indices)))))
    (argument_arity : context_assumptions cd.(cstr_args) = cd.(cstr_arity))
    (declared : declared_inductive Σ (mkInd kn i) md declared_body)
    (consistent : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : md.(ind_params)@[u] = params)
    (arity_indices : declared_body.(ind_indices)@[u] = indices)
    (same_sort : declared_body.(ind_sort)@[u] = s)
    (relevant : isSortRel s r)
    ninds hp hi readparams :
  exists bound, forall fuel, bound <= fuel -> exists result,
    check_constructor (resources_at_fuel (resources_without_fuel res) fuel) environment
      kn ninds i u params indices s r hp hi (trans_local sourceparams) readparams
      (trans_constructor_body kn ninds #|sourceparams| u cd) = Some result.
Proof.
  destruct (check_constructor_fields_complete_with_agreement res environment rec_compat
    arguments indices_typed sourcearity parameter_agreement arity_agreement arity
    source_shape argument_arity declared consistent parameters arity_indices same_sort
    relevant ninds hp hi readparams) as [bound complete].
  exists bound. intros fuel enough.
  destruct (complete fuel enough) as [result [accepted agreement]].
  exists result. exact accepted.
Qed.



Theorem check_source_constructor_complete {cf : checker_flags} {Σ : global_env_ext}
    {kn m i body indices cd universes md declared_body}
    (res : elaboration_resources cf) (w : wf (arities_env Σ kn m))
    (rec_compat : annotation_recursive_compatibility (Σ := arities_env Σ kn m))
    (typed : on_constructor (lift_typing typing) Σ kn m i body indices cd universes)
    (arity : wf_local (arities_env Σ kn m) (m.(ind_params) ,,, indices))
    (declared : declared_inductive (arities_env Σ kn m) (mkInd kn i) md declared_body)
    (consistent : consistent_instance_ext (arities_env Σ kn m) md.(ind_universes)
      (abstract_ind_instance m))
    (parameters : md.(ind_params)@[abstract_ind_instance m] = m.(ind_params))
    (arity_indices : declared_body.(ind_indices)@[abstract_ind_instance m] = indices)
    (same_sort : declared_body.(ind_sort)@[abstract_ind_instance m] = body.(ind_sort))
    (relevant : isSortRel body.(ind_sort) body.(ind_relevance))
    ninds hp hi readparams :
  exists bound, forall fuel, bound <= fuel -> exists result,
    check_constructor (resources_at_fuel (resources_without_fuel res) fuel) (sq w)
      kn ninds i (abstract_ind_instance m) m.(ind_params) indices
      body.(ind_sort) body.(ind_relevance) hp hi (trans_local m.(ind_params)) readparams
      (trans_constructor_body kn ninds #|m.(ind_params)| (abstract_ind_instance m) cd)
      = Some result.
Proof.
  eapply check_constructor_fields_complete; try eassumption.
  - exact (source_constructor_context w typed).
  - exact (source_constructor_indices_typing typed).
  - apply sq. exact (cumul_ctx_pb_refl (pb := Conv) (All_local_env_app_inv arity).1).
  - apply sq. exact (cumul_ctx_pb_refl (pb := Conv) arity).
  - exact typed.(cstr_eq).
  - exact typed.(cstr_args_length).
Qed.

Lemma source_arities_declared {Σ kn m i body} :
  nth_error m.(ind_bodies) i = Some body ->
  declared_inductive (arities_env Σ kn m) (mkInd kn i)
    (arities_decl m) (arities_body body).
Proof.
  intros found. split.
  - left. reflexivity.
  - cbn. rw nth_error_map found. reflexivity.
Qed.

(** This also applies to arities rebuilt by the checker: only their own
    context and universe validity are needed. *)
Lemma abstract_arities_metadata {cf : checker_flags} {Σ : global_env_ext}
    {kn m i body}
    (w : wf (arities_env Σ kn m))
    (found : nth_error m.(ind_bodies) i = Some body)
    (same_universes : Σ.2 = m.(ind_universes))
    (universes_valid : on_udecl_prop Σ.1 Σ.2)
    (arity : wf_local (arities_env Σ kn m) (m.(ind_params) ,,, body.(ind_indices)))
    (sort_valid : wf_sort (arities_env Σ kn m) body.(ind_sort)) :
  declared_inductive (arities_env Σ kn m) (mkInd kn i)
      (arities_decl m) (arities_body body) /\
  consistent_instance_ext (arities_env Σ kn m) m.(ind_universes)
      (abstract_ind_instance m) /\
  m.(ind_params)@[abstract_ind_instance m] = m.(ind_params) /\
  body.(ind_indices)@[abstract_ind_instance m] = body.(ind_indices) /\
  body.(ind_sort)@[abstract_ind_instance m] = body.(ind_sort).
Proof.
  assert (extended : wf_ext_wk (arities_env Σ kn m)).
  { split; [exact w|exact universes_valid]. }
  assert (instance_same : declaration_instance (arities_env Σ kn m) = abstract_ind_instance m).
  { unfold declaration_instance, abstract_ind_instance, arities_env. cbn.
    now rw same_universes. }
  split; [exact (source_arities_declared found)|].
  split.
  - rw -same_universes -instance_same. exact (abstract_instance_consistent _ extended).
  - split.
    + rw -instance_same. apply abstract_typed_context_identity => //.
      exact (All_local_env_app_inv arity).1.
    + split.
      * rw -instance_same. apply abstract_context_identity => //.
        pose proof (typed_universes := env_prop_wf_local wf_types _ w _ arity).
        move: typed_universes. rw /wf_ctx_universes /app_context forallb_app.
        now move/andP => [indices_valid params_valid].
      * rw -instance_same. exact (abstract_sort_identity _ _ extended sort_valid).
Qed.

(** All constructors share one recovery fuel; certification does not add a
    bound that depends on the reconstructed arguments of an earlier check. *)
Theorem check_source_constructors_complete {cf : checker_flags} {Σ : global_env_ext}
    {kn m i body indices cds md declared_body}
    (res : elaboration_resources cf) (w : wf (arities_env Σ kn m))
    (rec_compat : annotation_recursive_compatibility (Σ := arities_env Σ kn m))
    (typed : All (fun cd => {universes &
      on_constructor (lift_typing typing) Σ kn m i body indices cd universes}) cds)
    (arity : wf_local (arities_env Σ kn m) (m.(ind_params) ,,, indices))
    (declared : declared_inductive (arities_env Σ kn m) (mkInd kn i) md declared_body)
    (consistent : consistent_instance_ext (arities_env Σ kn m) md.(ind_universes)
      (abstract_ind_instance m))
    (parameters : md.(ind_params)@[abstract_ind_instance m] = m.(ind_params))
    (arity_indices : declared_body.(ind_indices)@[abstract_ind_instance m] = indices)
    (same_sort : declared_body.(ind_sort)@[abstract_ind_instance m] = body.(ind_sort))
    (relevant : isSortRel body.(ind_sort) body.(ind_relevance))
    ninds hp hi readparams :
  exists bound, forall fuel, bound <= fuel -> exists result,
    check_constructors (resources_at_fuel (resources_without_fuel res) fuel) (sq w)
      kn ninds i (abstract_ind_instance m) m.(ind_params) indices
      body.(ind_sort) body.(ind_relevance) hp hi (trans_local m.(ind_params)) readparams
      (map (trans_constructor_body kn ninds #|m.(ind_params)| (abstract_ind_instance m)) cds)
      = Some result.
Proof.
  induction typed as [|cd cds [universes typed] tail ih].
  - exists 0. intros fuel enough. eexists. reflexivity.
  - destruct (check_source_constructor_complete res w rec_compat typed arity declared
      consistent parameters arity_indices same_sort relevant ninds hp hi readparams)
      as [head_bound head_complete].
    destruct ih as [tail_bound tail_complete].
    exists (Nat.max head_bound tail_bound). intros fuel enough.
    destruct (head_complete fuel ltac:(lia)) as [head found_head].
    destruct (tail_complete fuel ltac:(lia)) as [rest found_rest].
    cbn [map check_constructors]. rw found_head found_rest.
    eexists. reflexivity.
Qed.

(** The abstract instance obligations follow from well-formedness; callers
    need no equations about instantiated parameter or index annotations. *)
Corollary check_source_constructors_wellformed_complete
    {cf : checker_flags} {Σ : global_env_ext} {kn m i body cds}
    (res : elaboration_resources cf) (w : wf (arities_env Σ kn m))
    (rec_compat : annotation_recursive_compatibility (Σ := arities_env Σ kn m))
    (typed : All (fun cd => {universes &
      on_constructor (lift_typing typing) Σ kn m i body body.(ind_indices) cd universes}) cds)
    (found : nth_error m.(ind_bodies) i = Some body)
    (same_universes : Σ.2 = m.(ind_universes))
    (universes_valid : on_udecl_prop Σ.1 Σ.2)
    (arity : wf_local (arities_env Σ kn m) (m.(ind_params) ,,, body.(ind_indices)))
    (sort_valid : wf_sort (arities_env Σ kn m) body.(ind_sort))
    (relevant : isSortRel body.(ind_sort) body.(ind_relevance))
    ninds hp hi readparams :
  exists bound, forall fuel, bound <= fuel -> exists result,
    check_constructors (resources_at_fuel (resources_without_fuel res) fuel) (sq w)
      kn ninds i (abstract_ind_instance m) m.(ind_params) body.(ind_indices)
      body.(ind_sort) body.(ind_relevance) hp hi (trans_local m.(ind_params)) readparams
      (map (trans_constructor_body kn ninds #|m.(ind_params)| (abstract_ind_instance m)) cds)
      = Some result.
Proof.
  destruct (abstract_arities_metadata w found same_universes universes_valid arity sort_valid)
    as [declared [consistent [parameters [indices same_sort]]]].
  eapply check_source_constructors_complete; cbn; eassumption.
Qed.

Corollary check_typed_body_constructors_complete
    {cf : checker_flags} {Σ : global_env_ext} {kn m i body}
    (res : elaboration_resources cf) (source_wf : wf Σ)
    (w : wf (arities_env Σ kn m))
    (rec_compat : annotation_recursive_compatibility (Σ := arities_env Σ kn m))
    (typed : on_ind_body (lift_typing typing) Σ kn m i body)
    (found : nth_error m.(ind_bodies) i = Some body)
    (same_universes : Σ.2 = m.(ind_universes))
    (universes_valid : on_udecl_prop Σ.1 Σ.2)
    ninds hp hi readparams :
  exists bound, forall fuel, bound <= fuel -> exists result,
    check_constructors (resources_at_fuel (resources_without_fuel res) fuel) (sq w)
      kn ninds i (abstract_ind_instance m) m.(ind_params) body.(ind_indices)
      body.(ind_sort) body.(ind_relevance) hp hi (trans_local m.(ind_params)) readparams
      (map (trans_constructor_body kn ninds #|m.(ind_params)| (abstract_ind_instance m))
        body.(ind_ctors)) = Some result.
Proof.
  assert (extension : extends Σ.1 (arities_env Σ kn m).1).
  { apply strictly_extends_decls_extends_subrel.
    split; try reflexivity.
    exists [(kn, InductiveDecl (arities_decl m))]. reflexivity. }
  pose proof (arity := typed.(onArity)).
  destruct arity as [unused [s [sorted conditions]]].
  rw typed.(ind_arity_eq) in sorted.
  destruct (it_mkProd_or_LetIn_body (wfΣ := source_wf) _ _ _ _ _ sorted)
    as [T inner].
  rw app_context_nil_l in inner.
  pose proof (context_typed :=
    it_mkProd_or_LetIn_wf_local (wfΣ := source_wf) _ _ _ _ _ inner).
  destruct (it_mkProd_or_LetIn_body (wfΣ := source_wf) _ _ _ _ _ inner)
    as [U sorted_body].
  assert (constructors : All (fun cd => {universes &
    on_constructor (lift_typing typing) Σ kn m i body body.(ind_indices) cd universes})
    body.(ind_ctors)).
  { pose proof (all := typed.(onConstructors)).
    induction all; constructor; eauto. }
  eapply check_source_constructors_wellformed_complete; try eassumption.
  - eapply weakening_env_wf_local; eassumption.
  - eapply extends_wf_sort; [exact extension|].
    exact (conv_boundary_Sort_wf sorted_body).
  - exact typed.(ind_relevance_compat).
Qed.




(** Constructor completeness in the environment actually rebuilt by the first
    stage. Source field validity follows from simultaneous arity transport. *)
Corollary check_recovered_constructor_complete_with_agreement {cf : checker_flags}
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
      (ar.(ar_params) ,,, result.(cc_args)) (source.(ind_params) ,,, cd.(cstr_args)) ∥.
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
  eapply check_constructor_fields_complete_with_agreement; try eassumption.
  - exact typed.(cstr_eq).
  - exact typed.(cstr_args_length).
  - cbn in sorted |- *. rw -same_sort. exact sorted.
Qed.

Corollary check_recovered_constructor_complete {cf : checker_flags}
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
      = Some result.
Proof.
  destruct (check_recovered_constructor_complete_with_agreement ar source body res rec_compat
    one_body fresh source_universes target_universes valid source_context same_sort
    parameters_related arity_related compatible typed relevant ninds hp hi readparams)
    as [bound complete].
  exists bound. intros fuel enough.
  destruct (complete fuel enough) as [result [accepted agreement]].
  exists result. exact accepted.
Qed.

(** A fixed recovered arity block admits one fuel bound for its entire
    constructor list. *)
Corollary check_recovered_constructors_complete_with_agreement {cf : checker_flags}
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
    ∥ All2 (fun rebuilt original =>
      conv_ctx (recovered_arities_environment ar)
        (ar.(ar_params) ,,, rebuilt.(cstr_args))
        (source.(ind_params) ,,, original.(cstr_args)))
      (cstrs_bodies (map (trans_constructor_body kn ninds #|source.(ind_params)|
        (abstract_ind_instance source)) cds) result) cds ∥.
Proof.
  induction typed as [|cd cds [universes typed] tail ih].
  - exists 0. intros fuel enough. eexists. split; [reflexivity|exact (sq All2_nil)].
  - destruct (check_recovered_constructor_complete_with_agreement ar source body res rec_compat
      one_body fresh source_universes target_universes valid source_context same_sort
      parameters_related arity_related compatible typed relevant ninds hp hi readparams)
      as [head_bound head_complete].
    destruct ih as [tail_bound tail_complete].
    exists (Nat.max head_bound tail_bound). intros fuel enough.
    destruct (head_complete fuel ltac:(lia)) as [head [found_head head_agreement]].
    destruct (tail_complete fuel ltac:(lia)) as [rest [found_rest rest_agreement]].
    cbn [map check_constructors]. rw found_head found_rest.
    eexists. split; [reflexivity|].
    cbn [cstrs_bodies All_hd All_tl cstr_decl].
    destruct head_agreement as [head_agreement].
    destruct rest_agreement as [rest_agreement].
    apply sq. constructor; assumption.
Qed.

Corollary check_recovered_constructors_complete {cf : checker_flags}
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
      = Some result.
Proof.
  destruct (check_recovered_constructors_complete_with_agreement ar source body res rec_compat
    one_body fresh source_universes target_universes valid source_context same_sort
    parameters_related arity_related compatible typed relevant ninds hp hi readparams)
    as [bound complete].
  exists bound. intros fuel enough.
  destruct (complete fuel enough) as [result [accepted agreement]].
  exists result. exact accepted.
Qed.
