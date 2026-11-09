(* Distributed under the terms of the MIT license. *)
(** * The parameters of a case, and what they move

    A case's PARAMETERS instantiate the declared contexts a match reads: the
    predicate's own context, each branch's context, and the conclusion of each
    constructor. These are the facts about that instantiation which both the
    conversion view and the Template readback need, so they live below both:
    the view's congruences compare two nodes whose parameters differ, and the
    readback compares a reconstructed node against its reference.

    Nothing here mentions a checker. Each lemma is either a commutation of the
    instantiation with lifting, or the declaration's own typing read under the
    substitution the parameters make. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases PCUICEquality
  PCUICConversionBoundary PCUICCtxInst PCUICSubslet PCUICSubstitution
  PCUICProofSubstitution PCUICCaseInstantiation PCUICUnivSubst PCUICGlobalEnv PCUICWfUniverses
  PCUICContextSubst PCUICLiftSubst PCUICClosed.
From MetaRocq.PCUIC.Conversion Require Import PCUICAlphaCase PCUICUnivSubstitutionConv PCUICInstConv.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp PCUICWeakeningEnvTyp PCUICSubstCongr
  PCUICContextConversionTyp PCUICClosedTyp PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICRenameConv PCUICWeakeningConv.
From MetaRocq.PCUIC Require Import PCUICInstDef PCUICSigmaCalculus.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Open Scope sigma_scope.

(** The arguments of a canonical inductive or constructor application, typed:
    the parameters, which the instance types and weakening carries under a
    context, and the index variables, which the context itself types. *)
Lemma lift_typed_certificates {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ args} Δ (hwΔ : wf_local Σ (Γ ,,, Δ))
    (certificates : All (fun a => ∑ A, typing Σ Γ a A) args) :
    All (fun a => ∑ A, typing Σ (Γ ,,, Δ) a A) (map (lift0 #|Δ|) args).
Proof.
  induction certificates as [|arg args [A ht] tail ih]; cbn; [constructor|].
  constructor; [|exact ih].
  exists (lift0 #|Δ| A). exact (weakening Σ Γ Δ _ _ wfΣ hwΔ ht).
Qed.

Lemma to_extended_list_typed {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} {Γ}
    (Δ Ξ : context) (size : #|Ξ| = #|Δ|) (hwΔ : wf_local Σ (Γ ,,, Δ)) :
    All (fun a => ∑ A, typing Σ (Γ ,,, Δ) a A) (to_extended_list Ξ).
Proof.
  pose proof (shapes := to_extended_list_lift_above Ξ).
  induction (to_extended_list Ξ) as [|a l ih] in shapes |- *; [constructor|].
  pose proof (head := Forall_inv shapes).
  constructor; [|exact (ih (Forall_inv_tail shapes))].
  destruct a; try (exfalso; destruct head as [m [absurd bd]]; discriminate absurd).
  assert (bound : n < #|Γ ,,, Δ|)
    by (destruct head as [m [same bd]]; injection same as <-;
        unfold app_context; len; try lia).
  apply nth_error_Some in bound.
  destruct (nth_error (Γ ,,, Δ) n) as [decl|] eqn:found; [|contradiction].
  exists (lift0 (S n) decl.(decl_type)). eapply type_Rel; [exact hwΔ|exact found].
Qed.

Lemma typed_constructor_arguments {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ ind k u args T md id cd}
    (declared : declared_constructor Σ (ind, k) md id cd)
    (typed : typing Σ Γ (tConstruct ind k u args) T) :
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd u)).
Proof.
  depind typed.
  - assert (same : mdecl = md /\ idecl = id /\ cdecl = cd).
    { pose proof declared as left. pose proof d as right.
      unshelve eapply declared_constructor_to_gen in left; tea.
      unshelve eapply declared_constructor_to_gen in right; tea.
      destruct (declared_constructor_inj left right) as [same_md [same_id same_cd]].
      split; [exact same_md|]. split; [exact same_id|exact (eq_sym same_cd)]. }
    destruct same as [-> [-> ->]]. assumption.
  - eauto.
  - eauto.
  - eauto.
Qed.

Section CaseParameters.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma lift_instantiated_case_context n params u Ξ :
    closedn_ctx #|params| Ξ ->
    lift_context n 0 (inst_case_context params u Ξ) =
      inst_case_context (map (lift0 n) params) u Ξ.
Proof.
  intro closed. rw /inst_case_context distr_lift_subst_context List.length_rev Nat.add_0_r.
  rw closed_ctx_lift ?closedn_subst_instance_context // map_rev //.
Qed.

Lemma lift_recovered_predicate_context {ind md id p} n
    (declared : declared_inductive Σ ind md id) (predicate_shape : wf_predicate md id p) :
    lift_context n 0 (case_predicate_context ind md id p) =
      case_predicate_context_gen ind md id (map (lift0 n) p.(pparams)) p.(puinst)
        (forget_types p.(pcontext)).
Proof.
  rw /case_predicate_context /case_predicate_context_gen /pre_case_predicate_context_gen.
  rw -rename_context_lift_context rename_context_set_binder_name.
  - rw inst_case_context_length ind_predicate_context_length.
    unfold forget_types. rw length_map. exact (wf_predicate_length_pcontext predicate_shape).
  - rw rename_context_lift_context lift_instantiated_case_context //.
    rw (wf_predicate_length_pars predicate_shape) (declared_minductive_ind_npars (wfΣ := wfΣ) declared).
    eapply PCUICClosed.closed_ind_predicate_context; [exact declared|].
    exact (declared_minductive_closed (wfΣ := wfΣ) (proj1 declared)).
Qed.


(** Parameter substitution also compares declaration terms beneath the
    constructor or index binders. This comparison needs no typing premise
    for the yet-to-be-built predicate or branch result type. *)
Lemma recovered_declaration_term_conversion {Γ Ξ Θ s s' t T}
    (hwΓ : wf_local Σ Γ)
    (substitutions : conv_subslet2 (Σ := Σ) Γ s s' Ξ Ξ)
    (typed : typing Σ (Γ ,,, Ξ ,,, Θ) t T) :
    cumulSpec0 typing Σ (Γ ,,, subst_context s 0 Θ) Conv
      (subst s #|Θ| t) (subst s' #|Θ| t) (subst s #|Θ| T).
Proof.
  pose proof (hw := typing_wf_local typed).
  pose proof (hwΞ := (All_local_env_app_inv hw).1).
  pose proof (base := conv_subslet2_conv_subst (wfΣ := wfΣ) hwΓ hwΞ hwΞ
    (cumul_ctx_pb_refl hwΞ) substitutions).
  assert (contexts : All_local_env (lift_typing1
    (fun Δ a A => typing Σ Δ a A * sc_pred (Σ := Σ) Δ a A)) (Γ ,,, Ξ ,,, Θ)).
  { eapply All_local_env_impl; [exact hw|]. intros Δ j hj.
    eapply lift_typing_impl; [exact hj|]. intros a A ha.
    split; [exact ha|exact (typing_subst_congr (wfΣ := wfΣ) ha)]. }
  pose proof (extended := conv_subst_app (wfΣ := wfΣ) base contexts).
  pose proof (compared := typing_subst_congr (wfΣ := wfΣ) typed _ _ _ _ _ extended).
  rw -subst_context0_inst_context -!subst_inst in compared. exact compared.
Qed.



Lemma constructor_conclusion_parameter_substitution {ind md cd u params s}
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : context_subst (subst_instance u md.(ind_params)) params s) :
    subst s #|cd.(cstr_args)|
      ((cstr_concl ind.(inductive_mind) md ind.(inductive_ind) cd)@[u]) =
    tInd ind u (map (lift0 #|cd.(cstr_args)|) params ++
      map (subst (List.rev params) #|cd.(cstr_args)|)
        (map (expand_lets_k (subst_instance u md.(ind_params)) #|cd.(cstr_args)|)
          (map (subst_instance u) cd.(cstr_indices)))).
Proof.
  unfold cstr_concl. cbn -[subst_instance_instance abstract_ind_instance].
  pose proof (identity := subst_instance_id_mdecl Σ u md instance).
  change (subst_instance_instance u (abstract_ind_instance md) = u) in identity.
  rw identity !map_app PCUICUnivSubst.map_subst_instance_to_extended_list_k.
  destruct ind. f_equal. f_equal.
  - rw -(Nat.add_0_r #|cd.(cstr_args)|) to_extended_list_k_lift map_map_compose.
    transitivity (map (lift0 #|cd.(cstr_args)|)
      (map (subst0 s) (to_extended_list (subst_instance u md.(ind_params))))).
    + rw to_extended_list_subst_instance map_map_compose. apply map_ext. intro t.
      now rw Nat.add_0_r -(commut_lift_subst_rec _ _ _ 0 0).
    + now rw (context_subst_subst_to_extended_list_k parameters).
  - rw !map_map_compose. apply map_ext. intro t.
    exact (context_subst_subst_expand_lets _ _ _ _ _ parameters).
Qed.

Lemma reconstructed_branch_conclusion_conversion {Γ ind k md id cd u params params'}
    (hwΓ : wf_local Σ Γ) (declared : declared_constructor Σ (ind, k) md id cd)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ params params'
      (List.rev (subst_instance u md.(ind_params)))) :
    cumulSpec0 typing Σ (Γ ,,, inst_case_context params u (cstr_branch_context ind md cd)) Conv
      (tInd ind u (map (lift0 #|cd.(cstr_args)|) params ++
        map (subst (List.rev params) #|cd.(cstr_args)|)
          (map (expand_lets_k (subst_instance u md.(ind_params)) #|cd.(cstr_args)|)
            (map (subst_instance u) cd.(cstr_indices)))))
      (tInd ind u (map (lift0 #|cd.(cstr_args)|) params' ++
        map (subst (List.rev params') #|cd.(cstr_args)|)
          (map (expand_lets_k (subst_instance u md.(ind_params)) #|cd.(cstr_args)|)
            (map (subst_instance u) cd.(cstr_indices)))))
      (tSort id.(ind_sort)@[u]).
Proof.
  pose proof (conclusion := conv_boundary_cstr_conclusion (wfΣ := wfΣ) hwΓ declared instance).
  unfold cstr_telescope in conclusion. rw app_context_assoc in conclusion.
  pose proof (hwParams := (All_local_env_app_inv (typing_wf_local conclusion)).1).
  destruct (cumul_ctx_inst_subslet (wfΣ := wfΣ) hwParams parameters)
    as [right [s [s' [sub [sub' compared]]]]].
  pose proof (conversion := recovered_declaration_term_conversion hwΓ compared conclusion).
  assert (count : context_assumptions md.(ind_params) = #|params|).
  { pose proof (bound := context_subst_assumptions_length sub).
    now rw context_assumptions_subst_instance in bound. }
  rw (subst_context_params_expand_lets_gen u md cd.(cstr_args) params s count sub) in conversion.
  rw subst_instance_length in conversion.
  rw (constructor_conclusion_parameter_substitution (ind := ind) instance sub)
    (constructor_conclusion_parameter_substitution (ind := ind) instance sub') in conversion.
  exact conversion.
Qed.

(** The same conversion, from the parameters' SUBSTITUTION relation instead of
    from their walk: a consumer that has split a longer walk at the parameters
    holds the substitutions, not the walk. *)
Lemma reconstructed_branch_conclusion_conversion_sub {Γ ind k md id cd u params params' s s'}
    (hwΓ : wf_local Σ Γ) (declared : declared_constructor Σ (ind, k) md id cd)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (count : context_assumptions md.(ind_params) = #|params|)
    (sub : context_subst (subst_instance u md.(ind_params)) params s)
    (sub' : context_subst (subst_instance u md.(ind_params)) params' s')
    (compared : conv_subslet2 (Σ := Σ) Γ s s'
      (subst_instance u md.(ind_params)) (subst_instance u md.(ind_params))) :
    cumulSpec0 typing Σ
      (Γ ,,, inst_case_context params u (cstr_branch_context ind md cd)) Conv
      (tInd ind u (map (lift0 #|cd.(cstr_args)|) params ++
        map (subst (List.rev params) #|cd.(cstr_args)|)
          (map (expand_lets_k (subst_instance u md.(ind_params)) #|cd.(cstr_args)|)
            (map (subst_instance u) cd.(cstr_indices)))))
      (tInd ind u (map (lift0 #|cd.(cstr_args)|) params' ++
        map (subst (List.rev params') #|cd.(cstr_args)|)
          (map (expand_lets_k (subst_instance u md.(ind_params)) #|cd.(cstr_args)|)
            (map (subst_instance u) cd.(cstr_indices)))))
      (tSort id.(ind_sort)@[u]).
Proof.
  pose proof (conclusion := conv_boundary_cstr_conclusion (wfΣ := wfΣ) hwΓ
    declared instance).
  unfold cstr_telescope in conclusion. rw app_context_assoc in conclusion.
  pose proof (conversion := recovered_declaration_term_conversion hwΓ compared
    conclusion).
  rw (subst_context_params_expand_lets_gen u md cd.(cstr_args) params s count sub)
    in conversion.
  rw subst_instance_length in conversion.
  rw (constructor_conclusion_parameter_substitution (ind := ind) instance sub)
     (constructor_conclusion_parameter_substitution (ind := ind) instance sub')
    in conversion.
  exact conversion.
Qed.

(** Substituting the parameters in the declared constructor conclusion gives
    exactly the indices used by the generated branch type. Constructor lets
    remain in the branch context and are not treated as arguments. *)
Definition recovered_branch_conclusion {Γ ind k md id cd u params}
    (hwΓ : wf_local Σ Γ) (declared : declared_constructor Σ (ind, k) md id cd)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : ctx_inst (typing Σ) Γ params (List.rev (subst_instance u md.(ind_params)))) :
    typing Σ (Γ ,,, inst_case_context params u (cstr_branch_context ind md cd))
      (tInd ind u (map (lift0 #|cd.(cstr_args)|) params ++
        map (subst (List.rev params) #|cd.(cstr_args)|)
          (map (expand_lets_k (subst_instance u md.(ind_params)) #|cd.(cstr_args)|)
            (map (subst_instance u) cd.(cstr_indices)))))
      (tSort id.(ind_sort)@[u]).
Proof.
  pose proof (conclusion := conv_boundary_cstr_conclusion (wfΣ := wfΣ) hwΓ declared instance).
  unfold cstr_telescope in conclusion. rw app_context_assoc in conclusion.
  pose proof (hwParams := (All_local_env_app_inv (typing_wf_local conclusion)).1).
  pose proof (substitution := ctx_inst_subslet hwParams parameters).
  pose proof (sub := ctx_inst_context_subst parameters).
  assert (count : context_assumptions md.(ind_params) = #|params|).
  { pose proof (bound := ctx_inst_length parameters).
    now rw context_assumptions_rev context_assumptions_subst_instance in bound. }
  pose proof (typed := PCUICSubstitution.substitution (wfΣ := wfΣ) substitution conclusion).
  rw (subst_context_params_expand_lets_gen u md cd.(cstr_args) params
    (ctx_inst_sub parameters) count sub) in typed.
  rw subst_instance_length in typed.
  unfold cstr_concl in typed. cbn -[subst_instance_instance abstract_ind_instance] in typed.
  pose proof (instance_identity := subst_instance_id_mdecl Σ u md instance).
  change (subst_instance_instance u (abstract_ind_instance md) = u) in instance_identity.
  rw instance_identity !map_app PCUICUnivSubst.map_subst_instance_to_extended_list_k in typed.
  assert (parameter_args : map (subst (ctx_inst_sub parameters) #|cd.(cstr_args)|)
      (to_extended_list_k md.(ind_params) #|cd.(cstr_args)|) =
      map (lift0 #|cd.(cstr_args)|) params).
  { rw -(Nat.add_0_r #|cd.(cstr_args)|) to_extended_list_k_lift !map_map_compose.
    transitivity (map (lift0 #|cd.(cstr_args)|)
      (map (subst0 (ctx_inst_sub parameters)) (to_extended_list (subst_instance u md.(ind_params))))).
    - rw to_extended_list_subst_instance map_map_compose. apply map_ext. intro t.
      now rw Nat.add_0_r -(commut_lift_subst_rec _ _ _ 0 0).
    - now rw (context_subst_subst_to_extended_list_k sub). }
  rw parameter_args in typed.
  assert (index_args : map (subst (ctx_inst_sub parameters) #|cd.(cstr_args)|)
      (map (subst_instance u) cd.(cstr_indices)) =
      map (subst (List.rev params) #|cd.(cstr_args)|)
        (map (expand_lets_k (subst_instance u md.(ind_params)) #|cd.(cstr_args)|)
          (map (subst_instance u) cd.(cstr_indices)))).
  { rw !map_map_compose. apply map_ext. intro t.
    exact (context_subst_subst_expand_lets _ _ _ _ _ sub). }
  rw index_args in typed. destruct ind. exact typed.
Defined.

End CaseParameters.
