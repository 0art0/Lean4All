(* Distributed under the terms of the MIT license. *)
(** * Declaration-derived case contexts

    Instantiating the parameters of a telescope's self-application gives the
    canonical inductive head in its index context. This certificate is proved
    directly, without recovering or checking the canonical arguments again. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCtxInst
  PCUICContextSubst PCUICSubstitution PCUICCases
  PCUICCaseInstantiation PCUICConversionBoundary PCUICLiftSubst PCUICInstDef PCUICAnnotatedSpine PCUICEquality PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICContextSelfInstantiation PCUICUnivSubstitutionConv PCUICAlphaCase PCUICConstructorObserver.
From MetaRocq.SafeChecker Require Import TemplateCaseTyping TemplateCaseCompleteness PCUICCaseParameters TemplateConversionFoundations TemplateConversion.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICWeakeningTyp PCUICRenameTyp PCUICWeakeningEnvTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma direct_context_subst_lifted_arguments Δ args subs n
    (certified : context_subst Δ args subs) :
  map (subst subs n) (to_extended_list_k Δ n) = map (lift0 n) args.
Proof.
  rw -(context_subst_subst_to_extended_list_k certified).
  replace (to_extended_list_k Δ n) with (to_extended_list_k Δ (n + 0)) by now rw Nat.add_0_r.
  rw to_extended_list_k_lift !map_map.
  apply map_ext. intro t. symmetry. now apply commut_lift_subst_rec.
Qed.

Section CaseContexts.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma direct_inductive_parameter_head Γ ind md id u params
    (wfΓ : wf_local Σ Γ) (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : ctx_inst (typing Σ) Γ params (List.rev (subst_instance u md.(ind_params)))) :
  typing Σ (Γ ,,, inst_case_context params u (expand_lets_ctx md.(ind_params) id.(ind_indices)))
    (tInd ind u (map (lift0 #|expand_lets_ctx md.(ind_params) id.(ind_indices)|) params ++
      to_extended_list (expand_lets_ctx md.(ind_params) id.(ind_indices))))
    (tSort id.(ind_sort)@[u]).
Proof.
  pose proof (boundary := (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared instance).1).
  pose proof (closed := (conv_boundary_ind_telescope (wfΣ := wfΣ) localenv_nil declared instance).1).
  rw app_context_nil_l in closed.
  pose proof (arguments := ctx_inst_closed_self (wfΣ := wfΣ) closed wfΓ).
  pose proof (head := type_Ind Σ (Γ ,,, ind_telescope md id u) ind u
    (to_extended_list (ind_telescope md id u)) md id boundary declared instance arguments).
  unfold ind_telescope in boundary, head.
  rw subst_instance_app_ctx app_context_assoc in boundary, head.
  pose proof (parameterContext := (All_local_env_app_inv boundary).1).
  pose proof (sub := ctx_inst_subslet (wfΣ := wfΣ) parameterContext parameters).
  pose proof (typed := substitution (wfΣ := wfΣ) sub head).
  cbn [subst] in typed.
  rw /to_extended_list to_extended_list_k_app_ctx map_app Nat.add_0_r in typed.
  rw (direct_context_subst_lifted_arguments _ _ _ _ (ctx_inst_context_subst parameters)) in typed.
  rw (map_subst_to_extended_list_k_lt (ctx_inst_sub parameters)
    (subst_instance u id.(ind_indices)) 0 #|subst_instance u id.(ind_indices)| ltac:(lia)) in typed.
  rw PCUICLiftSubst.map_subst_instance_to_extended_list_k in typed.
  assert (count : context_assumptions md.(ind_params) = #|params|).
  { pose proof (ctx_inst_length parameters) as count.
    now rw context_assumptions_rev context_assumptions_subst_instance in count. }
  rw (subst_context_params_expand_lets_gen u md id.(ind_indices) params (ctx_inst_sub parameters)
    count (ctx_inst_context_subst parameters)) in typed.
  rw expand_lets_ctx_length subst_instance_length in typed |- *.
  rw observer_expand_lets_context_variables.
  exact typed.
Qed.

Lemma direct_predicate_context_wf Γ ind md id u params
    (wfΓ : wf_local Σ Γ) (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : ctx_inst (typing Σ) Γ params (List.rev (subst_instance u md.(ind_params)))) :
  wf_local Σ (Γ ,,, inst_case_context params u (ind_predicate_context ind md id)).
Proof.
  exact (recovered_predicate_context_wf wfΣ wfΓ declared instance parameters
    (direct_inductive_parameter_head _ _ _ _ _ _ wfΓ declared instance parameters)).
Qed.
Lemma direct_branch_type_sorting Γ ci md id p i cd br
    (wfΓ : wf_local Σ Γ)
    (declared : declared_constructor Σ (ci.(ci_ind), i) md id cd)
    (shape : wf_predicate md id p)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (parameters : ctx_inst (typing Σ) Γ p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))))
    (returns : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) (tSort p.(psort)))
    (cached : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
    (wfBranch : wf_local Σ
      (Γ ,,, case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd)) :
    typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p br
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) i cd).1)
      (case_branch_type ci.(ci_ind) md id p br
        (case_motive (case_predicate_context ci.(ci_ind) md id p) p) i cd).2
      (tSort p.(psort)).
Proof.
  pose (Δ := case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd).
  pose (nargs := #|cd.(cstr_args)|).
  assert (length : #|Δ| = nargs).
  { unfold Δ. rw (case_branch_context_eq cached) inst_case_branch_context_length.
    pose proof (size := All2_length cached). now rw cstr_branch_context_length in size. }
  pose (indices := map (subst (List.rev p.(pparams)) nargs)
    (map (expand_lets_k (subst_instance p.(puinst) md.(ind_params)) nargs)
      (map (subst_instance p.(puinst)) cd.(cstr_indices)))).
  assert (conclusion : typing Σ (Γ ,,, Δ)
    (tInd ci.(ci_ind) p.(puinst) (map (lift0 nargs) p.(pparams) ++ indices))
    (tSort id.(ind_sort)@[p.(puinst)])).
  { pose proof (canonical := recovered_branch_conclusion wfΣ wfΓ declared instance parameters).
    eapply context_cumulativity_typing; [|exact wfBranch|exact canonical].
    apply alpha_names_cc; [|exact wfBranch].
    unfold Δ. rw (case_branch_context_eq cached). now apply inst_case_context_alpha. }
  assert (constructor : typing Σ (Γ ,,, Δ)
    (tConstruct ci.(ci_ind) i p.(puinst)
      (map (lift0 nargs) p.(pparams) ++ to_extended_list cd.(cstr_args)))
    (tInd ci.(ci_ind) p.(puinst) (map (lift0 nargs) p.(pparams) ++ indices))).
  { pose proof (canonical := declared_observer_constructor_with_lets (wfΣ := wfΣ)
      wfΓ declared instance parameters).
    eapply context_cumulativity_typing; [|exact wfBranch|exact canonical].
    apply alpha_names_cc; [|exact wfBranch].
    unfold Δ. rw (case_branch_context_eq cached). now apply inst_case_context_alpha. }
  pose proof (spine := reconstructed_branch_spine wfΣ (proj1 declared) shape instance cache
    (typing_wf_local returns) wfBranch ltac:(rw length; exact conclusion)
    ltac:(rw length; exact constructor)).
  rw length in spine.
  pose (predctx := case_predicate_context ci.(ci_ind) md id p).
  pose (ptel := lift_context nargs 0 predctx).
  assert (sorted : typing Σ (Γ ,,, predctx) (tSort p.(psort)) (tSort (Sort.super p.(psort)))).
  { apply type_Sort; [exact (typing_wf_local returns)|exact (typing_wf_sort wfΣ returns)]. }
  pose proof (motive := type_annotated_lambda_prod (wfΣ := wfΣ) returns sorted).
  pose proof (motive_type := type_annotated_prod sorted).
  assert (lifted_motive : typing Σ (Γ ,,, Δ)
    (lift0 nargs (case_motive predctx p))
    (it_mkProd_or_LetIn ptel (Sort.super p.(psort)) (tSort p.(psort)))).
  { pose proof (typed := weakening Σ Γ Δ _ _ wfΣ wfBranch motive).
    rw length lift_it_mkProd_or_LetIn in typed. exact typed. }
  assert (lifted_type : typing Σ (Γ ,,, Δ)
    (it_mkProd_or_LetIn ptel (Sort.super p.(psort)) (tSort p.(psort)))
    (tSort (it_sort_of_prod predctx (Sort.super p.(psort))))).
  { pose proof (typed := weakening Σ Γ Δ _ _ wfΣ wfBranch motive_type).
    rw length lift_it_mkProd_or_LetIn in typed. exact typed. }
  exact (type_app_spine_sort (wfΣ := wfΣ) spine lifted_motive lifted_type).
Qed.
Lemma direct_predicate_context_trans {Γ ci p md id rawmd rawid}
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (cons : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
 (conv_pctx : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
 (parameters : ctx_inst (typing Σ) Γ p.(pparams)
   (List.rev (subst_instance p.(puinst) md.(ind_params))))
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid) :
 template_predicate_context ci rawmd rawid (template_erased_predicate p) =
 Some (trans_local (case_predicate_context ci.(ci_ind) md id p)).
Proof.
 unfold template_predicate_context.
 cbn [template_erased_predicate].
 rw (template_indices_context_trans _ _ _ _ _ _ _ block body parameters).
 unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
 rw inst_case_ind_predicate_context.
 assert (count : context_assumptions md.(ind_params) = #|p.(pparams)|).
 { pose proof (size := ctx_inst_length parameters).
   now rw context_assumptions_rev context_assumptions_subst_instance in size. }
 rw (case_predicate_head_args count (subst_instance_id_mdecl Σ _ _ cons)).
 change (Ast.pcontext (template_erased_predicate p)) with (map decl_name p.(pcontext)).
 unfold forget_types.
 destruct p.(pcontext) as [|d ctx] eqn:cache.
 - pose proof (size := All2_length conv_pctx). rw ind_predicate_context_length in size. discriminate.
 - cbn [map map2].
   assert (size : #|map decl_name ctx| = #|inst_case_context p.(pparams) p.(puinst) (expand_lets_ctx md.(ind_params) id.(ind_indices))|).
   { rw length_map inst_case_context_length expand_lets_ctx_length.
     pose proof (sizes := All2_length conv_pctx). rw ind_predicate_context_length in sizes. cbn in sizes. lia. }
   rw (template_context_names_trans _ _ size).
   rw template_context_arguments_trans (template_extended_names _ _ _ size).
   rw to_extended_list_k_subst PCUICLiftSubst.map_subst_instance_to_extended_list_k.
   assert (len : #|trans_local (map2 set_binder_name (map decl_name ctx)
       (inst_case_context p.(pparams) p.(puinst) (expand_lets_ctx md.(ind_params) id.(ind_indices))))| =
       #|expand_lets_ctx md.(ind_params) id.(ind_indices)|).
   { rw trans_local_length (template_named_context_length _ _ size) inst_case_context_length. reflexivity. }
   rw len. cbn [trans_local map trans_decl set_binder_name trans].
   change (Ast.puinst (template_erased_predicate p)) with p.(puinst).
   change (Ast.pparams (template_erased_predicate p)) with (map trans p.(pparams)).
   assert (lifted : map (Ast.lift #|expand_lets_ctx md.(ind_params) id.(ind_indices)| 0)
     (map trans p.(pparams)) = map trans
       (map (lift0 #|expand_lets_ctx md.(ind_params) id.(ind_indices)|) p.(pparams))).
   { rw !map_map. apply map_ext. intro a. symmetry. apply trans_lift. }
   rw lifted -map_app. reflexivity.
Qed.

Lemma direct_case_arguments {Γ ind md id u args rawparams rawindices}
    (declared : declared_inductive Σ ind md id)
    (typed : ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id u)))
    (erased : map trans args = rawparams ++ rawindices)
    (count : #|rawparams| = md.(ind_npars)) :
  ∑ params indices,
    ((args = params ++ indices) * (map trans params = rawparams) * (map trans indices = rawindices)) *
    ctx_inst (typing Σ) Γ params (List.rev (subst_instance u md.(ind_params))).
Proof.
  unfold ind_telescope in typed.
  rw subst_instance_app_ctx /app_context rev_app_distr in typed.
  destruct (ctx_inst_app_inv typed) as [parameters rest]. clear rest.
  rw context_assumptions_rev context_assumptions_subst_instance
    (onNpars (on_declared_inductive (wfΣ := wfΣ) declared).1) in parameters.
  pose proof (size := ctx_inst_length parameters).
  rw context_assumptions_rev context_assumptions_subst_instance
    (onNpars (on_declared_inductive (wfΣ := wfΣ) declared).1) in size.
  assert (parts : map trans (firstn md.(ind_npars) args) ++ map trans (skipn md.(ind_npars) args) = rawparams ++ rawindices).
  { now rw -map_app firstn_skipn. }
  apply app_inj_length_l in parts as [params_erased indices_erased]; [|now rw length_map size count].
  exists (firstn md.(ind_npars) args), (skipn md.(ind_npars) args).
  repeat split; try assumption. now rw firstn_skipn.
Qed.

End CaseContexts.
