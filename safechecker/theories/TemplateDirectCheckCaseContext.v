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
From MetaRocq.SafeChecker Require Import TemplateCaseTyping TemplateCaseCompleteness PCUICCaseParameters TemplateConversionFoundations.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICWeakeningTyp PCUICRenameTyp.
From Stdlib Require Import ssreflect ssrbool Lia.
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
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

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
End CaseContexts.
