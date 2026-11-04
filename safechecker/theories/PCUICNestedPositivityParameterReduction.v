(* Distributed under the terms of the MIT license. *)
(** Reducing actual parameters preserves computational absence after
    substitution, including index-domain and index-definition checks. Closure,
    the absent suffix and argument counts are preserved as well. This does not
    yet transport the positive constructor-field payloads of an opening. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
 PCUICTyping PCUICClosed PCUICGuardSpecification PCUICPositivityReduction.
From MetaRocq.SafeChecker Require Import PCUICPositivityPreservation
 PCUICNestedPositivityAbsenceReduction PCUICPositivitySkeleton
 PCUICNestedPositivityBinderNormalization.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Definition nested_occurrence_improves name (t u:term) := no_ind_occ name t -> no_ind_occ name u.
Lemma nested_substitution_occurrence_improves name values results
 (related:All2(nested_occurrence_improves name)values results) t k :
 no_ind_occ name(subst values k t) -> no_ind_occ name(subst results k t).
Proof.
 induction t in k |- * using term_forall_list_ind; intro absent;
 cbn in *; autorewrite with map;
 unfold test_predicate,test_branch,test_def in *;
 repeat(rtoProp;cbn in *;solve_all); try easy.
 destruct(Nat.leb k n); [|reflexivity].
 destruct(nth_error values(n-k)) as [value|] eqn:selected.
 - destruct(All2_nth_error_Some _ _ related selected) as [result [found improves]].
   rw found no_ind_occ_lift. rw no_ind_occ_lift in absent. exact(improves absent).
 - rw (All2_nth_error_None (n-k) related selected). reflexivity.
Qed.
Lemma nested_substitution_context_occurrence_improves name values results
 (related:All2(nested_occurrence_improves name)values results) Γ k :
 test_context(no_ind_occ name)(subst_context values k Γ) ->
 test_context(no_ind_occ name)(subst_context results k Γ).
Proof.
 induction Γ as [|[na [b|] T s] Γ ih]; rw ?subst_context_snoc; cbn;
 unfold test_decl,subst_decl,map_decl; cbn; intro absent;
 repeat rtoProp; try easy.
 all: repeat split.
 all: try now apply ih.
 all: eapply nested_substitution_occurrence_improves; eassumption.
Qed.
Section Reduction.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ) name (fresh:lookup_env Σ name=None).
Lemma nested_parameters_occurrence_improves Γ values results
 (reduces:All2(positivity_reduction Σ Γ)values results) :
 All2(nested_occurrence_improves name)values results.
Proof. eapply All2_impl; [exact reduces|]. intros a b steps absent.
 exact(nested_no_ind_occ_reduction wfΣ name fresh Γ a b steps absent). Qed.
Theorem nested_indices_parameter_reduction Γ parameters results u parameter_context body
 (reduces:All2(positivity_reduction Σ Γ)parameters results) :
 nested_indices_nonrecursive name u parameter_context parameters body ->
 nested_indices_nonrecursive name u parameter_context results body.
Proof.
 unfold nested_indices_nonrecursive. apply nested_substitution_context_occurrence_improves.
 apply All2_rev. exact(nested_parameters_occurrence_improves _ _ _ reduces).
Qed.
Theorem nested_instantiated_occurrence_parameter_reduction Γ parameters results u t
 (reduces:All2(positivity_reduction Σ Γ)parameters results) :
 no_ind_occ name(nested_constructor_instance u parameters t) ->
 no_ind_occ name(nested_constructor_instance u results t).
Proof.
 unfold nested_constructor_instance. apply nested_substitution_occurrence_improves.
 apply All2_rev. exact(nested_parameters_occurrence_improves _ _ _ reduces).
Qed.
Lemma nested_parameters_absent_reduction Γ parameters results
 (reduces:All2(positivity_reduction Σ Γ)parameters results) :
 All(fun occurrence_term => Box(no_block_occ name Γ occurrence_term))parameters -> All(fun occurrence_term => Box(no_block_occ name Γ occurrence_term))results.
Proof.
 intro absent. pose proof(All2_All_mix_left absent reduces) as paired.
 eapply All2_All_right; [exact paired|]. intros a b [[free] steps]. constructor.
 induction steps; [exact free|]. apply IHsteps. eapply nested_no_block_occ_step; eassumption.
Qed.
Lemma nested_parameters_closed_reduction Γ parameters results k
 (reduces:All2(positivity_reduction Σ Γ)parameters results) :
 forallb(closedn k)parameters -> forallb(closedn k)results.
Proof.
 intro closed. pose proof(All2_All_mix_left (forallb_All _ _ closed) reduces) as paired.
 apply All_forallb. eapply All2_All_right; [exact paired|]. intros a b [closed_arg steps].
 eapply positivity_reduction_closed; eassumption.
Qed.
Theorem nested_opening_side_conditions_reduction Γ parameters results u parameter_context body nrec ind
 (reduces:All2(positivity_reduction Σ Γ)parameters results) :
 nested_indices_nonrecursive name u parameter_context(firstn(context_assumptions parameter_context)parameters)body ->
 All(fun occurrence_term => Box(no_block_occ name Γ occurrence_term))(skipn nrec parameters) ->
 closedn #|Γ|(tInd ind u parameters) ->
 nested_indices_nonrecursive name u parameter_context(firstn(context_assumptions parameter_context)results)body *
 All(fun occurrence_term => Box(no_block_occ name Γ occurrence_term))(skipn nrec results) *
 closedn #|Γ|(tInd ind u results) * (#|parameters|=#|results|).
Proof.
 intros indices suffix closed. repeat split.
 - eapply nested_indices_parameter_reduction; [apply All2_firstn; exact reduces|exact indices].
 - eapply nested_parameters_absent_reduction; [apply All2_skipn; exact reduces|exact suffix].
 - cbn in closed |- *. eapply nested_parameters_closed_reduction; eassumption.
 - exact(All2_length reduces).
Qed.
End Reduction.

Section ProductParameters.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ) name (fresh:lookup_env Σ name=None).
Theorem nested_opening_side_conditions_binders Γ parameters results u parameter_context body nrec ind
 (reduces:All2(nested_binder_reduction Σ Γ)parameters results) :
 nested_indices_nonrecursive name u parameter_context(firstn(context_assumptions parameter_context)parameters)body ->
 All(fun occurrence_term => Box(no_block_occ name Γ occurrence_term))(skipn nrec parameters) ->
 closedn #|Γ|(tInd ind u parameters) ->
 nested_indices_nonrecursive name u parameter_context(firstn(context_assumptions parameter_context)results)body *
 All(fun occurrence_term => Box(no_block_occ name Γ occurrence_term))(skipn nrec results) *
 closedn #|Γ|(tInd ind u results) * (#|parameters|=#|results|).
Proof.
 intros indices suffix closed.
 assert(improves:All2(nested_occurrence_improves name)parameters results).
 { eapply All2_impl; [exact reduces|]. intros a b steps absent.
   exact(nested_binder_reduction_absent wfΣ name fresh _ _ _ steps absent). }
 repeat split.
 - unfold nested_indices_nonrecursive in *.
   eapply nested_substitution_context_occurrence_improves; [|exact indices].
   apply All2_rev,All2_firstn. exact improves.
 - pose proof(All2_All_mix_left suffix (@All2_skipn _ _ _ nrec _ _ reduces)) as paired.
   eapply All2_All_right; [exact paired|]. intros a b [[free] steps]. constructor.
   eapply nested_binder_reduction_block_absent; eassumption.
 - cbn in closed |- *.
   pose proof(All2_All_mix_left (forallb_All _ _ closed) reduces) as paired.
   apply All_forallb. eapply All2_All_right; [exact paired|]. intros a b [closed_arg steps].
   eapply nested_binder_reduction_closed; eassumption.
 - exact(All2_length reduces).
Qed.
End ProductParameters.
