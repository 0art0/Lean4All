(* Distributed under the terms of the MIT license. *)
(** Family arity candidates. Residual parameters stay generic; only the fixed
    prefix is substituted into indices. Counts are justified from the source
    declaration and matched against emitted calls. Context typing and absence
    of recursive arity dependencies remain separate obligations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification
 PCUICLiftSubst PCUICUnivSubst PCUICSigmaCalculus PCUICClosed PCUICClosedTyp PCUICSubslet PCUICSubstitution.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import NestedUniformInstantiation NestedGenericPositivity NestedGenericCopyCaptures NestedCompiledArity
 NestedCapturePruning
 NestedGenericHeadCaptures NestedGenericLexicalCaptures NestedExpansionNumbering.
Import MetaRocq.SetModel.Nested.Pipeline.NestedGenericCopyCaptures.NestedGenericCaptureInstance MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadTranslation MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadCaptureSupport MetaRocq.SetModel.Nested.Pipeline.NestedGenericHeadCaptures.NestedLexicalHeadBindings MetaRocq.SetModel.Nested.Pipeline.NestedGenericCopyCaptures.NestedCaptureBinders.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Definition nested_family_residual_indices u nrec args container body :=
 let actual := firstn container.(ind_npars) args in
 subst_context (List.rev (firstn nrec actual)) #|skipn nrec actual|
   (subst_instance u (expand_lets_ctx container.(ind_params) body.(ind_indices))).
Definition nested_family_generic_context u nrec args container body :=
 nested_family_residual_indices u nrec args container body ++
 nested_uniform_context u nrec (firstn container.(ind_npars) args) container.(ind_params).
Definition nested_translate_arity_context bindings (Γ : context) :=
 fold_context_k (nested_translate_heads (nested_lift_head_translation (nested_head_lookup bindings))) Γ.
Definition nested_family_capture_context mask Γ bindings indices :=
 rename_context (capture_down mask) (nested_translate_arity_context bindings indices) ++ capture_context mask Γ.
Record nested_family_arity := {
 nfamily_indices : context;
 nfamily_sort : sort;
 nfamily_type : term;
 nfamily_type_sort : sort
}.
Definition nested_make_family_arity indices s :=
 {| nfamily_indices := indices; nfamily_sort := s;
    nfamily_type := it_mkProd_or_LetIn indices (Sort.super s) (tSort s);
    nfamily_type_sort := it_sort_of_prod indices (Sort.super s) |}.
Lemma nested_make_family_arity_canonical indices s :
 let result := nested_make_family_arity indices s in
 result.(nfamily_type) = it_mkProd_or_LetIn result.(nfamily_indices)
   (Sort.super result.(nfamily_sort)) (tSort result.(nfamily_sort)) /\
 result.(nfamily_type_sort) = it_sort_of_prod result.(nfamily_indices) (Sort.super result.(nfamily_sort)).
Proof. split; reflexivity. Qed.
Lemma nested_family_residual_count u nrec args container body :
 context_assumptions (nested_family_residual_indices u nrec args container body) =
 context_assumptions body.(ind_indices).
Proof.
 unfold nested_family_residual_indices.
 rw context_assumptions_subst_context context_assumptions_subst_instance context_assumptions_expand_lets_ctx.
 reflexivity.
Qed.
Lemma nested_family_generic_count u nrec args container body :
 container.(ind_npars) <= #|args| ->
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 context_assumptions (nested_family_generic_context u nrec args container body) =
 container.(ind_npars) - nrec + context_assumptions body.(ind_indices).
Proof.
 intros enough parameters. unfold nested_family_generic_context.
 rw context_assumptions_app nested_family_residual_count nested_uniform_context_assumptions;
 rw length_firstn (Nat.min_l _ _ enough); lia.
Qed.
Lemma nested_family_capture_count mask Γ bindings indices :
 All (fun d => d.(decl_body) = None) Γ -> #|mask| = #|Γ| ->
 context_assumptions (nested_family_capture_context mask Γ bindings indices) =
 capture_count mask + context_assumptions indices.
Proof.
 intros assumptions size. unfold nested_family_capture_context, rename_context, nested_translate_arity_context.
 rw context_assumptions_app !context_assumptions_fold.
 rw (nested_assumptions_count _ (capture_context_assumptions_only mask Γ assumptions)).
 rw (capture_context_length mask Γ size). lia.
Qed.
Lemma nested_family_generic_suffix_independent u nrec args args' container body :
 container.(ind_npars) <= #|args| -> container.(ind_npars) <= #|args'| ->
 firstn nrec (firstn container.(ind_npars) args) = firstn nrec (firstn container.(ind_npars) args') ->
 nested_family_generic_context u nrec args container body = nested_family_generic_context u nrec args' container body.
Proof.
 intros enough enough' fixed.
 assert (size : #|firstn container.(ind_npars) args| = #|firstn container.(ind_npars) args'|).
 { rw !length_firstn (Nat.min_l _ _ enough) (Nat.min_l _ _ enough'). reflexivity. }
 unfold nested_family_generic_context, nested_family_residual_indices.
 rw fixed !length_skipn size.
 rw (nested_uniform_context_suffix_independent u nrec _ _ _ size fixed). reflexivity.
Qed.
(** Supplying the residual actuals recovers ordinary full parameter
    instantiation of the source index context. *)
Lemma nested_family_indices_complete u nrec args container body :
 let actual := firstn container.(ind_npars) args in
 subst_context (List.rev (skipn nrec actual)) 0
   (nested_family_residual_indices u nrec args container body) =
 subst_context (List.rev actual) 0
   (expand_lets_ctx container.(ind_params) body.(ind_indices))@[u].
Proof.
 cbn zeta. unfold nested_family_residual_indices.
 rw -(List.length_rev (skipn nrec (firstn container.(ind_npars) args)))
   -subst_app_context -List.rev_app_distr firstn_skipn. reflexivity.
Qed.
Lemma nested_family_generic_scoped u nrec args container body depth :
 nrec <= container.(ind_npars) -> container.(ind_npars) <= #|args| ->
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 closedn_ctx 0 (container.(ind_params) ,,, body.(ind_indices)) ->
 closedn_ctx 0 (smash_context [] container.(ind_params)) ->
 forallb (closedn depth) args ->
 closedn_ctx depth (nested_family_generic_context u nrec args container body).
Proof.
 intros prefix enough parameters original smashed actuals.
 pose proof (nested_generic_constructor_scoped u nrec args container body (tSort body.(ind_sort)) depth
   prefix enough parameters smashed ltac:(reflexivity) actuals) as residual.
 unfold nested_generic_constructor_instance in residual.
 rw closedn_it_mkProd_or_LetIn in residual. move/andP: residual=> [residual _].
 unfold nested_family_generic_context.
 change (closedn_ctx depth ((nested_uniform_context u nrec (firstn container.(ind_npars) args) container.(ind_params)) ,,,
   nested_family_residual_indices u nrec args container body) = true).
 rw closedn_ctx_app. apply/andP; split; [exact residual|].
 assert (actual_count : #|firstn container.(ind_npars) args| = context_assumptions container.(ind_params)).
 { rw length_firstn (Nat.min_l _ _ enough). exact parameters. }
 rw (nested_uniform_context_length u nrec _ _ actual_count).
 rw length_firstn (Nat.min_l _ _ enough).
 rw closedn_ctx_app in original. move/andP: original=> [params indices].
 pose proof (closedn_ctx_expand_lets 0 _ _ params indices) as index_source.
 cbn in index_source. rw -parameters in index_source.
 unfold nested_family_residual_indices.
 rw length_skipn length_firstn (Nat.min_l _ _ enough).
 apply closedn_ctx_subst.
 - rw closedn_subst_instance_context. eapply closedn_ctx_upwards; [exact index_source|].
   rw List.length_rev !length_firstn. lia.
 - rw forallb_rev. apply All_forallb, All_firstn, All_firstn, forallb_All, actuals.
Qed.
Definition nested_family_formal_context nrec container body :=
 expand_lets_ctx container.(ind_params) body.(ind_indices) ++
 firstn (container.(ind_npars) - nrec) (smash_context [] container.(ind_params)).
Lemma nested_family_instance_app u (Γ Δ : context) :
 (Γ ++ Δ)@[u] = Γ@[u] ++ Δ@[u].
Proof. apply map_app. Qed.
Lemma nested_family_instance_firstn u n (Γ : context) :
 firstn n Γ@[u] = (firstn n Γ)@[u].
Proof. apply firstn_map. Qed.
Theorem nested_family_generic_substitution u nrec args container body :
 container.(ind_npars) <= #|args| ->
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 nested_family_generic_context u nrec args container body =
 subst_context (List.rev (firstn nrec (firstn container.(ind_npars) args))) 0
   (nested_family_formal_context nrec container body)@[u].
Proof.
 intros enough parameters.
 assert (residual_length : #|subst_instance u (firstn (container.(ind_npars)-nrec) (smash_context [] container.(ind_params)))| = container.(ind_npars)-nrec).
 { rw subst_instance_length length_firstn smash_context_length -parameters. apply Nat.min_l. lia. }
 unfold nested_family_generic_context, nested_family_residual_indices, nested_uniform_context, nested_family_formal_context.
 rw !length_skipn length_firstn (Nat.min_l _ _ enough) nested_family_instance_firstn nested_family_instance_app.
 rw (subst_context_app _ 0
   (subst_instance u (firstn (container.(ind_npars)-nrec) (smash_context [] container.(ind_params))))).
 rw residual_length Nat.add_0_r. reflexivity.
Qed.
Section GenericTyping.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ).
Theorem nested_family_generic_context_typed u nrec args container body Γ :
 container.(ind_npars) <= #|args| ->
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 subslet Σ Γ (List.rev (firstn nrec (firstn container.(ind_npars) args)))
   (skipn (container.(ind_npars)-nrec) (smash_context [] container.(ind_params)))@[u] ->
 wf_local Σ (Γ ,,,
   (skipn (container.(ind_npars)-nrec) (smash_context [] container.(ind_params)))@[u] ,,,
   (nested_family_formal_context nrec container body)@[u]) ->
 wf_local Σ (Γ ,,, nested_family_generic_context u nrec args container body).
Proof.
 intros enough parameters actuals source.
 rw (nested_family_generic_substitution u nrec args container body enough parameters).
 exact (substitution_wf_local (wfΣ := wfΣ) actuals source).
Qed.
End GenericTyping.
Section Copy.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ) (owner : kername) (md : mutual_inductive_body).
Definition generic_copy_family_arity copy (origin : generic_copy_origin Σ owner md copy) mask bindings :=
 nested_make_family_arity
 (nested_family_capture_context mask (gco_context _ _ _ _ origin) bindings
   (nested_family_generic_context copy.(nncopy_instance) (gco_uniform _ _ _ _ origin)
     copy.(nncopy_arguments) (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)))
 (subst_instance_sort copy.(nncopy_instance) (gco_body _ _ _ _ origin).(ind_sort)).
Theorem generic_copy_family_source_scoped copy (origin : generic_copy_origin Σ owner md copy) :
 closedn_ctx #|gco_context _ _ _ _ origin|
   (nested_family_generic_context copy.(nncopy_instance) (gco_uniform _ _ _ _ origin)
      copy.(nncopy_arguments) (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)).
Proof.
 apply nested_family_generic_scoped; [exact (gco_prefix _ _ _ _ origin)|
   exact (gco_enough _ _ _ _ origin)|exact (gco_parameters _ _ _ _ origin)| |
   exact (gco_parameters_scoped _ _ _ _ origin)|exact (gco_arguments_scoped _ _ _ _ origin)].
 exact (declared_inductive_closed_pars_indices (wfΣ := wfΣ) (gco_declared _ _ _ _ origin)).
Qed.
Theorem generic_copy_family_call_count copy (origin : generic_copy_origin Σ owner md copy) mask bindings :
 #|mask| = #|gco_context _ _ _ _ origin| ->
 context_assumptions (nfamily_indices (generic_copy_family_arity copy origin mask bindings)) =
 #|(nested_capture_arguments mask ++ skipn (gco_uniform _ _ _ _ origin) copy.(nncopy_arguments))|.
Proof.
 intro size. unfold generic_copy_family_arity; cbn [nfamily_indices nested_make_family_arity].
 rw (nested_family_capture_count _ _ _ _ (gco_context_assumptions _ _ _ _ origin) size).
 rw (nested_family_generic_count _ _ _ _ _ (gco_enough _ _ _ _ origin) (gco_parameters _ _ _ _ origin)).
 rw length_app nested_capture_arguments_length length_skipn (gco_arity _ _ _ _ origin).
 pose proof (nested_declared_inductive_arity (wfΣ := wfΣ) _ _ _ _ (gco_declared _ _ _ _ origin)) as arity.
 rw arity -(gco_parameters _ _ _ _ origin).
 pose proof (gco_prefix _ _ _ _ origin). lia.
Qed.
End Copy.

Definition nested_original_family_arity owner target md u body :=
 let bindings := nested_original_head_bindings owner (abstract_ind_instance md) target u #|md.(ind_bodies)| in
 nested_make_family_arity
   (nested_translate_arity_context bindings (body.(ind_indices) ++ md.(ind_params))) body.(ind_sort).
Definition nested_original_family_arities owner target md u :=
 mapi (fun i body => (i,nested_original_family_arity owner target md u body)) md.(ind_bodies).
Lemma nested_original_family_count owner target md u body :
 context_assumptions (nfamily_indices (nested_original_family_arity owner target md u body)) =
 context_assumptions md.(ind_params) + context_assumptions body.(ind_indices).
Proof.
 unfold nested_original_family_arity; cbn [nfamily_indices nested_make_family_arity].
 unfold nested_translate_arity_context. rw context_assumptions_fold context_assumptions_app. lia.
Qed.
Lemma nested_mapi_family_ids make bodies start :
 map (@fst nat nested_family_arity) (mapi_rec (fun i (b:one_inductive_body) => (i,make b)) bodies start) = seq start #|bodies|.
Proof. induction bodies in start |- *; cbn; [reflexivity|]. now rw IHbodies. Qed.
Lemma nested_original_family_ids owner target md u :
 map fst (nested_original_family_arities owner target md u) = seq 0 #|md.(ind_bodies)|.
Proof. apply nested_mapi_family_ids. Qed.
Section Plans.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner target : kername) (md : mutual_inductive_body)
 (u : Instance.t) (protected : nat -> nat -> bool).
Definition nested_planned_family_arity entry
 (plan : generic_lexical_copy_plan Σ owner target md u protected entry) :=
 let origin := plan.π1 in
 let external := plan.π2.π1 in
 let mask := ghcp_mask _ _ _ _ _ _ _ _ _ plan.π2.π2 in
 generic_copy_family_arity Σ owner md entry.2 origin mask
   (generic_copy_head_bindings entry.2 (mkInd target (#|md.(ind_bodies)|+entry.1)) u mask external).
Fixpoint nested_planned_family_arities inventory
 (plans : All (generic_lexical_copy_plan Σ owner target md u protected) inventory) : list (nat * nested_family_arity) :=
 match plans with
 | All_nil => []
 | All_cons entry entries plan rest =>
   (#|md.(ind_bodies)|+entry.1, nested_planned_family_arity entry plan)::nested_planned_family_arities entries rest
 end.
Lemma nested_planned_family_ids inventory plans :
 map fst (nested_planned_family_arities inventory plans) =
 map (fun entry => #|md.(ind_bodies)|+entry.1) inventory.
Proof. induction plans; cbn; congruence. Qed.
Theorem nested_planned_family_call_count {gcc : GuardCheckerCorrect} (wfΣ : wf Σ) entry plan :
 context_assumptions (nfamily_indices (nested_planned_family_arity entry plan)) =
 capture_count (ghcp_mask _ _ _ _ _ _ _ _ _ plan.π2.π2) +
 #|skipn (gco_uniform _ _ _ _ plan.π1) entry.2.(nncopy_arguments)|.
Proof.
 unfold nested_planned_family_arity.
 rw (generic_copy_family_call_count Σ wfΣ owner md).
 - pose proof (capture_prune_valid _ _ _ _ (ghcp_computed _ _ _ _ _ _ _ _ _ plan.π2.π2)) as valid.
   move/andP: valid=> [/andP [dependencies _] _]. exact (capture_dependencies_length _ _ dependencies).
 - rw length_app nested_capture_arguments_length. reflexivity.
Qed.
End Plans.
Lemma nested_map_add_seq offset start count :
 map (fun i => offset+i) (seq start count) = seq (offset+start) count.
Proof. induction count in start |- *; cbn; [reflexivity|]. rw IHcount Nat.add_succ_r. reflexivity. Qed.
