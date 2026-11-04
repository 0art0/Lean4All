(* Distributed under the terms of the MIT license. *)
(** Checked declaration telescopes cannot contain an undeclared inductive name.
    The property survives parameter-let expansion and universe instantiation,
    so swapping fresh names fixes the branch contexts used by iota reduction. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
 PCUICAnnotationSkeleton PCUICCases PCUICWeakeningEnvTyp PCUICCompletion PCUICGuardSpecification.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityFreshness
 PCUICNestedPositivitySourceTyping PCUICPositivityPreservation.
Local Open Scope type_scope.
Lemma nested_telescope_occurrence name Γ s t :
 no_ind_occ name (it_mkProd_or_LetIn Γ s t) =
 (test_context (no_ind_occ name) Γ && no_ind_occ name t).
Proof.
 induction Γ as [|d Γ ih] in s,t |- *; [reflexivity|].
 change (no_ind_occ name (it_mkProd_or_LetIn Γ (sort_of_prod_or_LetIn d s)
   (mkProd_or_LetIn d s t)) = (test_context (no_ind_occ name) (d::Γ) && no_ind_occ name t)).
 rewrite ih. destruct d as [na [b|] A u]; cbn; unfold test_decl; cbn;
 destruct (test_context (no_ind_occ name) Γ), (no_ind_occ name A), (no_ind_occ name t);
 try destruct (no_ind_occ name b); reflexivity.
Qed.
Section Checked.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ).
Lemma nested_declared_constructor_contexts_fresh name ind md body cd c :
 lookup_env Σ name = None -> declared_constructor Σ (ind,c) md body cd ->
 test_context (no_ind_occ name) md.(ind_params) *
 test_context (no_ind_occ name) cd.(cstr_args).
Proof.
 intros missing declared.
 destruct (on_declared_constructor (wfΣ:=wfΣ) declared) as [[oni onb] [s [selected checked]]].
 destruct declared as [[mind at_body] at_constructor].
 assert (nonempty : md.(ind_bodies) <> []).
 { intro empty. pose proof at_body as found. rewrite empty in found; cbn in found; destruct (inductive_ind ind) in found; discriminate. }
 destruct checked.(on_ctype) as [_ [u [typed _]]].
 pose proof (typing_complete (Σ:=(Σ.1,md.(ind_universes))) wfΣ mind nonempty typed) as completed.
 pose proof (typing_undeclared_inductive_absent (Σ:=(Σ.1,md.(ind_universes)))
   name [] _ _ wfΣ missing completed) as absent.
 change (is_true (no_ind_occ name cd.(cstr_type))) in absent.
 rewrite checked.(cstr_eq), !nested_telescope_occurrence in absent.
 apply andb_and in absent as [parameters absent].
 apply andb_and in absent as [arguments _]. now split.
Qed.
Lemma nested_declared_inductive_contexts_fresh name ind md body :
 lookup_env Σ name = None -> declared_inductive Σ ind md body ->
 test_context (no_ind_occ name) md.(ind_params) *
 test_context (no_ind_occ name) body.(ind_indices).
Proof.
 intros missing declared. destruct (on_declared_inductive (wfΣ:=wfΣ) declared) as [oni onb].
 destruct onb.(onArity) as [_ [s [typed _]]].
 pose proof (typing_undeclared_inductive_absent (Σ:=(Σ.1,md.(ind_universes)))
   name [] _ _ wfΣ missing typed) as absent.
 change (is_true (no_ind_occ name body.(ind_type))) in absent.
 rewrite onb.(ind_arity_eq), !nested_telescope_occurrence in absent.
 apply andb_and in absent as [parameters absent].
 apply andb_and in absent as [indices _]. now split.
Qed.
End Checked.
Lemma nested_extended_subst_absent name Γ k :
 test_context (no_ind_occ name) Γ -> All (fun occurrence_term => Box (no_ind_occ name occurrence_term)) (extended_subst Γ k).
Proof.
 induction Γ as [|[na [b|] A s] Γ ih] in k |- *; cbn; intro absent; [constructor| |];
 apply andb_and in absent as [tail head];
 unfold test_decl in head; cbn in head.
 - apply andb_and in head as [body domain]. constructor; [|now apply ih].
   constructor. apply no_ind_occ_subst; [apply All_box_forallb; now apply ih|]. now rewrite no_ind_occ_lift.
 - constructor; [constructor; reflexivity|now apply ih].
Qed.

Lemma nested_fold_context_absent name (F : nat -> term -> term) (Γ : context) :
 (forall k t, no_ind_occ name t -> no_ind_occ name (F k t)) ->
 test_context (no_ind_occ name) Γ ->
 test_context (no_ind_occ name) (fold_context_k F Γ).
Proof.
 intros preserves. induction Γ as [|[na [b|] A s] Γ ih]; intro absent;
 [reflexivity| |]; rewrite fold_context_k_snoc0; cbn in *;
 apply andb_and in absent as [tail head]; apply andb_and; split; try now apply ih;
 unfold test_decl, map_decl in *; cbn in *.
 - apply andb_and in head as [body typ]. apply andb_and; split; now apply preserves.
 - now apply preserves.
Qed.
Lemma nested_expand_context_absent name params Γ :
 test_context (no_ind_occ name) params -> test_context (no_ind_occ name) Γ ->
 test_context (no_ind_occ name) (expand_lets_ctx params Γ).
Proof.
 intros parameters source. unfold expand_lets_ctx, expand_lets_k_ctx, subst_context.
 apply nested_fold_context_absent.
 - intros k t absent. apply no_ind_occ_subst; [|exact absent].
   apply All_box_forallb. now apply nested_extended_subst_absent.
 - unfold lift_context. apply nested_fold_context_absent; [|exact source].
   intros k t absent. now rewrite no_ind_occ_lift.
Qed.
Lemma nested_instance_context_absent name u (Γ : context) :
 test_context (no_ind_occ name) Γ ->
 test_context (no_ind_occ name) (subst_instance u Γ).
Proof.
 induction Γ as [|d Γ ih]; intro absent; [reflexivity|].
 change (is_true (test_context (no_ind_occ name) Γ@[u] &&
   test_decl (no_ind_occ name) (map_decl_su (subst_instance u) (subst_instance u) d))).
 apply andb_and in absent as [tail head]. apply andb_and; split; [exact (ih tail)|].
 destruct d as [na [b|] A s]; unfold test_decl, map_decl_su in *; cbn in *;
 now rewrite !no_ind_occ_subst_instance.
Qed.

From MetaRocq.SafeChecker Require Import PCUICNestedPositivityRenaming PCUICPositivitySkeleton.
Lemma nested_swap_context_fresh left right (Γ : context) :
 test_context (no_ind_occ left) Γ -> test_context (no_ind_occ right) Γ ->
 skeleton_context (map_context (nested_map_names (nested_swap_name left right)) Γ) = skeleton_context Γ.
Proof.
 induction Γ as [|[na [b|] A s] Γ ih]; intros hl hr; [reflexivity| |];
 apply andb_and in hl as [lt lh]; apply andb_and in hr as [rt rh];
 unfold test_decl in lh,rh; cbn in lh,rh;
 unfold skeleton_context, map_context in *; cbn;
 unfold map_decl in *; cbn; rewrite (ih lt rt).
 - apply andb_and in lh as [lb la]; apply andb_and in rh as [rb ra].
   now rewrite (nested_swap_fresh_skeleton left right b lb rb),
     (nested_swap_fresh_skeleton left right A la ra).
 - now rewrite (nested_swap_fresh_skeleton left right A lh rh).
Qed.
Lemma nested_swap_context_fresh_erasure left right (Γ : context) :
 test_context (no_ind_occ left) Γ -> test_context (no_ind_occ right) Γ ->
 All2 body_erasure (map_context (nested_map_names (nested_swap_name left right)) Γ) Γ.
Proof.
 induction Γ as [|[na [b|] A s] Γ ih]; intros hl hr; [constructor| |];
 apply andb_and in hl as [lt lh]; apply andb_and in hr as [rt rh];
 unfold test_decl in lh,rh; cbn in lh,rh; constructor; auto; unfold body_erasure; cbn; [|exact I].
 apply andb_and in lh as [lb la]; apply andb_and in rh as [rb ra].
 now apply nested_swap_fresh_erasure.
Qed.
Section BranchFreshness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ).
Lemma nested_fresh_swap_branch_context left right ind md body cd c u :
 lookup_env Σ left = None -> lookup_env Σ right = None ->
 declared_constructor Σ (ind,c) md body cd ->
 All2 body_erasure (map_context (nested_map_names (nested_swap_name left right))
   (subst_instance u (cstr_branch_context ind md cd)))
 (subst_instance u (cstr_branch_context ind md cd)).
Proof.
 intros hl hr declared. apply nested_swap_context_fresh_erasure;
 apply nested_instance_context_absent; unfold cstr_branch_context;
 apply nested_expand_context_absent.
 - exact (fst (nested_declared_constructor_contexts_fresh wfΣ _ _ _ _ _ _ hl declared)).
 - exact (snd (nested_declared_constructor_contexts_fresh wfΣ _ _ _ _ _ _ hl declared)).
 - exact (fst (nested_declared_constructor_contexts_fresh wfΣ _ _ _ _ _ _ hr declared)).
 - exact (snd (nested_declared_constructor_contexts_fresh wfΣ _ _ _ _ _ _ hr declared)).
Qed.
End BranchFreshness.

Section IndexFreshness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ).
Lemma nested_fresh_swap_index_context left right ind md body u :
 lookup_env Σ left = None -> lookup_env Σ right = None ->
 declared_inductive Σ ind md body ->
 skeleton_context (map_context (nested_map_names (nested_swap_name left right))
   (subst_instance u (expand_lets_ctx md.(ind_params) body.(ind_indices)))) =
 skeleton_context (subst_instance u (expand_lets_ctx md.(ind_params) body.(ind_indices))).
Proof.
 intros hl hr declared. apply nested_swap_context_fresh;
 apply nested_instance_context_absent; apply nested_expand_context_absent.
 - exact (fst (nested_declared_inductive_contexts_fresh wfΣ _ _ _ _ hl declared)).
 - exact (snd (nested_declared_inductive_contexts_fresh wfΣ _ _ _ _ hl declared)).
 - exact (fst (nested_declared_inductive_contexts_fresh wfΣ _ _ _ _ hr declared)).
 - exact (snd (nested_declared_inductive_contexts_fresh wfΣ _ _ _ _ hr declared)).
Qed.
End IndexFreshness.
