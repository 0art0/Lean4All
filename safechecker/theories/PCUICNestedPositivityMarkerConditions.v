(* Distributed under the terms of the MIT license. *)
(** Nesting guards and instantiated fields respect permutations of undeclared
    names. Parameter and index metadata are justified by checked declarations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
 PCUICInduction PCUICGuardSpecification PCUICAnnotationSkeleton PCUICPositivityReduction.
From MetaRocq.SafeChecker Require Import PCUICPositivitySkeleton
 PCUICNestedPositivityRenaming PCUICNestedPositivityMarkerContexts
 PCUICNestedPositivityMarkerReduction PCUICNestedPositivityAnnotations.
Local Open Scope type_scope.
Lemma nested_map_context_occurrence f (injective : forall x y, f x=f y -> x=y) kn (Γ:context) :
 test_context (no_ind_occ (f kn)) (map_context (nested_map_names f) Γ) =
 test_context (no_ind_occ kn) Γ.
Proof.
 unfold map_context. induction Γ as [|[na [b|] A s] Γ ih]; cbn;
 unfold test_decl, map_decl in *; cbn in *; rewrite ?ih, ?(nested_map_names_occurrence f injective); reflexivity.
Qed.
Lemma nested_swap_absence_inverse left right kn t :
 no_ind_occ kn (nested_map_names (nested_swap_name left right) t) =
 no_ind_occ (nested_swap_name left right kn) t.
Proof.
 pose proof (nested_map_names_occurrence _ (nested_swap_name_injective left right)
   (nested_swap_name left right kn) t) as same.
 now rewrite nested_swap_name_involutive in same.
Qed.
Lemma nested_swap_absence_fresh left right kn t :
 no_ind_occ left t -> no_ind_occ right t -> no_ind_occ kn t ->
 no_ind_occ (nested_swap_name left right kn) t.
Proof.
 intros hl hr hk. rewrite <- nested_swap_absence_inverse.
 rewrite (same_annotations_occurrence kn _ _ (nested_swap_fresh_skeleton left right t hl hr)). exact hk.
Qed.
Lemma nested_swap_head_involutive left right ind :
 nested_map_inductive (nested_swap_name left right)
   (nested_map_inductive (nested_swap_name left right) ind) = ind.
Proof. destruct ind; unfold nested_map_inductive; cbn. now rewrite nested_swap_name_involutive. Qed.

Section CheckedConditions.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) (left right : kername)
 (left_missing : lookup_env Σ left = None) (right_missing : lookup_env Σ right = None).
Let f := nested_swap_name left right.
Lemma nested_swap_missing name : lookup_env Σ name = None -> lookup_env Σ (f name) = None.
Proof.
 intro missing. unfold f, nested_swap_name.
 destruct (eqb_spec name left); [exact right_missing|].
 destruct (eqb_spec name right); [exact left_missing|exact missing].
Qed.
Lemma nested_swap_index_guard kn ind md body u actual :
 f kn = kn -> declared_inductive Σ ind md body ->
 nested_indices_nonrecursive kn u md.(ind_params) (map (nested_map_names f) actual) body =
 nested_indices_nonrecursive kn u md.(ind_params) actual body.
Proof.
 intros fixed declared. unfold nested_indices_nonrecursive.
 pose proof (nested_map_context_occurrence f (nested_swap_name_injective left right) kn
   (subst_context (List.rev actual) 0
     (subst_instance u (expand_lets_ctx md.(ind_params) body.(ind_indices))))) as equivariant.
 rewrite fixed in equivariant. rewrite <- equivariant.
 rewrite nested_map_names_subst_context, map_rev.
 rewrite <- (nested_context_occurrence_skeleton kn (subst_context _ _ _)).
 rewrite <- (nested_context_occurrence_skeleton kn (subst_context _ _ _)).
 rewrite !skeleton_subst_context.
 pose proof (nested_fresh_swap_index_context wfΣ left right ind md body u left_missing right_missing declared) as contexts.
 change (skeleton_context (map_context (nested_map_names f)
   (subst_instance u (expand_lets_ctx md.(ind_params) body.(ind_indices)))) =
   skeleton_context (subst_instance u (expand_lets_ctx md.(ind_params) body.(ind_indices)))) in contexts.
 now rewrite contexts.
Qed.
End CheckedConditions.

Lemma nested_skeleton_instance_retract u t :
 annotation_skeleton (subst_instance u t) =
 annotation_skeleton (subst_instance u (annotation_skeleton t)).
Proof.
 induction t using term_forall_list_ind; cbn in *;
 unfold map_def_su, map_def, map_predicate, map_branch, erased_context, map_context, map_decl_su, map_decl in *;
 cbn in *; autorewrite with map; solve_all; try easy;
 repeat progress (cbn in *; autorewrite with map; f_equal; solve_all).
Qed.
Lemma nested_same_annotations_instance u t t' :
 same_computational_annotations t t' ->
 same_computational_annotations (subst_instance u t) (subst_instance u t').
Proof.
 unfold same_computational_annotations. intro same.
 rewrite (nested_skeleton_instance_retract u t), (nested_skeleton_instance_retract u t').
 now rewrite same.
Qed.

Lemma nested_map_instance_annotations f u actual source target :
 same_computational_annotations (nested_map_names f source) target ->
 same_computational_annotations
   (nested_map_names f (nested_constructor_instance u actual source))
   (nested_constructor_instance u (map (nested_map_names f) actual) target).
Proof.
 intro same. unfold nested_constructor_instance.
 rewrite nested_map_names_subst, map_rev, nested_map_names_instance.
 apply same_annotations_subst; [reflexivity|now apply nested_same_annotations_instance].
Qed.

Lemma erased_context_subst_instance u Γ :
 erased_context (subst_instance u Γ) = erased_context Γ.
Proof. induction Γ as [|d Γ ih]; [reflexivity|]. cbn. unfold erased_context in *. cbn. f_equal. exact ih. Qed.

Lemma lift_erasure_subst_instance u t t' :
 lift_erasure t t' -> lift_erasure (subst_instance u t) (subst_instance u t').
Proof.
 intros e. induction e using lift_erasure_rect'; cbn.
 all: try solve [constructor; auto].
 - constructor. apply All2_map. eapply All2_impl; [exact X0|]. auto.
 - constructor. apply All2_map. eapply All2_impl; [exact X0|]. auto.
 - constructor. apply All2_map. eapply All2_impl; [exact X0|]. auto.
 - constructor; cbn; auto; try now rewrite H.
   all: apply All2_map; eapply All2_impl; [eassumption|]; cbn;
     first [intros b b' [hctx hb]; split; [exact hctx|auto] | auto].
 - constructor. apply All2_map. eapply All2_impl; [exact X0|].
   intros d d' [n' [ty [body ra]]]. cbn. repeat split; auto.
 - constructor. apply All2_map. eapply All2_impl; [exact X0|].
   intros d d' [n' [ty [body ra]]]. cbn. repeat split; auto.
 - apply le_prim.
   pose proof (nested_skeleton_instance_retract u (tPrim p)) as e1.
   pose proof (nested_skeleton_instance_retract u (tPrim p')) as e2.
   cbn in e1, e2, H |- *. congruence.
Qed.

Lemma nested_map_instance_erasure f u actual actual' source target :
 All2 lift_erasure (map (nested_map_names f) actual) actual' ->
 lift_erasure (nested_map_names f source) target ->
 lift_erasure
   (nested_map_names f (nested_constructor_instance u actual source))
   (nested_constructor_instance u actual' target).
Proof.
 intros args same. unfold nested_constructor_instance.
 rewrite nested_map_names_subst, map_rev, nested_map_names_instance.
 apply lift_erasure_subst; [|now apply lift_erasure_subst_instance].
 apply All2_rev. exact args.
Qed.
