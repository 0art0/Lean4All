(* Distributed under the terms of the MIT license. *)
(** Active-head refinement changes dependency information, not emitted terms. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICOnFreeVars PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedPositivityExpansion NestedExpansionNumbering
 NestedGenericActiveRefinement NestedHeadCaptureSupport NestedHeadTranslation NestedLexicalHeadBindings NestedNumberedCompilation.
Set Default Goal Selector "!".
Lemma active_translation_shift t ρ σ n :
 (forall depth ind u, ρ (depth+n) ind u = σ depth ind u) -> forall k,
 nested_translate_heads ρ (k+n) t = nested_translate_heads σ k t.
Proof.
 intros agree. induction t using term_forall_list_ind; intros k; cbn in *;
 unfold map_def, map_predicate_k, map_branch_k in *; cbn in *;
 try rw agree; repeat rw Nat.add_assoc;
 autorewrite with map; solve_all; try easy;
 repeat progress (f_equal; solve_all).
 destruct (σ k i u); repeat progress (f_equal; solve_all).
Qed.
Lemma active_lift_target k n target :
 nested_lift_head_target k (nested_lift_head_target n target) = nested_lift_head_target (k+n) target.
Proof.
 destruct target as [ind u prefix]. unfold nested_lift_head_target; cbn. f_equal. rw map_map. apply map_ext. intros t.
 apply simpl_lift; lia.
Qed.
Lemma active_compile_under bindings n t :
 nested_translate_heads (nested_lift_head_translation (nested_head_lookup bindings)) n t =
 nested_compile_term (nested_lift_head_bindings n bindings) t.
Proof.
 change (nested_translate_heads (nested_lift_head_translation (nested_head_lookup bindings)) (0+n) t =
 nested_translate_heads (nested_lift_head_translation (nested_head_lookup (nested_lift_head_bindings n bindings))) 0 t).
 apply active_translation_shift. intros depth ind u.
 unfold nested_lift_head_translation. rw nested_lift_head_lookup.
 destruct (nested_head_lookup bindings ind u); cbn; [now rw active_lift_target|reflexivity].
Qed.
Lemma active_compile_product bindings na sa sb A B :
 nested_compile_term bindings (tProd na sa sb A B) =
 tProd na sa sb (nested_compile_term bindings A) (nested_compile_term (nested_lift_head_bindings 1 bindings) B).
Proof. unfold nested_compile_term at 1. cbn. f_equal. apply active_compile_under. Qed.

(** Every possible numbering of a refined closed field emits exactly the
    term which the old closed-field emitter produced. *)
Lemma active_closed_compilation heads t bindings next numbered :
 nested_field_numbering bindings next (refine_active_closed heads t) numbered ->
 forall target u originals table lexical,
 nested_compile_numbered_field target u originals table lexical numbered = Some (nested_compile_term lexical t).
Proof.
 induction t in bindings, next, numbered |- *; cbn; intros numbering target output_instance originals table lexical;
 try (inversion numbering; subst; reflexivity).
 - destruct (active_absent heads t1); [|inversion numbering; subst; reflexivity].
   inversion numbering; subst. cbn. rw (IHt2 _ _ _ ltac:(eassumption)).
   f_equal. f_equal. symmetry. apply active_compile_under.
 - match type of numbering with context [active_headb heads ?ind ?inst] => destruct (active_headb heads ind inst) end;
   inversion numbering; subst; reflexivity.
Qed.
Lemma active_field_compilation heads f : forall bindings next old fresh,
 nested_field_numbering bindings next f old ->
 nested_field_numbering bindings next (refine_active_field heads f) fresh ->
 forall target u originals table lexical,
 nested_compile_numbered_field target u originals table lexical fresh =
 nested_compile_numbered_field target u originals table lexical old.
Proof.
 induction f; intros bindings next old fresh original refined target output_instance originals table lexical;
 inversion original; subst; cbn in refined.
 - eapply active_closed_compilation. exact refined.
 - inversion refined; subst; reflexivity.
 - inversion refined; subst; reflexivity.
 - inversion refined; subst; cbn. rw (IHf _ _ _ _ ltac:(eassumption) ltac:(eassumption)). reflexivity.
 - inversion refined; subst; reflexivity.
 - inversion refined; subst; cbn. rw (IHf _ _ _ _ ltac:(eassumption) ltac:(eassumption)). reflexivity.
 - inversion refined; subst; cbn. rw (IHf _ _ _ _ ltac:(eassumption) ltac:(eassumption)). reflexivity.
Qed.
Lemma active_constructor_compilation heads c : forall bindings next old fresh,
 nested_constructor_numbering bindings next c old ->
 nested_constructor_numbering bindings next (refine_active_constructor heads c) fresh ->
 forall target u originals table lexical marker instance,
 nested_compile_numbered_constructor target u originals table lexical marker instance fresh =
 nested_compile_numbered_constructor target u originals table lexical marker instance old.
Proof.
 induction c; intros bindings next old fresh original refined target output_instance originals table lexical marker instance;
 inversion original; subst; cbn in refined; inversion refined; subst; cbn; [reflexivity|].
 match goal with
 | old_field : nested_field_numbering ?bs ?start ?f ?old_value,
   new_field : nested_field_numbering ?bs ?start (refine_active_field heads ?f) ?new_value |- _ =>
   rw (active_field_compilation heads f bs start old_value new_value old_field new_field)
 end.
 match goal with H : nested_constructor_numbering _ (_ + nested_field_copy_count (refine_active_field _ _)) _ _ |- _ =>
   rw refine_active_field_copy_count in H end.
 match goal with
 | old_tail : nested_constructor_numbering ?bs ?start c ?old_value,
   new_tail : nested_constructor_numbering ?bs ?start (refine_active_constructor heads c) ?new_value |- _ =>
   rw (IHc bs start old_value new_value old_tail new_tail)
 end. reflexivity.
Qed.
