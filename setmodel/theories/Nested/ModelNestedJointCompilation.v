(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.micromega.Lia MetaRocq.Utils.utils MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICInduction.
Require MetaRocq.PCUIC.Syntax.PCUICOnFreeVars MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Require MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedExpansionNumbering.
Require MetaRocq.SetModel.Nested.NestedGenericActiveRefinement.
Require MetaRocq.SetModel.Nested.NestedCapturePruning.
Require MetaRocq.SetModel.Nested.NestedGenericHeadCaptures MetaRocq.SetModel.Nested.NestedNumberedCompilation.

(* ---- run 212: merged from NestedActiveCompilation.v ---- *)
Module NestedActiveCompilation.
(** Active-head refinement changes dependency information, not emitted terms. *)
Import Stdlib.ssr.ssreflect Stdlib.micromega.Lia.
Import MetaRocq.Utils.utils.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICInduction MetaRocq.PCUIC.Syntax.PCUICOnFreeVars MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedExpansionNumbering MetaRocq.SetModel.Nested.NestedGenericActiveRefinement MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadCaptureSupport MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadTranslation MetaRocq.SetModel.Nested.NestedGenericHeadCaptures MetaRocq.SetModel.Nested.NestedGenericHeadCaptures.NestedLexicalHeadBindings MetaRocq.SetModel.Nested.NestedNumberedCompilation.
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
End NestedActiveCompilation.

(* ---- run 212: host file ModelNestedJointCompilation.v ---- *)
(** Transport joint source certificates through symbolic-head compilation.
    Capture prefixes must be retained data; positivity of emitted fields is
    derived from source evidence, rather than checked again on the output. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICOnFreeVars PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory ModelNestedJointPositivity
 NestedCapturePruning NestedNumberedCompilation NestedGenericActiveRefinement NestedExpansionNumbering.
Import MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadTranslation MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadCaptureSupport.
Import ModelNestedJointCompilation.NestedActiveCompilation.
Module ModelNestedJointCompilation (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedJointPositivity.ModelNestedJointPositivity Z C.
Import L.
Set Default Goal Selector "!".

Lemma joint_retained_translation (P Q : kername -> bool) (ρ : nested_head_translation) base :
 (forall name, P name -> Q name) ->
 (forall depth ind u target, ρ depth ind u = Some target -> P ind.(inductive_mind) ->
   (Q target.(nht_inductive).(inductive_mind) *
   All (wfm Q (depth + base)) target.(nht_prefix))%type) ->
 forall t depth, wfm P (depth + base) t ->
 wfm Q (depth + base) (nested_translate_heads ρ depth t).
Proof.
 intros names heads t. induction t using term_forall_list_ind; intros depth scoped;
 cbn in *; unfold map_def, map_predicate_k, map_branch_k in *; cbn in *;
 try rw length_map; try (rtoProp; intuition eauto; fail).
 all: try (rw forallb_map; solve_all; fail).
 all: try (rtoProp; solve_all; fail).
 all: try (rtoProp; intuition eauto with all; fail).
 - apply andb_prop in scoped as [retained arguments].
   have translated : forallb (wfm Q (depth + base)) (map (nested_translate_heads ρ depth) args).
   { apply forallb_All in arguments. rw forallb_map. solve_all. }
   destruct (ρ depth i u) as [target|] eqn:found; cbn.
   + destruct (heads depth i u target found retained) as [name captures].
     rw name forallb_app translated andb_true_r /=. now apply All_forallb.
   + apply andb_true_intro. split; [now apply names|exact translated].
 - rw !forallb_map. cbn. rtoProp. solve_all.
   all: cbn in *; try (rw Nat.add_assoc); try (match goal with H : is_true (wfm _ (_ + (_ + _)) _) |- _ => rw Nat.add_assoc in H end); eauto.
Qed.

Section Translation.
Context (P Q : kername -> bool) (source_heads target_heads : list nesting_head)
 (ρ : nested_head_translation) (base : nat)
 (names : forall name, P name -> Q name)
 (retained_heads : forall depth ind u target, ρ depth ind u = Some target ->
   P ind.(inductive_mind) -> Q target.(nht_inductive).(inductive_mind))
 (captures : forall depth ind u target, ρ depth ind u = Some target ->
   All (wfm Q (depth + base)) target.(nht_prefix))
 (active_heads : forall depth ind u, In (ind,u) source_heads ->
   match ρ depth ind u with
   | Some target => In (target.(nht_inductive),target.(nht_instance)) target_heads
   | None => In (ind,u) target_heads end).
Lemma joint_translation_retained t depth : wfm P (depth + base) t ->
 wfm Q (depth + base) (nested_translate_heads ρ depth t).
Proof.
 apply joint_retained_translation; [exact names|].
 intros d ind u target found retained. split;
 [eapply retained_heads|eapply captures]; eassumption.
Qed.
Lemma joint_translation_arguments args depth : All (wfm P (depth + base)) args ->
 All (wfm Q (depth + base)) (map (nested_translate_heads ρ depth) args).
Proof. intro scoped. apply All_map. eapply All_impl; [exact scoped|]. intros a ha. now apply joint_translation_retained. Qed.

(** Materialized fields have no administrative lets; the constructor checker
    also supports retained let bodies. No output-side check is assumed. *)
Theorem joint_positive_check_translation t : forall depth,
 joint_positive_check P source_heads (depth + base) t ->
 joint_positive Q target_heads (depth + base) (nested_translate_heads ρ depth t).
Proof.
 induction t; intros depth accepted;
 cbv beta iota zeta delta [joint_positive_check] in accepted;
 match type of accepted with context [if ?condition then _ else _] => destruct condition eqn:retained end;
 try (apply jp_data; now apply joint_translation_retained); try discriminate.
 - apply andb_prop in accepted as [domain body]. cbn. apply jp_product.
   + now apply joint_translation_retained.
   + exact (IHt2 (S depth) body).
 - apply andb_prop in accepted as [active args_scoped].
   apply active_headb_spec in active. apply forallb_All in args_scoped.
   specialize (active_heads depth ind ui active). cbn.
   destruct (ρ depth ind ui) as [target|] eqn:found; apply jp_head; try exact active_heads.
   + apply All_app_inv; [eapply captures; exact found|now apply joint_translation_arguments].
   + now apply joint_translation_arguments.
Qed.
Theorem joint_constructor_check_translation t : forall depth,
 joint_constructor_check P source_heads (depth + base) t ->
 joint_constructor Q target_heads (depth + base) (nested_translate_heads ρ depth t).
Proof.
 induction t; intros depth accepted; cbn in accepted; try discriminate; cbn.
 - apply andb_prop in accepted as [field rest]. apply jc_field.
   + now apply joint_positive_check_translation.
   + exact (IHt2 (S depth) rest).
 - apply andb_prop in accepted as [value rest]. apply jc_let.
   + now apply joint_translation_retained.
   + exact (IHt3 (S depth) rest).
 - apply forallb_All in accepted. destruct (ρ depth ind ui) as [target|] eqn:found; apply jc_result.
   + apply All_app_inv; [eapply captures; exact found|now apply joint_translation_arguments].
   + now apply joint_translation_arguments.
Qed.
End Translation.

Lemma joint_retained_lift P base t : forall depth n,
 wfm P (depth + base) t -> wfm P (depth + (n + base)) (lift n depth t).
Proof.
 induction t using term_forall_list_ind; intros depth amount scoped;
 cbn in *; unfold map_def, map_predicate_k, map_branch_k in *; cbn in *;
 try rw length_map; try (rtoProp; intuition eauto; fail).
 all: try (rw forallb_map; solve_all; fail).
 all: try (rtoProp; solve_all; fail).
 all: try (rtoProp; intuition eauto with all; fail).
 all: rtoProp; solve_all.
 all: try (match goal with H : forall d n, is_true (wfm _ _ ?t) -> _ |- is_true (wfm _ ?bound (lift ?amount ?depth ?t)) =>
   have ready := H depth amount;
   specialize (ready ltac:(try (rw -Nat.add_assoc); assumption));
   replace bound with (depth + (amount + base)) by (cbn; lia); exact ready end).
 - destruct (depth <=? n) eqn:before; apply Nat.ltb_lt in scoped; apply Nat.ltb_lt;
     [apply Nat.leb_le in before|apply Nat.leb_gt in before]; lia.
 - cbn [id]. rw -Nat.add_assoc. apply b1. now rw -Nat.add_assoc.
 - rw -Nat.add_assoc. now apply b0.
Qed.

(** The compiler lifts the capture prefix at every binder. The obligations are
    about its finite lexical bindings, not the emitted constructor terms. *)
Record joint_compilation_bindings (P Q : kername -> bool)
 (source_heads target_heads : list nesting_head) base bindings := {
 jcb_names : forall name, P name -> Q name;
 jcb_retained : forall depth ind u target,
   nested_lift_head_translation (nested_head_lookup bindings) depth ind u = Some target ->
   P ind.(inductive_mind) -> Q target.(nht_inductive).(inductive_mind);
 jcb_captures : forall depth ind u target,
   nested_lift_head_translation (nested_head_lookup bindings) depth ind u = Some target ->
   All (wfm Q (depth + base)) target.(nht_prefix);
 jcb_active : forall depth ind u, In (ind,u) source_heads ->
   match nested_lift_head_translation (nested_head_lookup bindings) depth ind u with
   | Some target => In (target.(nht_inductive),target.(nht_instance)) target_heads
   | None => In (ind,u) target_heads end
}.
Lemma joint_compilation_bindings_of_lookup (P Q : kername -> bool) source_heads target_heads base bindings :
 (forall name, P name -> Q name) ->
 (forall ind u target, nested_head_lookup bindings ind u = Some target ->
   P ind.(inductive_mind) -> Q target.(nht_inductive).(inductive_mind)) ->
 (forall ind u target, nested_head_lookup bindings ind u = Some target ->
   All (wfm Q base) target.(nht_prefix)) ->
 (forall ind u, In (ind,u) source_heads ->
   match nested_head_lookup bindings ind u with
   | Some target => In (target.(nht_inductive),target.(nht_instance)) target_heads
   | None => In (ind,u) target_heads end) ->
 joint_compilation_bindings P Q source_heads target_heads base bindings.
Proof.
 intros names retained captures active. constructor; [exact names| | |].
 - intros depth ind u target found absent. unfold nested_lift_head_translation in found.
   destruct (nested_head_lookup bindings ind u) as [original|] eqn:lookup; inversion found; subst.
   exact (retained ind u original lookup absent).
 - intros depth ind u target found. unfold nested_lift_head_translation in found.
   destruct (nested_head_lookup bindings ind u) as [original|] eqn:lookup; inversion found; subst.
   cbn. apply All_map. eapply All_impl; [exact (captures ind u original lookup)|].
   intros t scoped. exact (joint_retained_lift Q base t 0 depth scoped).
 - intros depth ind u present. specialize (active ind u present).
   unfold nested_lift_head_translation. destruct (nested_head_lookup bindings ind u); exact active.
Qed.

Theorem joint_compiled_positive P Q source_heads target_heads base bindings :
 joint_compilation_bindings P Q source_heads target_heads base bindings -> forall t,
 joint_positive_check P source_heads base t ->
 joint_positive Q target_heads base (nested_compile_term bindings t).
Proof.
 intros [names retained captures active] t checked.
 exact (joint_positive_check_translation P Q source_heads target_heads
   (nested_lift_head_translation (nested_head_lookup bindings)) base
   names retained captures active t 0 checked).
Qed.
Theorem joint_refined_field_compilation P Q source_heads target_heads base lexical
 heads t numbering_bindings next numbered target u originals table emitted :
 joint_compilation_bindings P Q source_heads target_heads base lexical ->
 joint_positive_check P source_heads base t ->
 nested_field_numbering numbering_bindings next (refine_active_closed heads t) numbered ->
 nested_compile_numbered_field target u originals table lexical numbered = Some emitted ->
 joint_positive Q target_heads base emitted.
Proof.
 intros bindings_ok source_ok numbering computed.
 rw (active_closed_compilation heads t numbering_bindings next numbered numbering
   target u originals table lexical) in computed.
 inversion computed; subst. now apply (joint_compiled_positive P Q source_heads target_heads base lexical).
Qed.

Theorem joint_compiled_constructor P Q source_heads target_heads base bindings :
 joint_compilation_bindings P Q source_heads target_heads base bindings -> forall t,
 joint_constructor_check P source_heads base t ->
 joint_constructor Q target_heads base (nested_compile_term bindings t).
Proof.
 intros [names retained captures active] t checked.
 exact (joint_constructor_check_translation P Q source_heads target_heads
   (nested_lift_head_translation (nested_head_lookup bindings)) base
   names retained captures active t 0 checked).
Qed.
Theorem joint_compiled_values_mono P Q source_heads target_heads base bindings g g' sources :
 joint_compilation_bindings P Q source_heads target_heads base bindings ->
 forallb (joint_constructor_check P source_heads base) sources ->
 genv_agree Q g g' ->
 (forall ind u, In (ind,u) target_heads -> forall v args,
   g.(g_ind) ind u v args ⊂ g'.(g_ind) ind u v args) ->
 forall v E result x,
 joint_observed_values g v E (map (nested_compile_term bindings) sources) result x ->
 joint_observed_values g' v E (map (nested_compile_term bindings) sources) result x.
Proof.
 intros bindings_ok checked agree grows.
 apply (joint_observed_values_mono Q target_heads g g' _ base agree grows).
 apply All_map. apply forallb_All in checked.
 eapply All_impl; [exact checked|]. intros t ht.
 exact (joint_compiled_constructor P Q source_heads target_heads base bindings bindings_ok t ht).
Qed.
End ModelNestedJointCompilation.

