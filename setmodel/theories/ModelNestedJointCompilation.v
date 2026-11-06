(* Distributed under the terms of the MIT license. *)
(** Transport joint source certificates through symbolic-head compilation.
    Capture prefixes must be retained data; positivity of emitted fields is
    derived from source evidence, rather than checked again on the output. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICOnFreeVars PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory ModelNestedJointPositivity
 NestedHeadTranslation NestedNumberedCompilation NestedGenericActiveRefinement NestedHeadCaptureSupport
 NestedActiveCompilation NestedExpansionNumbering.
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

