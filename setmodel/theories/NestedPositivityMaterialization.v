(* Distributed under the terms of the MIT license. *)
(** Connect certificate-directed selection to the existing mutual compiler.
    Freshness, preservation of original arities, and validated copy/capture
    assignments are explicit construction obligations. In particular, this
    does not manufacture capture telescopes or assert typing preservation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedPositivitySelection.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma nested_retained_context_length source target Γ Δ t : #|Γ| = #|Δ| ->
 nested_retained source target Γ t -> nested_retained source target Δ t.
Proof. unfold nested_retained, no_block_occ. now intros ->. Qed.
Lemma nested_field_valid_context_length source target md originals Γ view :
 nested_field_valid source target md originals Γ view -> forall Δ, #|Γ| = #|Δ| ->
 nested_field_valid source target md originals Δ view.
Proof.
 induction 1 as [Γ t ht | Γ i args body small found count retained |
 Γ ind u parameters captures indices copy body foreign found count retained |
 Γ na sA sB A body hA valid IH]; intros Δ same.
 - constructor. eapply nested_retained_context_length; eassumption.
 - eapply nfv_valid_recursive; try eassumption.
   eapply All_impl; [exact retained|]. intros t ht. eapply nested_retained_context_length; eassumption.
 - eapply nfv_valid_container; try eassumption.
   eapply All_impl; [exact retained|]. intros t ht. eapply nested_retained_context_length; eassumption.
 - constructor; [eapply nested_retained_context_length; eassumption|apply IH; cbn; congruence].
Qed.
Lemma nested_constructor_valid_context_length source target md originals Γ view :
 nested_constructor_valid source target md originals Γ view -> forall Δ, #|Γ| = #|Δ| ->
 nested_constructor_valid source target md originals Δ view.
Proof.
 induction 1 as [Γ args retained | Γ na sA sB field rest field_ok rest_ok IH]; intros Δ same.
 - constructor. eapply All_impl; [exact retained|]. intros t ht. eapply nested_retained_context_length; eassumption.
 - constructor; [eapply nested_field_valid_context_length; eassumption|apply IH; cbn; congruence].
Qed.

Section Materialization.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).
Let request := nested_opening_request Σ owner md.
Let field := nested_selected_field Σ owner md.
Let constructor := nested_selected_constructor Σ owner md.

Fixpoint nested_field_requests (selected : field) : list request :=
 match selected with
 | nsf_product _ _ _ _ B => nested_field_requests B
 | nsf_nested r => [r]
 | _ => []
 end.
Fixpoint nested_constructor_requests (selected : constructor) : list request :=
 match selected with
 | nsc_result _ => []
 | nsc_argument _ _ _ f rest => nested_field_requests f ++ nested_constructor_requests rest
 end.
Fixpoint nested_selected_field_fresh target (selected : field) : bool :=
 match selected with
 | nsf_constant t => no_ind_occ target t
 | nsf_recursive _ args => forallb (no_ind_occ target) args
 | nsf_product _ _ _ A B => no_ind_occ target A && nested_selected_field_fresh target B
 | nsf_nested _ => true
 end.
Fixpoint nested_selected_constructor_fresh target (selected : constructor) : bool :=
 match selected with
 | nsc_result args => forallb (no_ind_occ target) args
 | nsc_argument _ _ _ f rest => nested_selected_field_fresh target f && nested_selected_constructor_fresh target rest
 end.

Context (target : kername) (output : mutual_inductive_body)
 (assign : request -> list term * nat).
Definition nested_original_layout := forall i body, nth_error md.(ind_bodies) i = Some body ->
 ∑ copied, (nth_error output.(ind_bodies) i = Some copied) * (ind_realargs copied = ind_realargs body).
Record nested_copy_assignment_valid (r : request) := {
 ncav_body : one_inductive_body;
 ncav_lookup : nth_error output.(ind_bodies) (#|md.(ind_bodies)| + (assign r).2) = Some ncav_body;
 ncav_arity : #|(assign r).1 ++ skipn r.(nor_uniform) r.(nor_arguments)| = ind_realargs ncav_body;
 ncav_arguments : All (nested_retained owner target r.(nor_context))
   ((assign r).1 ++ skipn r.(nor_uniform) r.(nor_arguments))
}.

Lemma nested_selected_arguments_retained Γ args : All (no_block_occ owner Γ) args ->
 forallb (no_ind_occ target) args -> All (nested_retained owner target Γ) args.
Proof.
 induction 1; cbn; [constructor|]. move/andP=> [fresh rest]. constructor.
 - apply/andP; split; assumption.
 - now apply IHX.
Qed.

Theorem nested_materialized_field_valid (layout : nested_original_layout) Γ t selected :
 nested_field_selection Σ owner md Γ t selected ->
 nested_selected_field_fresh target selected ->
 All nested_copy_assignment_valid (nested_field_requests selected) ->
 nested_field_valid owner target output #|md.(ind_bodies)| Γ
   (nested_materialize_field Σ owner md assign selected).
Proof.
 induction 1 as [Γ t absent | Γ i args body found count absent |
   Γ na sA sB A B selected absent selection IH |
   Γ na s b A B T selected selection IH | Γ t reduct selected step selection IH | r |
   Γ s s' A selected selection IH | Γ T s' f selected selection IH]; cbn; intros fresh ready.
 - constructor. apply/andP; split; assumption.
 - destruct (layout _ _ found) as [copied [lookup size]].
   eapply nfv_valid_recursive; [eapply nth_error_Some_length; exact found|exact lookup|now rw size|].
   now apply nested_selected_arguments_retained.
 - move/andP: fresh=> [domain body]. constructor.
   + apply/andP; split; assumption.
   + now apply IH.
 - now apply IH.
 - now apply IH.
 - inversion ready as [|r' rest assigned tail]; subst. destruct assigned as [body lookup count retained].
   eapply nfv_valid_container; [exact r.(nor_foreign)|exact lookup|exact count|exact retained].
- now apply IH.
- now apply IH.
Qed.

Theorem nested_materialized_constructor_valid (layout : nested_original_layout) result Γ t selected :
 nested_constructor_selection Σ owner md result Γ t selected ->
 nested_selected_constructor_fresh target selected ->
 All nested_copy_assignment_valid (nested_constructor_requests selected) ->
 nested_constructor_valid owner target output #|md.(ind_bodies)| Γ
   (nested_materialize_constructor Σ owner md assign selected).
Proof.
 induction 1 as [Γ args retained | Γ na sA sB A B f rest selected remaining IH |
   Γ na s b A B T selected remaining IH]; cbn; intros fresh ready.
 - constructor. now apply nested_selected_arguments_retained.
 - move/andP: fresh=> [field_fresh rest_fresh]. apply All_app in ready as [field_ready rest_ready].
   constructor.
   + eapply nested_materialized_field_valid; eassumption.
   + eapply nested_constructor_valid_context_length; [apply IH; eassumption|reflexivity].
 - now apply IH.
Qed.

(** The input is the production certificate, not a hand-written source view.
    The returned selection exposes precisely the finite copy requests whose
    assignments must still be constructed and checked. *)
Theorem nested_positive_constructor_compilation result Γ t
 (positive : comparison_positive_constructor (convSpec0 typing) Σ owner md result Γ t) :
 ∑ selected,
 nested_constructor_selection Σ owner md result Γ t selected *
 (nested_original_layout -> nested_selected_constructor_fresh target selected ->
  All nested_copy_assignment_valid (nested_constructor_requests selected) ->
  comparison_positive_constructor (convSpec0 typing) Σ target output result Γ
   (nested_constructor_target target (abstract_ind_instance output) #|md.(ind_bodies)| result
     (nested_materialize_constructor Σ owner md assign selected))).
Proof.
 destruct (nested_select_positive_constructor Σ owner md result Γ t positive) as [selected selection].
 exists selected. split; [exact selection|]. intros layout fresh ready.
 apply positive_constructor_is_comparison_nested.
 eapply nested_constructor_target_positive. eapply nested_materialized_constructor_valid; eassumption.
Qed.
End Materialization.
