(* Distributed under the terms of the MIT license. *)
(** Captures inserted by head translation are additional pruning roots. A source
    field can be closed and still need these variables after translation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICSigmaCalculus PCUICOnFreeVars.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedHeadTranslation NestedHeadTranslationRenaming
 NestedCapturePruning.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Definition nested_head_bindings := list ((inductive * Instance.t) * nested_head_target).
Fixpoint nested_head_lookup (bindings : nested_head_bindings) ind u :=
 match bindings with
 | [] => None
 | (head,target)::rest => if eqb (ind,u) head then Some target else nested_head_lookup rest ind u
 end.
Definition nested_head_capture_roots (bindings : nested_head_bindings) :=
 flat_map (fun entry => entry.2.(nht_prefix)) bindings.
Lemma nested_head_lookup_support P bindings ind u target :
 forallb (on_free_vars P) (nested_head_capture_roots bindings) ->
 nested_head_lookup bindings ind u = Some target ->
 forallb (on_free_vars P) target.(nht_prefix).
Proof.
 induction bindings as [|[head value] rest IH]; cbn; [discriminate|].
 rw forallb_app. move=> /andP [first remaining].
 destruct (eqb (ind,u) head); [intro same; now inversion same|].
 now apply IH.
Qed.
Lemma nested_translated_head_support mask bindings t :
 on_free_vars (capture_selected mask) t ->
 forallb (on_free_vars (capture_selected mask)) (nested_head_capture_roots bindings) ->
 on_free_vars (capture_selected mask)
   (nested_translate_heads (nested_lift_head_translation (nested_head_lookup bindings)) 0 t).
Proof.
 intros term_support roots_support.
 pose proof (nested_translate_lifted_heads_supported (nested_head_lookup bindings)
   (capture_selected mask) 0 t) as supported.
 setoid_rewrite shiftnP0 in supported. apply supported; [|exact term_support].
 intros ind u target found. eapply nested_head_lookup_support; eassumption.
Qed.
Definition nested_captured_head_translation mask bindings t :=
 nested_translate_heads
   (nested_lift_head_translation (nested_rename_head_translation (capture_down mask)
     (nested_head_lookup bindings))) 0 (capture_term mask t).
Definition nested_head_capture_certificate mask Γ bindings t :=
 ((closedn_ctx 0 (capture_context mask Γ) = true) *
  (closedn (capture_count mask) (nested_captured_head_translation mask bindings t) = true) *
  (rename (capture_up mask) (nested_captured_head_translation mask bindings t) =
    nested_translate_heads (nested_lift_head_translation (nested_head_lookup bindings)) 0 t))%type.
Theorem nested_head_capture_supported Γ bindings t mask :
 capture_dependencies mask Γ -> on_free_vars (capture_selected mask) t ->
 forallb (on_free_vars (capture_selected mask)) (nested_head_capture_roots bindings) ->
 nested_head_capture_certificate mask Γ bindings t.
Proof.
 intros dependencies term_support roots_support.
 pose proof (nested_translated_head_support mask bindings t term_support roots_support) as supported.
 unfold nested_head_capture_certificate, nested_captured_head_translation. rw -nested_translate_heads_capture.
 repeat split.
 - now apply capture_context_scoped.
 - now apply capture_term_scoped.
 - now apply capture_term_restore.
Qed.
Theorem nested_head_capture_correct Γ bindings t protected mask :
 capture_prune Γ (t :: nested_head_capture_roots bindings) protected = Some mask ->
 nested_head_capture_certificate mask Γ bindings t.
Proof.
 intro computed. pose proof (capture_prune_valid _ _ _ _ computed) as valid.
 move/andP: valid=> [/andP [dependencies roots] protected_ok].
 move/andP: roots=> [term_support roots_support].
 now apply nested_head_capture_supported.
Qed.

Record nested_head_capture_plan Γ bindings t protected := {
 nhcp_mask : list bool;
 nhcp_computed : capture_prune Γ (t::nested_head_capture_roots bindings) protected = Some nhcp_mask;
 nhcp_context_scope : closedn_ctx 0 (capture_context nhcp_mask Γ) = true;
 nhcp_term_scope : closedn (capture_count nhcp_mask) (nested_captured_head_translation nhcp_mask bindings t) = true;
 nhcp_restored : rename (capture_up nhcp_mask) (nested_captured_head_translation nhcp_mask bindings t) =
   nested_translate_heads (nested_lift_head_translation (nested_head_lookup bindings)) 0 t
}.
Definition nested_head_capture_total Γ bindings t protected :
 closedn_ctx 0 Γ -> closedn #|Γ| t ->
 forallb (closedn #|Γ|) (nested_head_capture_roots bindings) ->
 nested_head_capture_plan Γ bindings t protected.
Proof.
 intros context_scope term_scope prefix_scope.
 have roots_scope : forallb (closedn #|Γ|) (t::nested_head_capture_roots bindings).
 { cbn. now rewrite term_scope prefix_scope. }
 destruct (capture_prune_total Γ _ protected context_scope roots_scope) as [mask computed].
 destruct (nested_head_capture_correct Γ bindings t protected mask computed) as [[context_ok term_ok] restored].
 exact {| nhcp_mask := mask; nhcp_computed := computed; nhcp_context_scope := context_ok;
   nhcp_term_scope := term_ok; nhcp_restored := restored |}.
Defined.
