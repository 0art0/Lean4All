(* Distributed under the terms of the MIT license. *)
(** Projecting a satisfying source assignment gives a satisfying assignment for
    the pruned context, including retained local definitions. This is a semantic
    context theorem, not syntactic typing strengthening or an assertion that
    every target assignment extends to the source context. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICOnFreeVars.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSound ModelCapturePruning
 NestedCapturePruning.
From Stdlib Require Import ssreflect ssrbool.
Module ModelCaptureContext (Import Z : IZFU).
Module Import S := ModelSound.ModelSound Z.
Module C := ModelCapturePruning.ModelCapturePruning Z.
Import L.
Set Default Goal Selector "!".

(** [ModelSound] carries its own included interpreter record; instantiate the
    interpretation equation at that record, not a separate functor instance. *)
Lemma capture_sound_interpretation g v env mask t : on_free_vars (capture_selected mask) t ->
 interp g v env t ≡ interp g v (C.capture_environment mask env) (capture_term mask t).
Proof.
 intro supported.
 refine (match capture_term_restore mask t supported in _ = result return
   interp g v env result ≡ interp g v (C.capture_environment mask env) (capture_term mask t)
   with eq_refl => _ end).
 exact (interp_rename g v (capture_up mask) (capture_term mask t) env).
Qed.
Lemma capture_sound_prune_interpretation Γ roots protected mask g v env t :
 capture_prune Γ roots protected = Some mask -> In t roots ->
 interp g v env t ≡ interp g v (C.capture_environment mask env) (capture_term mask t).
Proof.
 intros computed member. apply capture_sound_interpretation.
 pose proof (capture_prune_valid _ _ _ _ computed) as checked.
 move/andP: checked=> [/andP [_ supported] _].
 now apply forallb_forall with (x := t) in supported.
Qed.

Theorem capture_context_satisfied g v mask Γ env :
 capture_dependencies mask Γ -> sat_ctx g v env Γ ->
 sat_ctx g v (C.capture_environment mask env) (capture_context mask Γ).
Proof.
 induction mask as [|keep rest IH] in Γ,env |- *; destruct Γ as [|d tail];
 cbn [capture_dependencies capture_context]; try discriminate.
 - intros _ _. exact ttS.
 - intro checked. pose proof (proj1 (andb_true_iff _ _) checked) as pair.
   pose proof (proj1 pair) as dependencies. pose proof (proj2 pair) as support.
   intros [tail_sat [type_sat body_sat]].
   destruct keep.
   + cbn [sat_ctx]. split.
     * exact (IH tail (fun n => env (S n)) dependencies tail_sat).
     * split.
       -- assert (supported : on_free_vars (capture_selected rest) d.(decl_type)).
          { destruct d as [na body ty s]; destruct body; cbn in support |- *;
            [now move/andP: support=> [_ h]|exact support]. }
          exact (transpS (fun A => env 0 ∈ A)
            (capture_sound_interpretation g v (fun n => env (S n)) rest d.(decl_type) supported) type_sat).
       -- destruct d as [na body ty s]; destruct body as [b|]; cbn in support, body_sat |- *; [|exact ttS].
          pose proof (proj1 (andb_true_iff _ _) support) as paired.
          pose proof (proj1 paired) as supported.
          exact (trans body_sat (capture_sound_interpretation g v (fun n => env (S n)) rest b supported)).
   + exact (IH tail (fun n => env (S n)) dependencies tail_sat).
Qed.
Theorem capture_prune_context_satisfied Γ roots protected mask g v env :
 capture_prune Γ roots protected = Some mask -> sat_ctx g v env Γ ->
 sat_ctx g v (C.capture_environment mask env) (capture_context mask Γ).
Proof.
 intros computed satisfied. pose proof (capture_prune_valid _ _ _ _ computed) as checked.
 pose proof (proj1 (proj1 (andb_true_iff _ _) checked)) as first.
 pose proof (proj1 (proj1 (andb_true_iff _ _) first)) as dependencies.
 now apply capture_context_satisfied.
Qed.

Theorem capture_prune_typed_value Γ roots protected mask g v env t A :
 capture_prune Γ roots protected = Some mask -> In t roots -> In A roots ->
 sat_ctx g v env Γ -> interp g v env t ∈ interp g v env A ->
 sat_ctx g v (C.capture_environment mask env) (capture_context mask Γ) ∧
 interp g v (C.capture_environment mask env) (capture_term mask t) ∈
 interp g v (C.capture_environment mask env) (capture_term mask A).
Proof.
 intros computed term_member type_member satisfied member. split.
 - exact (capture_prune_context_satisfied _ _ _ _ _ _ _ computed satisfied).
 - exact (transp2S (fun x X => x ∈ X)
    (capture_sound_prune_interpretation _ _ _ _ _ _ _ t computed term_member)
    (capture_sound_prune_interpretation _ _ _ _ _ _ _ A computed type_member) member).
Qed.
End ModelCaptureContext.
