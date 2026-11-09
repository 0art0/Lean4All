(* Distributed under the terms of the MIT license. *)
(** Capture compression preserves set interpretation under the selected
    semantic environment. No well-typedness of the output or source-to-target
    global environment translation is assumed or concluded. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICOnFreeVars.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelInterp
 NestedCapturePruning NestedFixedPoint NestedCapturedParameters.
Module ModelCapturePruning (Import Z : IZFU).
Module Import M := ModelInterp.ModelInterp Z.
Set Default Goal Selector "!".
Definition capture_environment mask (env : nat -> ZFSet) := fun n => env (capture_up mask n).
Lemma capture_interpretation g v env mask t : on_free_vars (capture_selected mask) t ->
 interp g v env t ≡ interp g v (capture_environment mask env) (capture_term mask t).
Proof.
 intro supported.
 refine (match capture_term_restore mask t supported in _ = result return
   interp g v env result ≡ interp g v (capture_environment mask env) (capture_term mask t)
   with eq_refl => _ end).
 exact (interp_rename g v (capture_up mask) (capture_term mask t) env).
Qed.
Theorem capture_prune_interpretation Γ roots protected mask g v env t :
 capture_prune Γ roots protected = Some mask -> In t roots ->
 interp g v env t ≡ interp g v (capture_environment mask env) (capture_term mask t).
Proof.
 intros computed member. pose proof (capture_prune_valid _ _ _ _ computed) as valid.
 unfold capture_check in valid. apply andb_true_iff in valid as [valid _].
 apply andb_true_iff in valid as [_ supported].
 apply capture_interpretation. now apply forallb_forall with (x := t) in supported.
Qed.
Theorem capture_pruned_container {I J : Set}
 (G : nested_pred I -> ZFSet -> nested_pred J -> nested_pred J)
 (Gmono : forall X X' e Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (G X e Y) (G X' e Y'))
 X g v env mask t j : on_free_vars (capture_selected mask) t ->
 nested_lfp (G X (interp g v env t)) j ↔
 nested_lfp (captured_operator G X)
   (interp g v (capture_environment mask env) (capture_term mask t),j).
Proof.
 intro supported.
 refine (transpS (fun e => nested_lfp (G X (interp g v env t)) j ↔
   nested_lfp (captured_operator G X) (e,j))
   (capture_interpretation g v env mask t supported) _).
 apply captured_lfp_slice, Gmono.
Qed.
End ModelCapturePruning.
