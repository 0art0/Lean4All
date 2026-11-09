(* Distributed under the terms of the MIT license. *)
(** Captured indices interpreted in PCUIC environments. These equations connect
    semantic specialization to the existing substitution interpretation. They
    do not assert that an arbitrary container has the required constructor view. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelTelescope NestedCapturedParameters NestedFixedPoint.
Module ModelNestedCapture (Import Z : IZFU).
Module Import M := ModelTelescope.ModelTelescope Z.
Set Default Goal Selector "!".
Section Capture.
Context {I J : Set}
 (G : nested_pred I -> ZFSet -> nested_pred J -> nested_pred J)
 (Gmono : forall X X' e Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (G X e Y) (G X' e Y')).

Lemma interpreted_capture_specialization X g v env capture j :
 nested_lfp (G X (interp g v env capture)) j ↔
 nested_lfp (captured_operator G X) (interp g v env capture,j).
Proof. apply captured_lfp_slice, Gmono. Qed.

Lemma interpreted_capture_substitution X g v env s k capture j :
 nested_lfp (captured_operator G X) (interp g v env (subst s k capture),j) ↔
 nested_lfp (G X (interp g v (subst_env g v s k env) capture)) j.
Proof.
 refine (transpS (fun e => nested_lfp (captured_operator G X) (e,j) ↔
   nested_lfp (G X (interp g v (subst_env g v s k env) capture)) j)
   (sym (interp_subst g v s k capture env)) _).
 split; intro h.
 - exact (sndS (captured_lfp_slice G Gmono X _ j) h).
 - exact (fstS (captured_lfp_slice G Gmono X _ j) h).
Qed.

Lemma interpreted_capture_context_substitution X g v env s capture j :
 nested_lfp (captured_operator G X) (interp g v env (subst0 s capture),j) ↔
 nested_lfp (G X (interp g v (ctx_env #|s| (map (interp g v env) s) env) capture)) j.
Proof.
 refine (transpS (fun e => nested_lfp (captured_operator G X) (e,j) ↔
   nested_lfp (G X (interp g v (ctx_env #|s| (map (interp g v env) s) env) capture)) j)
   (sym (interp_subst_list g v s capture env)) _).
 split; intro h.
 - exact (sndS (captured_lfp_slice G Gmono X _ j) h).
 - exact (fstS (captured_lfp_slice G Gmono X _ j) h).
Qed.

(** Universe substitution changes the capture's valuation. The remaining
    semantic parameters X and index j are held fixed by this equation. *)
Lemma interpreted_capture_universe_substitution X g v env u capture j (hg : genv_ok g) :
 nested_lfp (captured_operator G X) (interp g v env (subst_instance u capture),j) ↔
 nested_lfp (G X (interp g (subst_instance_valuation u v) env capture)) j.
Proof.
 refine (transpS (fun e => nested_lfp (captured_operator G X) (e,j) ↔
   nested_lfp (G X (interp g (subst_instance_valuation u v) env capture)) j)
   (sym (interp_subst_instance g v u capture env hg)) _).
 split; intro h.
 - exact (sndS (captured_lfp_slice G Gmono X _ j) h).
 - exact (fstS (captured_lfp_slice G Gmono X _ j) h).
Qed.
End Capture.

(** A typing-style captured result type is evaluated in the substituted
    environment, not discarded or read in the old binder context. *)
Example interpreted_all_capture_substitution {A : Set} (R : nested_pred (A * ZFSet))
 g v env s k capture a :
 nested_lfp (captured_operator captured_all_step R)
   (interp g v env (subst s k capture), [a]) ↔
 R (a, interp g v (subst_env g v s k env) capture).
Proof.
 refine (transpS (fun e => nested_lfp (captured_operator captured_all_step R) (e,[a]) ↔
   R (a, interp g v (subst_env g v s k env) capture))
   (sym (interp_subst g v s k capture env)) _).
 apply captured_all_singleton.
Qed.
End ModelNestedCapture.
