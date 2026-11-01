(* Distributed under the terms of the MIT license. *)
(** Capture compression preserves interpretation after symbolic arity-head
    translation. Correspondence with the original global environment is separate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelCapturePruning
 NestedHeadTranslation NestedHeadCaptureSupport NestedCapturePruning.
Module ModelHeadCaptureSupport (Import Z : IZFU).
Include ModelCapturePruning.ModelCapturePruning Z.
Import M.
Theorem nested_head_capture_interpretation Γ bindings t protected mask g v env :
 capture_prune Γ (t::nested_head_capture_roots bindings) protected = Some mask ->
 interp g v env (nested_translate_heads (nested_lift_head_translation (nested_head_lookup bindings)) 0 t) ≡
 interp g v (capture_environment mask env) (nested_captured_head_translation mask bindings t).
Proof.
 intro computed.
 pose proof (nested_head_capture_correct Γ bindings t protected mask computed) as certificate.
 destruct certificate as [[context_scope term_scope] restored].
 refine (match restored in _ = original return
   interp g v env original ≡ interp g v (capture_environment mask env)
     (nested_captured_head_translation mask bindings t) with eq_refl => _ end).
 exact (interp_rename g v (capture_up mask) (nested_captured_head_translation mask bindings t) env).
Qed.
End ModelHeadCaptureSupport.
