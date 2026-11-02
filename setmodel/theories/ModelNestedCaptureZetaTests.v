(* Distributed under the terms of the MIT license. *)
(** The automatic dead-capture repair has an interpretation equation without
    generated typing, conversion soundness, or normalization assumptions. *)
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedTypedReduction
 NestedCaptureZeta NestedCaptureIndependenceTests NestedCapturePruningTests
 NestedCaptureMinimalityTests.
Module ModelNestedCaptureZetaTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Import M := ModelNestedTypedReduction.ModelNestedTypedReduction Z C.
Import L.
Theorem dead_capture_representative g v E :
 interp g v E nci_dead_parameter ≡ interp g v E cp_recursive_type.
Proof.
 exact (nested_capture_type_plan_interpretation g v _ _ _ nci_automatic_capture
   nci_dead_parameter (or_introl eq_refl) E).
Qed.
End ModelNestedCaptureZetaTests.
