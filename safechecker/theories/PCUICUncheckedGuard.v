(* Distributed under the terms of the MIT license. *)
(** * Temporary guard backend accepting every recursive block

    This backend performs no termination or productivity check. Its proof
    argument explicitly trusts each block to satisfy the kernel's abstract
    guard predicate. The decision always computes to [left], even when that
    proof is opaque. Use it only for experiments that deliberately skip guard
    checking; supply a real decision procedure for certified guard validation.
    [PCUICUncheckedGuardAnnotations] derives annotation-invariance obligations
    from the same acceptance assumption. *)
From MetaRocq.PCUIC Require Import PCUICAst PCUICCumulativitySpec.

Definition unchecked_guard_checker
    (assume_guarded : forall (Σ : global_env_ext) kind Γ ds,
      guard kind Σ Γ ds)
    (Σ : global_env_ext) kind Γ ds :
    {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds} :=
  left (assume_guarded Σ kind Γ ds).
