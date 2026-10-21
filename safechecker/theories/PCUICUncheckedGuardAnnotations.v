(* Distributed under the terms of the MIT license. *)
(** Annotation transport for the temporary backend accepting every block.
    The same explicit acceptance assumption as [unchecked_guard_checker]
    discharges both obligations; no additional assumption is introduced. *)
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICCumulativitySpec.
From MetaRocq.SafeChecker Require Import PCUICUncheckedGuard PCUICGuardAnnotationInterface.
Set Default Goal Selector "!".

Definition unchecked_guard_annotation_invariant {cf : checker_flags}
    (assume_guarded : forall (Σ : global_env_ext) kind Γ ds,
      guard kind Σ Γ ds) : @GuardAnnotationInvariant cf.
Proof.
  constructor.
  - intros kind Σ Γ ds out same guarded. exact (assume_guarded Σ kind Γ out).
  - intros kind Σ Σ' Γ ds same guarded. exact (assume_guarded Σ' kind Γ ds).
Defined.
