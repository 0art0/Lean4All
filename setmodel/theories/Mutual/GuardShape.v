(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC Require Import PCUICAst PCUICGuard.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.

(** * What the Mutual layer asks of the guard

    The Mutual model is generic in the guard checker [gc].  It reads a
    block of fixpoints through its obligations, so it asks that they be
    those of the recursor-shaped blocks ([FixShape.fix_obligation_list]),
    and it has no blocks of cofixpoints, so it asks that the guard reject
    them.  The structural guard satisfies both ([Instance/GuardInst.v]). *)
Class GuardShape {gc : GuardChecker} : Prop := {
  gsh_obligations : forall (Σ : global_env_ext) mfix,
    guard_obligations Σ mfix = FixShape.fix_obligation_list Σ mfix ;
  gsh_cofix : forall (Σ : global_env_ext) Γ mfix, cofix_guard Σ Γ mfix -> False }.
