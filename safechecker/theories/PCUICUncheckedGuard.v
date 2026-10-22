(* Distributed under the terms of the MIT license. *)
(** * Temporary guard backend accepting every recursive block

    This backend performs no termination or productivity check. Its proof
    argument explicitly trusts each block to satisfy the kernel's abstract
    guard predicate. The decision always computes to [left], even when that
    proof is opaque. Use it only for experiments that deliberately skip guard
    checking; supply a real decision procedure for certified guard validation.
    [PCUICUncheckedGuardAnnotations] derives annotation-invariance obligations
    from the same acceptance assumption. *)
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICCumulativitySpec PCUICGuardCondition.

Definition unchecked_guard_checker {gc : GuardChecker}
    (assume_guarded : forall (Σ : global_env_ext) kind Γ ds,
      guard kind Σ Γ ds)
    (Σ : global_env_ext) kind Γ ds :
    {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds} :=
  left (assume_guarded Σ kind Γ ds).

(** A guard accepting every recursive block, for tests and examples that run
    the checkers on concrete inputs. It satisfies every law of
    [GuardCheckerCorrect]. Neither is a global instance: a test opts in with
    [#[local] Existing Instances accept_all_guard accept_all_guard_correct]. *)
Definition accept_all_guard : GuardChecker := {| guard _ _ _ _ := True |}.

Lemma accept_all_guard_correct {cf : checker_flags} :
  @GuardCheckerCorrect cf accept_all_guard.
Proof. constructor; trivial. Qed.
