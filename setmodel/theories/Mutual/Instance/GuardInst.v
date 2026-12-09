From MetaRocq.SafeChecker.GuardChecker Require PCUICStructuralGuard PCUICStructuralGuardCorrect.

(** The concrete guard of the Mutual and Nested layers: the structural guard
    [structural_guard_checker] and its laws are instances in every file that
    loads this one.  Core is generic in the guard and does not load it. *)
#[global] Existing Instances PCUICStructuralGuard.structural_guard_checker
  PCUICStructuralGuardCorrect.structural_guard_checker_correct.
