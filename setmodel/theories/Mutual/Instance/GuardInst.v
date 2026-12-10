From MetaRocq.SafeChecker.GuardChecker Require PCUICStructuralGuard PCUICStructuralGuardCorrect PCUICGuardCorrectProofs.

(** The concrete guard of the Mutual and Nested layers: the structural guard
    [structural_guard_checker] and its laws are instances in every file that
    loads this one.  Core is generic in the guard and does not load it. *)
#[global] Existing Instances PCUICStructuralGuard.structural_guard_checker
  PCUICStructuralGuardCorrect.structural_guard_checker_correct.

From MetaRocq.SetModel Require GuardShape.

(** The structural guard has the shape the Mutual layer asks of the guard
    ([GuardShape.GuardShape]): its obligations are those of the
    recursor-shaped blocks, and it rejects every block of cofixpoints. *)
#[global] Instance structural_guard_shape : GuardShape.GuardShape.
Proof.
  constructor.
  - exact PCUICStructuralGuard.structural_obligations_spec.
  - exact PCUICGuardCorrectProofs.structural_cofix_guard_false.
Qed.
