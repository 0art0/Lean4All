(* Distributed under the terms of the MIT license. *)
(** Compatibility import for clients of the unchecked guard backend.
    Annotation transport is now part of [GuardCheckerCorrect], independently
    of the explicit acceptance assumption used by [unchecked_guard_checker]. *)
From MetaRocq.SafeChecker Require Export PCUICUncheckedGuard PCUICGuardAnnotationInterface.
