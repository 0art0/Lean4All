(* Distributed under the terms of the MIT license. *)
(** * Opt-in guard accepting every recursive block

    This guard performs no termination or productivity check and generates
    no obligations. Tests and the unguarded executable select it explicitly;
    its structural correctness laws do not imply normalization. *)
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICCumulativitySpec PCUICGuardSpecification.

(** A guard accepting every recursive block with no obligations, for tests
    and examples that run the checkers on concrete inputs. It satisfies every
    law of [GuardCheckerCorrect]. Neither is a global instance: a test opts in
    with [#[local] Existing Instances accept_all_guard accept_all_guard_correct]. *)
Definition accept_all_guard : GuardChecker :=
  {| guard _ _ _ _ := True; guard_obligations _ _ := nil |}.

Lemma accept_all_guard_correct {cf : checker_flags} :
  @GuardCheckerCorrect cf accept_all_guard.
Proof. constructor; constructor; intros; first [exact I | reflexivity | constructor]. Qed.
