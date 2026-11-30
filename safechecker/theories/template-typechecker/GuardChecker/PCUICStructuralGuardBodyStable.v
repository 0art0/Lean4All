(* Distributed under the terms of the MIT license. *)
(** The structural guard is stable along [body_agree]: it reads the
    environment only through inductive lookups, which [body_agree] keeps. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardObligations
     PCUICBodyWeakeningEnv.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICFixShapeSkeleton
     PCUICStructuralGuard PCUICGuardCorrectProofs.
Import FixShape.

Lemma answers_alike_inductive Σ Σ' :
  inductive_lookup_agree Σ Σ' -> answers_alike Σ Σ' lookup_ind.
Proof. intros hlook kn m hl _. rw /lookup_ind (hlook _ _ hl) hl //. Qed.

#[export] Instance structural_guard_body_stable {cf : checker_flags} :
  @GuardBodyStable cf structural_guard_checker.
Proof.
  intros b Σ Σ' Γ mfix hba _ h.
  apply structural_guard_spec in h; apply structural_guard_spec.
  destruct b; cbn [GuardDef.structural_guard fst] in *; try discriminate.
  eapply skeleton_accepted_lookups; [eassumption|].
  apply answers_alike_skeleton, answers_alike_inductive, (ba_inductive _ _ hba).
Qed.
