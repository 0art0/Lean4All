(* Distributed under the terms of the MIT license. *)
(** Restriction below the modeled family can hold even when arbitrary
    predicates expose a dependency on an unreachable parameter slice. *)
From MetaRocq.SetModel Require Import SetLogic NestedFixedPoint NestedFixedPointLocality.
Set Default Goal Selector "!".
Module BoundedSlice.
Definition step (P : nested_pred nat) i : SProp :=
 match i with 0 => TrueS | 1 | 2 => P 2 | _ => FalseS end.
Definition reachable i : SProp := match i with 0 => TrueS | _ => FalseS end.
Definition region i : SProp := match i with 0 | 1 => TrueS | _ => FalseS end.
Lemma step_mono : nested_mono step.
Proof. intros P Q le i. destruct i as [|[|[|i]]]; cbn; [exact (fun h => h)|exact (le 2)|exact (le 2)|exact (fun h => h)]. Qed.
Lemma source_reachable : nested_le (nested_lfp step) reachable.
Proof. apply nested_lfp_least. intros i h. destruct i as [|[|[|i]]]; exact h. Qed.
Lemma unreachable_cycle : nested_lfp step 2 -> FalseS.
Proof. exact (source_reachable 2). Qed.
Lemma bounded_locality P : nested_le P (nested_lfp step) -> forall i,
 region i -> step P i -> step (fun j => region j ∧ P j) i.
Proof.
 intros bounded i inside h. destruct i as [|[|i]]; cbn in *.
 - exact h.
 - destruct (unreachable_cycle (bounded 2 h)).
 - destruct inside.
Qed.
Lemma unrestricted_locality_fails :
 (forall P i, region i -> step P i -> step (restrict_candidate region P) i) -> FalseS.
Proof.
 intro local. exact (fstS (local (fun _ => TrueS) 1 ttS ttS)).
Qed.
Theorem restricted_source_exact i :
 nested_lfp (bounded_restricted_operator step region) i ↔ region i ∧ nested_lfp step i.
Proof. apply bounded_restricted_lfp_exact; [exact step_mono|exact bounded_locality]. Qed.
End BoundedSlice.
