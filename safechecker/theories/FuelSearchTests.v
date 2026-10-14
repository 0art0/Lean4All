(* Distributed under the terms of the MIT license. *)
(** Search policies must preserve their different success guarantees. *)
From Partial Require Import Util Partial.
From MetaRocq.SafeChecker Require Import FuelSearch.
From Stdlib Require Import Lia PeanoNat.
Set Default Goal Selector "!".

(** The definedness proof is opaque; evaluation still finds the first
    success. Later successful runs deliberately return different values. *)
Definition delayed_answer fuel : option nat := if Nat.ltb fuel 3 then None else Some fuel.

Lemma delayed_answer_defined : defined (search_fuel delayed_answer).
Proof. exact (search_fuel_defined_at delayed_answer 5 5 eq_refl). Qed.

Example unbounded_search_uses_first_success :
  value (search_fuel delayed_answer) delayed_answer_defined = 3.
Proof. vm_compute. reflexivity. Qed.

Definition isolated_answer fuel : option nat :=
  if Nat.eqb fuel 2 then Some 17 else None.

Lemma isolated_answer_defined : defined (search_fuel isolated_answer).
Proof. exact (search_fuel_defined_at isolated_answer 2 17 eq_refl). Qed.

Example linear_search_finds_isolated_success :
  value (search_fuel isolated_answer) isolated_answer_defined = 17.
Proof. vm_compute. reflexivity. Qed.

Definition threshold_answer fuel : option nat :=
  if Nat.ltb fuel 6 then None else Some fuel.

Lemma doubling_answer_defined :
  defined (search_fuel_with (fun n => S (n + n)) threshold_answer).
Proof.
  apply search_fuel_with_defined; [intro n; lia|].
  exists 6. intros fuel large. exists fuel. unfold threshold_answer.
  destruct (Nat.ltb fuel 6) eqn:small; [|reflexivity].
  apply Nat.ltb_lt in small. lia.
Qed.

Example doubling_search_skips_intermediate_bounds :
  value (search_fuel_with (fun n => S (n + n)) threshold_answer)
    doubling_answer_defined = 7.
Proof. vm_compute. reflexivity. Qed.
