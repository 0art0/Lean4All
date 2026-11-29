(* Distributed under the terms of the MIT license. *)
(** Binary decomposition of the mathematical bitwise operations. *)
From Stdlib Require Import NArith Lia.
Local Open Scope N_scope.

Local Unset Allow StrictProp.

Inductive bit_operation := bit_and | bit_or | bit_xor.
Definition bit_function op :=
 match op with bit_and => andb | bit_or => orb | bit_xor => xorb end.
Definition bit_result op :=
 match op with bit_and => N.land | bit_or => N.lor | bit_xor => N.lxor end.
Definition bit_recompose (bit : bool) value := 2*value + N.b2n bit.

Lemma bit_result_bit op a b n :
 N.testbit (bit_result op a b) n =
 bit_function op (N.testbit a n) (N.testbit b n).
Proof. destruct op; simpl; [apply N.land_spec|apply N.lor_spec|apply N.lxor_spec]. Qed.

Lemma bit_recompose_bit_zero bit value : N.testbit (bit_recompose bit value) 0 = bit.
Proof. apply N.testbit_0_r. Qed.
Lemma bit_recompose_bit_successor bit value n :
 N.testbit (bit_recompose bit value) (N.succ n) = N.testbit value n.
Proof. apply N.testbit_succ_r. Qed.

Lemma bit_result_halves op a b :
 bit_result op a b = bit_recompose (bit_function op (N.odd a) (N.odd b))
  (bit_result op (a/2) (b/2)).
Proof.
 apply N.bits_inj. intro n. pattern n. apply N.peano_ind; clear n.
 - rewrite bit_result_bit, bit_recompose_bit_zero. now rewrite !N.bit0_odd.
 - intros n _. rewrite bit_recompose_bit_successor, !bit_result_bit.
   now rewrite <- !N.testbit_div2, !N.div2_div.
Qed.

Lemma bit_result_zero_left op n :
 bit_result op 0 n = if bit_function op false true then n else 0.
Proof. destruct op; reflexivity. Qed.
Lemma bit_result_zero_right op n :
 bit_result op n 0 = if bit_function op true false then n else 0.
Proof. destruct op; destruct n; reflexivity. Qed.

Definition bit_worker_equations op (worker : N -> N -> N -> N) :=
 forall fuel a b, a < N.succ fuel ->
 worker (N.succ fuel) a b =
 if N.eqb a 0 then if bit_function op false true then b else 0
 else if N.eqb b 0 then if bit_function op true false then a else 0
 else bit_recompose (bit_function op (N.odd a) (N.odd b)) (worker fuel (a/2) (b/2)).

Theorem bit_worker_correct op worker : bit_worker_equations op worker ->
 forall fuel a b, a < fuel -> worker fuel a b = bit_result op a b.
Proof.
 intro equations. apply (N.peano_ind (fun fuel => forall a b, a < fuel -> _)).
 - intros a b bounded. exfalso; lia.
 - intros fuel previous a b bounded. rewrite equations by exact bounded.
   destruct (N.eqb a 0) eqn:zeroa.
   + apply N.eqb_eq in zeroa; subst a. symmetry; apply bit_result_zero_left.
   + destruct (N.eqb b 0) eqn:zerob.
     * apply N.eqb_eq in zerob; subst b. symmetry; apply bit_result_zero_right.
     * rewrite previous.
       -- symmetry; apply bit_result_halves.
       -- apply N.eqb_neq in zeroa. pose proof (N.div_lt a 2 ltac:(lia) ltac:(lia)). lia.
Qed.
