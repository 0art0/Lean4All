(* Distributed under the terms of the MIT license. *)
(** Equations for the bounded workers used by Lean's natural arithmetic.
    Bounds are mathematical invariants of calls, not extracted proof bodies.
    Source registration must verify the corresponding actual worker steps. *)
From Stdlib Require Import NArith Lia.
Local Open Scope N_scope.

Definition division_worker_equations (worker : N -> N -> N -> N) : Prop :=
 forall fuel x y, 0 < y -> x < N.succ fuel ->
 worker y (N.succ fuel) x =
 if N.leb y x then N.succ (worker y fuel (x-y)) else 0.
Definition remainder_worker_equations (worker : N -> N -> N -> N) : Prop :=
 forall fuel x y, 0 < y -> x < N.succ fuel ->
 worker y (N.succ fuel) x =
 if N.leb y x then worker y fuel (x-y) else x.

Lemma quotient_subtract_once x y : 0 < y -> y <= x ->
 N.succ ((x-y)/y) = x/y.
Proof.
 intros positive ordered. replace x with ((x-y)+1*y) at 2 by nia.
 rewrite N.div_add by lia. nia.
Qed.
Lemma remainder_subtract_once x y : 0 < y -> y <= x ->
 (x-y) mod y = x mod y.
Proof.
 intros positive ordered. replace x with ((x-y)+1*y) at 2 by nia.
 rewrite N.Div0.mod_add by lia. reflexivity.
Qed.

Theorem division_worker_correct worker : division_worker_equations worker ->
 forall fuel x y, 0 < y -> x < fuel -> worker y fuel x = x/y.
Proof.
 intros steps fuel. induction fuel using N.peano_ind; intros x y positive bounded.
 - lia.
 - rewrite steps by assumption. destruct (N.leb_spec y x) as [ordered|small].
   + rewrite IHfuel by nia. now apply quotient_subtract_once.
   + symmetry. now apply N.div_small.
Qed.
Theorem remainder_worker_correct worker : remainder_worker_equations worker ->
 forall fuel x y, 0 < y -> x < fuel -> worker y fuel x = x mod y.
Proof.
 intros steps fuel. induction fuel using N.peano_ind; intros x y positive bounded.
 - lia.
 - rewrite steps by assumption. destruct (N.leb_spec y x) as [ordered|small].
   + rewrite IHfuel by nia. now apply remainder_subtract_once.
   + symmetry. now apply N.mod_small.
Qed.

Definition gcd_worker_equations (worker : N -> N -> N -> N) : Prop :=
 forall fuel m n, m < N.succ fuel ->
 worker (N.succ fuel) m n =
 if N.eqb m 0 then n else worker fuel (n mod m) m.
Theorem gcd_worker_correct worker : gcd_worker_equations worker ->
 forall fuel m n, m < fuel -> worker fuel m n = N.gcd m n.
Proof.
 intros steps fuel. induction fuel using N.peano_ind; intros m n bounded.
 - lia.
 - rewrite steps by assumption. destruct (N.eqb_spec m 0) as [->|positive].
   + now rewrite N.gcd_0_l.
   + rewrite IHfuel; [now rewrite N.Lcm0.gcd_mod|].
     pose proof (N.mod_lt n m positive). lia.
Qed.

Definition division_entry_equations (worker : N -> N -> N -> N) (f : N -> N -> N) : Prop :=
 (forall x, f x 0 = 0) /\
 (forall x y, 0 < y -> f x y = worker y (N.succ x) x).
Definition remainder_entry_equations (worker : N -> N -> N -> N) (f : N -> N -> N) : Prop :=
 (forall x, f x 0 = x) /\
 (forall x y, 0 < y -> f x y = worker y (N.succ x) x).
Theorem division_entry_correct worker f :
 division_worker_equations worker -> division_entry_equations worker f ->
 forall x y, f x y = N.div x y.
Proof.
 intros steps [zero positive] x y. destruct (N.eqb_spec y 0) as [->|nonzero].
 - now rewrite zero, N.div_0_r.
 - rewrite positive by lia. apply division_worker_correct; [exact steps|lia|lia].
Qed.
Theorem remainder_entry_correct worker f :
 remainder_worker_equations worker -> remainder_entry_equations worker f ->
 forall x y, f x y = N.modulo x y.
Proof.
 intros steps [zero positive] x y. destruct (N.eqb_spec y 0) as [->|nonzero].
 - now rewrite zero, N.mod_0_r.
 - rewrite positive by lia. apply remainder_worker_correct; [exact steps|lia|lia].
Qed.
