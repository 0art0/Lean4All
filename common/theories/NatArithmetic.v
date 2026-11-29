(* Distributed under the terms of the MIT license. *)
(** Recursive equations characterize the binary arithmetic implementation.
    A registration validator must establish these equations for the actual
    function. Names and declared function types alone establish none of them. *)
From Stdlib Require Import NArith.
From MetaRocq.Common Require NatLit.
Local Open Scope N_scope.

Definition nat_binary := NatLit.natlit -> NatLit.natlit -> NatLit.natlit.
Definition nat_predecessor (a : NatLit.natlit) := NatLit.of_N (N.pred (NatLit.to_N a)).

Definition addition_equations (f : nat_binary) : Prop :=
 (forall a, f a (NatLit.of_N 0) = a) /\
 (forall a b, f a (NatLit.succ b) = NatLit.succ (f a b)).

Theorem addition_equations_correct f : addition_equations f ->
 forall a b, f a b = NatLit.add a b.
Proof.
 intros [zero step] a [b]. induction b using N.peano_ind.
 - rewrite zero. apply NatLit.to_N_inj. cbn [NatLit.of_N NatLit.to_N NatLit.add]. now rewrite N.add_0_r.
 - change (f a (NatLit.succ (NatLit.of_N b)) = NatLit.add a (NatLit.of_N (N.succ b))).
   change (f a (NatLit.of_N b) = NatLit.add a (NatLit.of_N b)) in IHb.
   rewrite step, IHb. apply NatLit.to_N_inj. cbn [NatLit.of_N NatLit.to_N NatLit.add NatLit.succ].
   now rewrite N.add_succ_r.
Qed.

Definition subtraction_equations (f : nat_binary) : Prop :=
 (forall a, f a (NatLit.of_N 0) = a) /\
 (forall a b, f a (NatLit.succ b) = nat_predecessor (f a b)).

Theorem subtraction_equations_correct f : subtraction_equations f ->
 forall a b, f a b = NatLit.sub a b.
Proof.
 intros [zero step] a [b]. induction b using N.peano_ind.
 - rewrite zero. apply NatLit.to_N_inj. cbn [NatLit.of_N NatLit.to_N NatLit.sub]. now rewrite N.sub_0_r.
 - change (f a (NatLit.succ (NatLit.of_N b)) = NatLit.sub a (NatLit.of_N (N.succ b))).
   change (f a (NatLit.of_N b) = NatLit.sub a (NatLit.of_N b)) in IHb.
   rewrite step, IHb. apply NatLit.to_N_inj.
   cbn [NatLit.of_N NatLit.to_N NatLit.sub NatLit.succ nat_predecessor].
   now rewrite N.sub_succ_r.
Qed.

Definition multiplication_equations (add f : nat_binary) : Prop :=
 (forall a, f a (NatLit.of_N 0) = NatLit.of_N 0) /\
 (forall a b, f a (NatLit.succ b) = add (f a b) a).

Theorem multiplication_equations_correct add f :
 addition_equations add -> multiplication_equations add f ->
 forall a b, f a b = NatLit.mul a b.
Proof.
 intros add_valid [zero step] a [b]. induction b using N.peano_ind.
 - rewrite zero. apply NatLit.to_N_inj. cbn [NatLit.of_N NatLit.to_N NatLit.mul]. now rewrite N.mul_0_r.
 - change (f a (NatLit.succ (NatLit.of_N b)) = NatLit.mul a (NatLit.of_N (N.succ b))).
   change (f a (NatLit.of_N b) = NatLit.mul a (NatLit.of_N b)) in IHb.
   rewrite step, IHb, (addition_equations_correct _ add_valid).
   apply NatLit.to_N_inj. cbn [NatLit.of_N NatLit.to_N NatLit.mul NatLit.add NatLit.succ].
   now rewrite N.mul_succ_r.
Qed.

Definition power_equations (mul f : nat_binary) : Prop :=
 (forall a, f a (NatLit.of_N 0) = NatLit.of_N 1) /\
 (forall a b, f a (NatLit.succ b) = mul (f a b) a).

Theorem power_equations_correct mul f :
 (forall a b, mul a b = NatLit.mul a b) -> power_equations mul f ->
 forall a b, f a b = NatLit.pow a b.
Proof.
 intros mul_valid [zero step] a [b]. induction b using N.peano_ind.
 - rewrite zero. apply NatLit.to_N_inj. cbn [NatLit.of_N NatLit.to_N NatLit.pow]. now rewrite N.pow_0_r.
 - change (f a (NatLit.succ (NatLit.of_N b)) = NatLit.pow a (NatLit.of_N (N.succ b))).
   change (f a (NatLit.of_N b) = NatLit.pow a (NatLit.of_N b)) in IHb.
   rewrite step, IHb, mul_valid. apply NatLit.to_N_inj.
   cbn [NatLit.of_N NatLit.to_N NatLit.pow NatLit.mul NatLit.succ].
   rewrite N.pow_succ_r by apply N.le_0_l. apply N.mul_comm.
Qed.

Definition nat_comparison := NatLit.natlit -> NatLit.natlit -> bool.
Definition equality_equations (f : nat_comparison) : Prop :=
 f (NatLit.of_N 0) (NatLit.of_N 0) = true /\
 (forall b, f (NatLit.of_N 0) (NatLit.succ b) = false) /\
 (forall a, f (NatLit.succ a) (NatLit.of_N 0) = false) /\
 (forall a b, f (NatLit.succ a) (NatLit.succ b) = f a b).

Theorem equality_equations_correct f : equality_equations f ->
 forall a b, f a b = NatLit.eqb a b.
Proof.
 intros [zz [zs [sz ss]]].
 assert (correct : forall a b, f (NatLit.of_N a) (NatLit.of_N b) = N.eqb a b).
 { induction a using N.peano_ind; intro b.
   - induction b using N.peano_ind.
     + exact zz.
     + change (f (NatLit.of_N 0) (NatLit.succ (NatLit.of_N b)) = N.eqb 0 (N.succ b)).
       rewrite zs. symmetry. apply N.eqb_neq. apply N.neq_0_succ.
   - induction b using N.peano_ind.
     + change (f (NatLit.succ (NatLit.of_N a)) (NatLit.of_N 0) = N.eqb (N.succ a) 0).
       rewrite sz. symmetry. apply N.eqb_neq. apply N.neq_succ_0.
     + change (f (NatLit.succ (NatLit.of_N a)) (NatLit.succ (NatLit.of_N b)) = N.eqb (N.succ a) (N.succ b)).
       rewrite ss, IHa. apply Bool.eq_true_iff_eq. rewrite !N.eqb_eq.
       split; intro same; [now f_equal|now apply N.succ_inj in same].
 }
 intros [a] [b]. apply correct.
Qed.

Definition ordering_equations (f : nat_comparison) : Prop :=
 (forall b, f (NatLit.of_N 0) b = true) /\
 (forall a, f (NatLit.succ a) (NatLit.of_N 0) = false) /\
 (forall a b, f (NatLit.succ a) (NatLit.succ b) = f a b).

Theorem ordering_equations_correct f : ordering_equations f ->
 forall a b, f a b = NatLit.leb a b.
Proof.
 intros [zero [sz ss]].
 assert (correct : forall a b, f (NatLit.of_N a) (NatLit.of_N b) = N.leb a b).
 { induction a using N.peano_ind; intro b.
   - rewrite zero. symmetry. apply N.leb_le. apply N.le_0_l.
   - induction b using N.peano_ind.
     + change (f (NatLit.succ (NatLit.of_N a)) (NatLit.of_N 0) = N.leb (N.succ a) 0).
       rewrite sz. symmetry. apply N.leb_gt. apply N.lt_0_succ.
     + change (f (NatLit.succ (NatLit.of_N a)) (NatLit.succ (NatLit.of_N b)) = N.leb (N.succ a) (N.succ b)).
       rewrite ss, IHa. apply Bool.eq_true_iff_eq. rewrite !N.leb_le.
       apply N.succ_le_mono.
 }
 intros [a] [b]. apply correct.
Qed.

Example projection_is_not_addition :
 ~ addition_equations (fun a _ => a).
Proof.
 intros [_ step]. specialize (step (NatLit.of_N 0) (NatLit.of_N 0)).
 discriminate step.
Qed.

Lemma binary_addition_equations : addition_equations NatLit.add.
Proof.
 split; intros.
 - apply NatLit.to_N_inj. cbn [NatLit.to_N NatLit.add NatLit.of_N]. now rewrite N.add_0_r.
 - apply NatLit.to_N_inj. cbn [NatLit.to_N NatLit.of_N NatLit.add NatLit.succ]. now rewrite N.add_succ_r.
Qed.
