From MetaRocq.Utils Require Import MRClasses SemiLattice.
From Stdlib Require Import ZArith Lia RelationClasses.

Instance Zmin_comm : Commutative Z.min := Z.min_comm.
Instance Zmax_comm : Commutative Z.max := Z.max_comm.

Instance nat_min_comm : Commutative Nat.min := Nat.min_comm.
Instance nat_max_comm : Commutative Nat.max := Nat.max_comm.

Instance nat_min_assoc : Associative Nat.min := Nat.min_assoc.
Instance nat_max_assoc : Associative Nat.max := Nat.max_assoc.

Instance Zmin_assoc : Associative Z.min := Z.min_assoc.
Instance Zmax_assoc : Associative Z.max := Z.max_assoc.

Instance Zadd_assoc : Associative Z.add := Z.add_assoc.
Instance Zadd_comm : Commutative Z.add := Z.add_comm.

Instance Nadd_assoc : Associative Nat.add := Nat.add_assoc.
Instance Nadd_comm : Commutative Nat.add := Nat.add_comm.

Import CommutativeMonoid.

Instance Zadd_neutral : Neutral Z.add 0%Z.
Proof. red. intros. lia. Qed.

Instance Nadd_neutral : Neutral Nat.add 0%nat.
Proof. red. intros. lia. Qed.

Instance Zadd_comm_monoid : CommutativeMonoid 0%Z Z.add := {}.
Instance Nadd_comm_monoid : CommutativeMonoid 0%nat Nat.add := {}.

Instance Zadd_is_comm_monoid : IsCommMonoid Z :=
  { zero := 0%Z;
    one := 1%Z;
    add := Z.add }.

Instance Nadd_is_comm_monoid : IsCommMonoid nat :=
  { zero := 0%nat;
    one := 1%nat;
    add := Nat.add }.


Section ZSemiLattice.
  Import Semilattice.

  Local Lemma Zmax_add_one x : Z.max x (Z.add 1%Z x) = Z.add 1%Z x.
  Proof. apply Z.max_r. lia. Qed.

  Definition Zsemilattice : Semilattice Z Z :=
    {| eq := Logic.eq;
       eq_equiv := eq_equivalence;
       zero := 0%Z;
       add := Z.add;
       join := Z.max;
       add_distr := Z.add_assoc;
       add_congr := fun n _ _ e => f_equal (Z.add n) e;
       add_neutral := Zadd_neutral;
       join_assoc := fun x y z => eq_sym (Z.max_assoc x y z);
       join_comm := Z.max_comm;
       join_congr := fun _ _ y e => f_equal (fun x => Z.max x y) e;
       join_idem := Z.max_id;
       join_sub := Zmax_add_one;
       add_inj := fun n x y => proj1 (Z.add_cancel_l x y n);
       add_join := fun n x y => eq_sym (Z.add_max_distr_l x y n) |}.

  #[export] Instance con_Z : @Consistent Z _ _ Zsemilattice.
  Proof.
    intros u; cbn -[Z.add]. lia.
  Qed.

End ZSemiLattice.

#[export] Existing Instance Zsemilattice.


Section NatSemiLattice.
  Import Semilattice.

  Definition Natsemilattice : Semilattice nat nat :=
    {| eq := Logic.eq;
       eq_equiv := eq_equivalence;
       zero := 0;
       add := Nat.add;
       join := Nat.max;
       add_distr := Nat.add_assoc;
       add_congr := fun n _ _ e => f_equal (Nat.add n) e;
       add_neutral := Nadd_neutral;
       join_assoc := fun x y z => eq_sym (Nat.max_assoc x y z);
       join_comm := Nat.max_comm;
       join_congr := fun _ _ y e => f_equal (fun x => Nat.max x y) e;
       join_idem := Nat.max_id;
       join_sub := (fun x => Nat.max_r _ _ (Nat.le_add_l x 1));
       add_inj := fun n x y => proj1 (Nat.add_cancel_l x y n);
       add_join := fun n x y => eq_sym (Nat.add_max_distr_l x y n) |}.

  #[export] Instance con_nat : @Consistent _ _ _ Natsemilattice.
  Proof.
    intros u; cbn. lia.
  Qed.

End NatSemiLattice.

#[export] Existing Instance Natsemilattice.
