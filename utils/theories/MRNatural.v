(* Prop-only induction on binary naturals. Stdlib's N.peano_ind and
   N.bi_induction apply the Type-valued N.peano_rect to a Prop motive. *)
From Stdlib Require Import NArith.BinNat Classes.Morphisms.
From MetaRocq.Utils Require Export MRWellFounded.

Definition natural_peano_ind (P : N -> Prop) (base : P N0)
  (step : forall n, P n -> P (N.succ n)) (n : N) : P n :=
  match n as m return P m with
  | N0 => base
  | Npos p => positive_peano_ind (fun q => P (Npos q)) (step N0 base)
      (fun q h => step (Npos q) h) p
  end.

Definition natural_bi_induction (P : N -> Prop)
  (_ : Proper (eq ==> iff) P) (base : P N0)
  (step : forall n, P n <-> P (N.succ n)) : forall n, P n :=
  natural_peano_ind P base (fun n h => proj1 (step n) h).

Register N.peano_ind as metarocq.quotation.natural_induction.source.
Register natural_peano_ind as metarocq.quotation.natural_induction.target.
Register N.bi_induction as metarocq.quotation.natural_bi_induction.source.
Register natural_bi_induction as metarocq.quotation.natural_bi_induction.target.

Definition natural_strong_right_induction (P : N -> Prop) (z : N)
  (step : forall n, (z <= n)%N ->
    (forall m, (z <= m)%N -> (m < n)%N -> P m) -> P n)
  : forall n, (z <= n)%N -> P n.
Proof.
  refine (@well_founded_ind_prop N _ (fun n => (z <= n)%N -> P n) _ (N.lt_wf z)).
  intros n ih lower. apply step; [exact lower|].
  intros m bound smaller. exact (ih m (conj bound smaller) bound).
Defined.
Register N.strong_right_induction as metarocq.quotation.natural_strong_induction.source.
Register natural_strong_right_induction as metarocq.quotation.natural_strong_induction.target.
