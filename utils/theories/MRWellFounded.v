(* Prop-valued well-founded induction without passing a propositional motive
   to the Type- or Set-valued standard-library recursors. *)
From Stdlib Require Import ZArith.
From MetaRocq.Utils Require Export MRPositive.

Section PropInduction.
  Context {A : Type} (R : A -> A -> Prop) (P : A -> Prop).
  Variable step : forall x, (forall y, R y x -> P y) -> P x.
  Fixpoint acc_ind_prop (x : A) (a : Acc R x) {struct a} : P x :=
    match a with
    | Acc_intro _ children =>
        step x (fun y r => acc_ind_prop y (children y r))
    end.
  Definition well_founded_ind_prop (wf : well_founded R) : forall x, P x :=
    fun x => acc_ind_prop x (wf x).
End PropInduction.

Definition integer_strong_right_induction (P : Z -> Prop) (z : Z)
  (step : forall n, (z <= n)%Z ->
    (forall m, (z <= m)%Z -> (m < n)%Z -> P m) -> P n)
  : forall n, (z <= n)%Z -> P n.
Proof.
  refine (@well_founded_ind_prop Z _ (fun n => (z <= n)%Z -> P n) _ (Z.lt_wf z)).
  intros n ih lower. apply step; [exact lower|].
  intros m bound smaller. exact (ih m (conj bound smaller) bound).
Defined.

(* Preserve the public statement when quoting the external arithmetic proof. *)
Register Z.strong_right_induction as metarocq.quotation.integer_induction.source.
Register integer_strong_right_induction as metarocq.quotation.integer_induction.target.
