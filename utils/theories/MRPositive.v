(* Prop-only specialization of Pos.peano_rect from Rocq's Stdlib/PArith/BinPos.v
   (the Rocq Development Team, LGPL-2.1). Keep the induction motive in Prop;
   Pos.peano_ind instead supplies it to a Type-valued recursor. *)
From Stdlib Require Import PArith.BinPos.

Fixpoint positive_peano_ind (P : positive -> Prop) (base : P xH)
  (next : forall p, P p -> P (Pos.succ p)) (p : positive) {struct p} : P p :=
  let twice := positive_peano_ind (fun q => P (xO q)) (next xH base)
    (fun q h => next _ (next _ h)) in
  match p as q return P q with
  | xI q => next _ (twice q)
  | xO q => twice q
  | xH => base
  end.

(* The quoters may use this checked proof for references from external
   arithmetic proofs as well. The original declared type is preserved. *)
Register Pos.peano_ind as metarocq.quotation.positive_induction.source.
Register positive_peano_ind as metarocq.quotation.positive_induction.target.
