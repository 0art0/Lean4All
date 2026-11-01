(* Keep order-case predicates in Prop instead of transporting proofs along
   equalities between types, as the generic Type-valued wrapper does. *)
From Stdlib Require Import PArith.BinPos.
From MetaRocq.Utils Require Export MRNatural.

Definition positive_max_case_strong (n m : positive) (P : positive -> Prop)
  (left : (m <= n)%positive -> P n)
  (right : (n <= m)%positive -> P m) : P (Pos.max n m).
Proof.
  destruct (Pos.max_spec n m) as [[order equal] | [order equal]].
  - rewrite equal. exact (right (Pos.lt_le_incl n m order)).
  - rewrite equal. exact (left order).
Defined.

(* Unlike declaration replacements, this pair is used only at applications
   with a Prop-valued predicate. The quoters check the resulting proof's type. *)
Register Pos.max_case_strong as metarocq.quotation.positive_max_case.source.
Register positive_max_case_strong as metarocq.quotation.positive_max_case.target.
