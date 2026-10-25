(** * The arities of the quotient constants

    The set model reads Lean's quotients genuinely: [Quot α r] is the set of
    the classes of [α] for the equivalence [r] generates, [Quot.mk α r a]
    the class of [a], [Quot.lift α r β f h q] the value of [f] on the class
    [q] and [Quot.ind] a proof.  Each quotient constant denotes an
    abstraction over the first binders of its schema ([quot_type]), as many
    as [quot_arity] below; [ModelSound.quot_val] is that value and
    [ModelGlobal.const_val] reads it.  [Quot.sound] holds in this
    interpretation ([ModelAxioms]). *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.

(** The number of binders the value of a quotient constant abstracts. *)
Definition quot_arity (k : quot_kind) : nat :=
  match k with QuotType => 2 | QuotMk => 3 | QuotLift => 6 | QuotInd => 5 end.
