(* Distributed under the terms of the MIT license. *)
(** Equality decisions for executable syntax checks.

    Derived equality decisions can inspect opaque component equality proofs
    when building their result for names, lists, or pairs. The reflected
    Boolean comparison exposes the decision's constructor without inspecting
    those proofs. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICReflect.

Definition computable_eq_dec {A : Type} {r : ReflectEq A} (x y : A) :
    {x = y} + {x <> y} :=
  @Classes.eq_dec A (@ReflectEq_EqDec A r) x y.
