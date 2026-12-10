(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.

(** * What the Mutual layer asks of positivity

    The Mutual model is generic in the positivity criterion [pc].  It
    reads the constructors of an accepted block through the comparison
    criterion of PCUIC, so it asks that every constructor of a block that
    the criterion accepts be positive in the comparison sense.  The
    production criterion satisfies it ([Instance/PositivityInst.v]). *)
Class PositivityShape {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} : Type := {
  psh_ctor : forall Σ kn md i body j cd,
    on_inductive (lift_typing typing) Σ kn md ->
    nth_error md.(ind_bodies) i = Some body ->
    nth_error body.(ind_ctors) j = Some cd ->
    comparison_positive_constructor (convSpec0 typing) Σ kn md i [] cd.(cstr_type) }.
