(* Distributed under the terms of the MIT license. *)
(** * Positivity transport through saturated inductive values.

    Actual annotation recovery preserves computational structure at sufficient
    fuel; its positivity theorem is proved in [TemplateRecoveryInstantiation].
    This file retains the more general replacement statement for arbitrary
    argument lists and exports the remaining reduction obligations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SafeChecker Require Import PCUICRecursiveSubstitution.
From MetaRocq.SafeChecker Require Export PCUICPositivityOpenStatements.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** REDUCTION. A saturated inductive value may be replaced by the same
    inductive at other arguments, when neither list mentions the block. No
    positivity step looks inside an inductive node: it is never a redex and
    its arguments are never moved, so the two values reduce alike wherever
    they are substituted. Proving it needs a simulation in which the
    substituted node is opaque, rather than the skeleton simulation, since
    the arguments may differ in computational structure (recovery can
    eta-expand them). *)
Definition SaturatedValueReplacementStatement {cf : checker_flags} (Σ : global_env_ext) :=
  forall kn md i ind args args',
    forallb (no_ind_occ kn) args -> forallb (no_ind_occ kn) args' -> #|args| = #|args'| ->
    positive_value_replacement Σ kn md i
      (tInd ind (abstract_ind_instance md) args)
      (tInd ind (abstract_ind_instance md) args').
