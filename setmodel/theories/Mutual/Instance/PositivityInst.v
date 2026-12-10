(* Distributed under the terms of the MIT license. *)
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPositivityDefault PCUICNestedPositivity.
From MetaRocq.SetModel Require PositivityShape.

(** The production positivity criterion [pcuic_positivity_criterion] has
    the shape the Mutual layer asks of positivity
    ([PositivityShape.PositivityShape]): the constructors of a block it
    accepts are positive for the comparison criterion. *)
#[global] Instance pcuic_positivity_shape {cf : checker_flags} {gc : GuardChecker} :
  @PositivityShape.PositivityShape cf gc pcuic_positivity_criterion :=
  {| PositivityShape.psh_ctor := comparison_positivity_constructor |}.

From MetaRocq.PCUIC Require PCUICWeakeningEnvTyp.

(** Its weakening law ([PositivityStable]), needed by [wf]. *)
#[global] Existing Instance PCUICWeakeningEnvTyp.comparison_positivity_stable.
