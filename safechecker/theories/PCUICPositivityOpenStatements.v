(* Distributed under the terms of the MIT license. *)
(** Positivity side condition for local definition bodies. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityReduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICPositivityPreservation.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Assumption types may mention the recursive block. Only bodies that the
    evaluator can unfold must be free of it. *)
Definition context_bodies_absent (kn : kername) (Γ : context) :=
  forall n d b, nth_error Γ n = Some d -> d.(decl_body) = Some b -> no_ind_occ kn b.
