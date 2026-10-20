(* Distributed under the terms of the MIT license. *)
(** The shape of a telescope: which declarations are definitions.

    Positivity reduces, so it is not preserved when a definition's value
    changes freely, even to another value with no recursive occurrence:
    [x I] is positive under [x := fun X => X] and not under
    [x := fun X => X -> False]. Reannotating a parameter telescope is therefore
    a transport across equal skeletons ([PCUICPositivityAnnotations]); these
    facts about its shape are what that transport uses. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICLiftSubst PCUICClosed.
From MetaRocq.SafeChecker Require Import PCUICConstructorType.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Keep the positions of assumptions and local definitions. Their types,
    values, names and sort annotations may change. *)
Definition same_context_definition_shape :=
  All2 (fun d d' : context_decl =>
    isSome d.(decl_body) = isSome d'.(decl_body)).

Lemma same_context_definition_shape_variables Γ Γ' k
    (shape : same_context_definition_shape Γ Γ') :
  to_extended_list_k Γ k = to_extended_list_k Γ' k.
Proof.
  unfold to_extended_list_k.
  generalize (@nil term). induction shape as [|d d' Γ Γ' bodies tail ih] in k |- *;
    intros acc; cbn; [reflexivity|].
  destruct d as [na [b|] A s], d' as [na' [b'|] A' s'];
    cbn in bodies; try discriminate; cbn; now rw ih.
Qed.
