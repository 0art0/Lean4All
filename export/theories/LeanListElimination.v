(* Distributed under the terms of the MIT license. *)
(** Syntactic invariants of the optional List.rec lowering. These results
    concern the selected rule, before closing a mutual block. *)
From Stdlib Require Import List NArith Bool Lia.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanQuotient LeanTranslate.
Import ListNotations.

Local Lemma exact_rels indices args :
  forallb2 is_rel indices args = true -> args = map rel indices.
Proof.
  revert args. induction indices as [|i rest IH]; intros [|t args]; try discriminate.
  - reflexivity.
  - cbn [forallb2]. rewrite andb_true_iff. intros [head tail].
    destruct t; try discriminate. apply Nat.eqb_eq in head. subst.
    now rewrite (IH _ tail).
Qed.

(** The two new binders are head and tail. The prior major is skipped,
    every fixed argument is passed in order and the actual major is tail. *)
Lemma list_tail_call_arguments self own prefix call :
  list_tail_call self own prefix call = true ->
  exists u, Instance.eqb u own = true /\
    deapp call = (tConst self u, vars prefix (prefix + 3) ++ [rel 0]).
Proof.
  unfold list_tail_call.
  destruct (deapp call) as [hd args]. destruct hd; try discriminate.
  rewrite !andb_true_iff. intros [[[name universe] _] arguments].
  unfold Kername.eqb in name. destruct Kername.compare eqn:cmp; try discriminate.
  apply Kername.compare_eq in cmp. unfold Kername.eq in cmp. subst.
  apply exact_rels in arguments. rewrite arguments, map_app, map_map.
  eexists. split; [exact universe|].
  unfold vars, list_init. replace (prefix + 3 - 1) with (prefix + 2) by lia.
  reflexivity.
Qed.

(** There is no recursive call to the old list auxiliary in the generated
    arguments, including the callback and its binder types. *)
Lemma list_rec_plan_self_free self own ds result branches elem ty s args :
  list_rec_plan self own ds result branches elem ty = Some (s, args) ->
  forall arg, In arg args -> nested_occurs self arg = false.
Proof.
  unfold list_rec_plan.
  repeat match goal with
  | |- context [match ?x with _ => _ end] =>
    lazymatch x with
    | existsb _ _ => fail
    | _ => destruct x eqn:?; try discriminate
    end
  end.
  destruct (existsb _ _) eqn:free; try discriminate.
  intros plan arg. inversion plan; subst. intro present.
  destruct (nested_occurs self arg) eqn:bad; [|reflexivity].
  exfalso. apply Bool.not_true_iff_false in free. apply free.
  apply existsb_exists. now exists arg.
Qed.
