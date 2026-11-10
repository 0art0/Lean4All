(* Distributed under the terms of the MIT license. *)
(** Recover constructor arguments occurring directly as result indices.

    Constructor indices are scoped over the entire argument context and its
    parameters. Positions count declarations, including lets. Only a variable
    counts, possibly under root lifts: reduction of an index is deliberately
    not used. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".

(** The variable an index is, read through its root lifts (TO_REVIEW.md, 55). *)
Fixpoint up_rel_index (t : term) : option nat :=
  match t with
  | tRel n => Some n
  | tUp _ _ t => up_rel_index t
  | tUpA _ _ t => up_rel_index t
  | _ => None
  end.

Fixpoint up_rel_depth (t : term) : nat :=
  match t with
  | tUp _ _ t => S (up_rel_depth t)
  | tUpA _ _ t => S (up_rel_depth t)
  | _ => 0
  end.

Fixpoint peel_ups (m : nat) (t : term) : term :=
  match m, t with
  | S m, tUp _ _ t => peel_ups m t
  | S m, tUpA _ _ t => peel_ups m t
  | _, _ => t
  end.

Lemma up_rel_index_spec k t : up_rel_index t = Some k <-> up_rel k t.
Proof.
  split.
  - induction t; cbn; try discriminate.
    + intros [= ->]. constructor.
    + intros h. constructor. auto.
    + intros h. apply up_rel_upA. auto.
  - induction 1; cbn; [reflexivity|assumption|assumption].
Qed.

Fixpoint constructor_index_position (k : nat) (indices : list term) : option nat :=
  match indices with
  | [] => None
  | t :: indices =>
    if match up_rel_index t with Some n => Nat.eqb k n | None => false end then Some 0
    else option_map S (constructor_index_position k indices)
  end.

Lemma constructor_index_position_sound k indices j :
  constructor_index_position k indices = Some j ->
  exists t, nth_error indices j = Some t /\ up_rel k t.
Proof.
  induction indices as [|t indices ih] in j |- *; cbn; [discriminate|].
  destruct (up_rel_index t) as [n|] eqn:hu; [destruct (Nat.eqb k n) eqn:equal|].
  - move/Nat.eqb_eq: equal => ek. subst n. intros [= <-]. exists t. split; [reflexivity|].
    now apply up_rel_index_spec.
  - destruct (constructor_index_position k indices); cbn; intros found;
      try discriminate. injection found as <-. cbn. now apply ih.
  - destruct (constructor_index_position k indices); cbn; intros found;
      try discriminate. injection found as <-. cbn. now apply ih.
Qed.

Lemma constructor_index_position_complete k indices :
  Exists (up_rel k) indices -> exists j, constructor_index_position k indices = Some j.
Proof.
  induction 1 as [t indices present|t indices _ ih]; cbn.
  - apply up_rel_index_spec in present. rw present Nat.eqb_refl. eauto.
  - destruct (match up_rel_index t with Some n => Nat.eqb k n | None => false end).
    + exists 0. reflexivity.
    + destruct ih as [j ->]. exists (S j). reflexivity.
Qed.

(** The value at the selected index, with the index's root lifts peeled. *)
Definition recover_constructor_index_argument k indices values : option term :=
  match constructor_index_position k indices with
  | Some j =>
    match nth_error indices j with
    | Some t => option_map (peel_ups (up_rel_depth t)) (nth_error values j)
    | None => None
    end
  | None => None
  end.

Lemma peel_up_rel_subst k t values arg :
  nth_error values k = Some arg -> up_rel k t ->
  peel_ups (up_rel_depth t) (subst0 values t) = arg.
Proof.
  intros selected. induction 1 as [|s s' t _ ih|T s' t _ ih]; cbn [up_rel_depth peel_ups].
  - erewrite subst_rel_eq; [|exact selected|reflexivity]. now rw lift0_id.
  - cbn. exact ih.
  - cbn. exact ih.
Qed.

(** Applying the index substitution and then reading the selected index
    recovers the original argument. No typing or conversion premise is needed. *)
Lemma recover_constructor_index_argument_subst k indices values arg :
  nth_error values k = Some arg ->
  constructor_index_position k indices <> None ->
  recover_constructor_index_argument k indices (map (subst0 values) indices) = Some arg.
Proof.
  intros selected present.
  unfold recover_constructor_index_argument.
  destruct (constructor_index_position k indices) as [j|] eqn:found;
    [|contradiction].
  destruct (constructor_index_position_sound _ _ _ found) as [t [at_j rel]].
  rw nth_error_map at_j. cbn. f_equal. exact (peel_up_rel_subst _ _ _ _ selected rel).
Qed.

Fixpoint constructor_arguments_recoverable_from (k : nat) (args : context)
    (indices : list term) : bool :=
  match args with
  | [] => true
  | d :: args =>
    (match d.(decl_body) with
     | Some _ => true
     | None => match d.(decl_name).(binder_relevance) with
       | Irrelevant => true
       | Relevant => match constructor_index_position k indices with Some _ => true | None => false end
       end
     end) && constructor_arguments_recoverable_from (S k) args indices
  end.

Definition constructor_arguments_recoverable (cd : constructor_body) : bool :=
  constructor_arguments_recoverable_from 0 cd.(cstr_args) cd.(cstr_indices).

(** Every accepted data field has a concrete index position witnessing its
    recovery. Parameters cannot supply a witness for a constructor field. *)
Lemma constructor_arguments_recoverable_field k args indices n d :
  constructor_arguments_recoverable_from k args indices = true ->
  nth_error args n = Some d -> d.(decl_body) = None ->
  d.(decl_name).(binder_relevance) = Relevant ->
  Exists (up_rel (k + n)) indices.
Proof.
  induction args as [|a args ih] in k, n |- *; cbn.
  { intros _ absent. destruct n; discriminate absent. }
  move/andP => [head tail].
  destruct n as [|n]; cbn.
  - intros selected body nonproof. injection selected as <-.
    rw body nonproof in head. cbn in head.
    destruct (constructor_index_position k indices) as [j|] eqn:found;
      [|discriminate head].
    destruct (constructor_index_position_sound _ _ _ found) as [t [at_j rel]].
    rw Nat.add_0_r. apply Exists_exists. exists t. split; [exact (nth_error_In _ _ at_j)|exact rel].
  - intros selected body nonproof.
    pose proof (ih (S k) n tail selected body nonproof) as found.
    now replace (k + S n) with (S k + n) by lia.
Qed.

Lemma constructor_arguments_recoverable_complete k args indices :
  (forall n d, nth_error args n = Some d -> d.(decl_body) = None ->
    d.(decl_name).(binder_relevance) = Relevant -> Exists (up_rel (k + n)) indices) ->
  constructor_arguments_recoverable_from k args indices = true.
Proof.
  induction args as [|[na [b|] A s] args ih] in k |- *; intro covered; cbn;
    [reflexivity| |].
  - apply ih. intros n d selected body nonproof.
    replace (S k + n) with (k + S n) by lia.
    exact (covered (S n) d selected body nonproof).
  - apply andb_true_iff. split.
    + destruct na as [name [|]]; cbn; [|reflexivity].
      destruct (constructor_index_position_complete k indices) as [j found].
      { replace k with (k + 0) by lia.
        exact (covered 0 (vass (mkBindAnn name Relevant) s A) eq_refl eq_refl eq_refl). }
      now rw found.
    + apply ih. intros n d selected body nonproof.
      replace (S k + n) with (k + S n) by lia.
      exact (covered (S n) d selected body nonproof).
Qed.

Lemma constructor_arguments_recoverable_spec cd :
  constructor_arguments_recoverable cd = true <-> constructor_indices_cover cd.
Proof.
  split.
  - intros recoverable k d selected body nonproof.
    exact (constructor_arguments_recoverable_field 0 _ _ k d
      recoverable selected body nonproof).
  - intro covered. apply constructor_arguments_recoverable_complete.
    intros n d selected body nonproof. cbn.
    exact (covered n d selected body nonproof).
Qed.

Definition constructor_indices_cover_dec cd :
  {constructor_indices_cover cd} + {~ constructor_indices_cover cd}.
Proof.
  destruct (constructor_arguments_recoverable cd) eqn:covered.
  - left. now apply constructor_arguments_recoverable_spec.
  - right. intro h. apply constructor_arguments_recoverable_spec in h. congruence.
Defined.
