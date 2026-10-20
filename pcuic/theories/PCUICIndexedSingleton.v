(* Distributed under the terms of the MIT license. *)
(** Recover constructor arguments occurring directly as result indices.

    Constructor indices are scoped over the entire argument context and its
    parameters. Positions count declarations, including lets. Only a direct
    variable counts: reduction of an index is deliberately not used. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".

Fixpoint constructor_index_position (k : nat) (indices : list term) : option nat :=
  match indices with
  | [] => None
  | t :: indices =>
    if match t with tRel n => Nat.eqb k n | _ => false end then Some 0
    else option_map S (constructor_index_position k indices)
  end.

Lemma constructor_index_position_sound k indices j :
  constructor_index_position k indices = Some j ->
  nth_error indices j = Some (tRel k).
Proof.
  induction indices as [|t indices ih] in j |- *; cbn; [discriminate|].
  destruct t; cbn; try (destruct (constructor_index_position k indices);
    cbn; intros found; try discriminate; injection found as <-; cbn; now apply ih).
  destruct (Nat.eqb k n) eqn:equal.
  - move/Nat.eqb_eq: equal => ->. intros found. injection found as <-. reflexivity.
  - destruct (constructor_index_position k indices); cbn; intros found;
      try discriminate. injection found as <-. cbn. now apply ih.
Qed.

Lemma constructor_index_position_complete k indices :
  In (tRel k) indices -> exists j, constructor_index_position k indices = Some j.
Proof.
  induction indices as [|t indices ih]; cbn; [contradiction|].
  intros [equal|present].
  - subst t. rw Nat.eqb_refl. eauto.
  - destruct (match t with tRel n => Nat.eqb k n | _ => false end).
    + exists 0. reflexivity.
    + destruct (ih present) as [j ->]. exists (S j). reflexivity.
Qed.

Definition recover_constructor_index_argument k indices values : option term :=
  match constructor_index_position k indices with
  | Some j => nth_error values j
  | None => None
  end.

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
  rw nth_error_map (constructor_index_position_sound _ _ _ found).
  change (Some (subst0 values (tRel k)) = Some arg).
  erewrite subst_rel_eq; [|exact selected|reflexivity].
  now rw lift0_id.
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
  exists j, nth_error indices j = Some (tRel (k + n)).
Proof.
  induction args as [|a args ih] in k, n |- *; cbn.
  { intros _ absent. destruct n; discriminate absent. }
  move/andP => [head tail].
  destruct n as [|n]; cbn.
  - intros selected body nonproof. injection selected as <-.
    rw body nonproof in head. cbn in head.
    destruct (constructor_index_position k indices) as [j|] eqn:found;
      [|discriminate head].
    exists j. rw Nat.add_0_r. exact (constructor_index_position_sound _ _ _ found).
  - intros selected body nonproof.
    destruct (ih (S k) n tail selected body nonproof) as [j found].
    exists j. now replace (k + S n) with (S k + n) by lia.
Qed.

Corollary recover_constructor_data_argument k args indices n d values arg :
  constructor_arguments_recoverable_from k args indices = true ->
  nth_error args n = Some d -> d.(decl_body) = None ->
  d.(decl_name).(binder_relevance) = Relevant ->
  nth_error values (k + n) = Some arg ->
  recover_constructor_index_argument (k + n) indices
    (map (subst0 values) indices) = Some arg.
Proof.
  intros recoverable selected body nonproof value.
  apply recover_constructor_index_argument_subst; [exact value|].
  destruct (constructor_arguments_recoverable_field _ _ _ _ _
    recoverable selected body nonproof) as [j found].
  destruct (constructor_index_position_complete (k + n) indices
    (nth_error_In _ _ found)) as [p present].
  rw present. discriminate.
Qed.

Lemma constructor_arguments_recoverable_no_indices k args :
  constructor_arguments_recoverable_from k args [] =
  forallb (fun d => match d.(decl_body) with
    | Some _ => true | None => match d.(decl_name).(binder_relevance) with
      | Irrelevant => true | Relevant => false end end) args.
Proof.
  induction args as [|[na [b|] A s] args ih] in k |- *; cbn;
    try reflexivity.
  - exact (ih (S k)).
  - destruct na as [name [|]]; cbn; [reflexivity|exact (ih (S k))].
Qed.

Lemma constructor_proof_arguments_recoverable k args indices :
  forallb (fun d => match d.(decl_body) with
    | Some _ => true | None => match d.(decl_name).(binder_relevance) with
      | Irrelevant => true | Relevant => false end end) args = true ->
  constructor_arguments_recoverable_from k args indices = true.
Proof.
  induction args as [|[na [b|] A s] args ih] in k |- *; cbn; [reflexivity| |].
  - exact (ih (S k)).
  - destruct na as [name [|]]; cbn; [discriminate|exact (ih (S k))].
Qed.

Lemma constructor_arguments_recoverable_complete k args indices :
  (forall n d, nth_error args n = Some d -> d.(decl_body) = None ->
    d.(decl_name).(binder_relevance) = Relevant -> In (tRel (k + n)) indices) ->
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
    destruct (constructor_arguments_recoverable_field 0 _ _ k d
      recoverable selected body nonproof) as [j found].
    exact (nth_error_In _ _ found).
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
