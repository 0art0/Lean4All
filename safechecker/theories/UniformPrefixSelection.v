(* Distributed under the terms of the MIT license. *)
(** Finite, descending selection of a declaration's recursive parameter count.
    The numeric bound is the declared parameter count, not evaluation fuel.
    An undefined source check remains undefined; it is never treated as false.
    This module does not assume source checking terminates. *)
From MetaRocq.Utils Require Import utils.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Lemma uniform_bind_observation {A B} (a : partial A) (f : A -> partial B) result :
  p_bind a f ↦ result -> exists first, a ↦ first /\ f first ↦ result.
Proof.
  destruct a as [domain value]. cbn. intros [completed observed].
  exists (value (ex_proj1 completed)). split.
  - split; [exact (ex_proj1 completed) |].
    intro other. exact (unique_value (guarded domain value) other (ex_proj1 completed)).
  - apply (proj2 (hasdef_equiv _ _ (ex_proj2 completed))). exact (observed completed).
Qed.

Lemma uniform_return_observation {A} (a result : A) :
  p_ret a ↦ result -> a = result.
Proof. intros [completed observed]. exact (observed completed). Qed.

Section Selection.
  Context (check : nat -> partial bool).

  Fixpoint uniform_prefix_select upper : partial (option nat) :=
    p_bind (check upper) (fun accepted =>
      if accepted then p_ret (Some upper)
      else match upper with
      | 0 => p_ret None
      | S previous => uniform_prefix_select previous
      end).

  Definition uniform_prefix_observations upper result :=
    match result with
    | Some n => n <= upper /\ check n ↦ true /\
        forall m, n < m <= upper -> check m ↦ false
    | None => forall m, m <= upper -> check m ↦ false
    end.

  Theorem uniform_prefix_select_observations upper result :
    uniform_prefix_select upper ↦ result -> uniform_prefix_observations upper result.
  Proof.
    revert result. induction upper as [|upper ih]; intros result execution;
      cbn [uniform_prefix_select] in execution;
      destruct (uniform_bind_observation _ _ _ execution) as [accepted [checked rest]];
      destruct accepted.
    - apply uniform_return_observation in rest. subst result. split; [lia |].
      split; [exact checked | intros m impossible; lia].
    - apply uniform_return_observation in rest. subst result.
      intros m bounded. assert (m = 0) by lia. now subst m.
    - apply uniform_return_observation in rest. subst result. split; [lia |].
      split; [exact checked | intros m impossible; lia].
    - specialize (ih _ rest). destruct result as [n|]; cbn [uniform_prefix_observations] in *.
      + destruct ih as [bounded [found maximal]]. split; [lia |].
        split; [exact found |]. intros m range.
        destruct (Nat.eq_dec m (S upper)) as [eq|neq].
        * now subst m.
        * apply maximal; lia.
      + intros m bounded. destruct (Nat.eq_dec m (S upper)) as [eq|neq].
        * now subst m.
        * apply ih; lia.
  Qed.

  (** Both truth values are certified. A false result must refute the source
      certificate, rather than mean merely that a preferred traversal failed. *)
  Theorem uniform_prefix_select_maximal (certificate : nat -> Type) upper n
      (accepts : forall m, m <= upper -> check m ↦ true -> ∥ certificate m ∥)
      (rejects : forall m, m <= upper -> check m ↦ false -> certificate m -> False) :
    uniform_prefix_select upper ↦ Some n ->
    n <= upper /\ ∥ certificate n ∥ /\
      forall m, m <= upper -> certificate m -> m <= n.
  Proof.
    intro execution. destruct (uniform_prefix_select_observations _ _ execution)
      as [bounded [found maximal]]. split; [exact bounded |].
    split; [now apply accepts |]. intros m mb cert.
    destruct (Nat.le_gt_cases m n); [assumption |].
    exfalso. eapply (rejects m); [exact mb | apply maximal; lia | exact cert].
  Qed.

  Theorem uniform_prefix_select_rejection (certificate : nat -> Type) upper
      (rejects : forall m, m <= upper -> check m ↦ false -> certificate m -> False) :
    uniform_prefix_select upper ↦ None ->
    forall m, m <= upper -> certificate m -> False.
  Proof.
    intros execution m bounded cert.
    pose proof (uniform_prefix_select_observations _ _ execution) as rejected.
    eapply (rejects m); [exact bounded | now apply rejected | exact cert].
  Qed.
End Selection.

(** Restricting an existing increasing search to a certified upper bound
    preserves successful executions, including with partial source checks.
    This does not assert that using the upper bound alone is equivalent. *)
Section BoundedOpeningSearch.
  Context (check : nat -> partial bool).

  Fixpoint uniform_prefix_any (candidates : list nat) : partial bool :=
    match candidates with
    | [] => p_ret false
    | n :: rest => p_bind (check n) (fun accepted =>
        if accepted then p_ret true else uniform_prefix_any rest)
    end.

  Lemma uniform_prefix_any_no_success candidates
      (rejected : forall n, In n candidates -> check n ↦ true -> False) :
    uniform_prefix_any candidates ↦ true -> False.
  Proof.
    induction candidates as [|n rest ih]; intro execution.
    - apply uniform_return_observation in execution. discriminate.
    - cbn [uniform_prefix_any] in execution.
      destruct (uniform_bind_observation _ _ _ execution) as [accepted [checked remaining]].
      destruct accepted.
      + eapply (rejected n); [now left | exact checked].
      + apply ih; [intros m member; apply rejected; now right | exact remaining].
  Qed.

  Theorem uniform_prefix_any_append candidates later :
    uniform_prefix_any candidates ↦ true -> uniform_prefix_any (candidates ++ later) ↦ true.
  Proof.
    induction candidates as [|n rest ih]; intro execution.
    - apply uniform_return_observation in execution. discriminate.
    - cbn [uniform_prefix_any] in execution.
      destruct (uniform_bind_observation _ _ _ execution) as [accepted [checked remaining]].
      cbn [app uniform_prefix_any]. eapply hasdef_bind; [exact checked |].
      destruct accepted; [apply hasdef_ret | now apply ih].
  Qed.

  Theorem uniform_prefix_any_cap candidates later
      (above_maximum : forall n, In n later -> check n ↦ true -> False) :
    uniform_prefix_any (candidates ++ later) ↦ true <-> uniform_prefix_any candidates ↦ true.
  Proof.
    split; [|apply uniform_prefix_any_append].
    induction candidates as [|n rest ih]; intro execution.
    - cbn [app] in execution. exfalso.
      eapply uniform_prefix_any_no_success; [exact above_maximum | exact execution].
    - cbn [app uniform_prefix_any] in execution.
      destruct (uniform_bind_observation _ _ _ execution) as [accepted [checked remaining]].
      cbn [uniform_prefix_any]. eapply hasdef_bind; [exact checked |].
      destruct accepted; [apply hasdef_ret | now apply ih].
  Qed.

  Corollary uniform_prefix_any_cap_sequence start kept extra
      (maximum : forall n, check n ↦ true -> n < start + kept) :
    uniform_prefix_any (seq start (kept + extra)) ↦ true <->
    uniform_prefix_any (seq start kept) ↦ true.
  Proof.
    rw seq_app. apply uniform_prefix_any_cap. intros n member checked.
    apply in_seq in member. specialize (maximum n checked). lia.
  Qed.
End BoundedOpeningSearch.
