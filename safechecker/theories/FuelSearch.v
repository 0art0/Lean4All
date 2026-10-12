(* Distributed under the terms of the MIT license. *)
(** Unbounded search for a successful certified, fuel-bounded computation. *)
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SafeChecker Require Import PartialFixpoint.
From Stdlib Require Import ssreflect ssrbool Lia.
Arguments existT [A]%_type_scope P%_function_scope x _.
Set Default Goal Selector "!".

Section Search.
Context {A : Type} (run : nat -> option A).

Definition search_step (n : nat) : orec nat (fun _ => A) A :=
  match run n with
  | Some result => o_ret result
  | None => o_rec (S n) o_ret
  end.

Definition search_fuel : partial A := computational_pfix search_step 0.

Fixpoint search_reach (n k : nat) : nat :=
  match k with
  | 0 => n
  | S k => search_reach (S n) k
  end.

Lemma search_reach_ge k : forall n, n + k <= search_reach n k.
Proof.
  induction k as [|k ih]; intro n; cbn; [lia|].
  specialize (ih (S n)). lia.
Qed.

(** An earlier successful run may return a different certificate. Neither
    monotonicity nor equality of successful results is needed for search. *)
Lemma search_graph_reach k : forall n,
  (exists result, run (search_reach n k) = Some result) ->
  exists result, graph search_step n result.
Proof.
  induction k as [|k ih]; intros n [result found].
  - exists result. unfold graph, search_step. cbn in found. rw found. constructor.
  - unfold search_step. destruct (run n) as [early|] eqn:tested.
    + exists early. unfold graph, search_step. rw tested. constructor.
    + cbn in found.
      destruct (ih (S n) (ex_intro _ result found)) as [answer recursive].
      exists answer. unfold graph, search_step. rw tested.
      refine (rec_graph search_step (S n) o_ret answer answer recursive _).
      constructor.
Qed.

Theorem search_fuel_defined :
  (exists bound, forall fuel, bound <= fuel -> exists result, run fuel = Some result) ->
  defined search_fuel.
Proof.
  intros [bound eventual]. unfold search_fuel, computational_pfix. cbn.
  apply (search_graph_reach bound 0). apply eventual.
  pose proof (search_reach_ge bound 0). lia.
Qed.

Lemma search_reach_add k : forall n, search_reach n k = n + k.
Proof. induction k as [|k ih]; intro n; cbn; [lia|rw ih; lia]. Qed.

Theorem search_fuel_defined_at fuel result :
  run fuel = Some result -> defined search_fuel.
Proof.
  intro found. unfold search_fuel, computational_pfix. cbn.
  apply (search_graph_reach fuel 0). rw search_reach_add. cbn.
  now exists result.
Qed.

Lemma search_step_funind :
  funind search_step (fun _ => True)
    (fun _ result => exists fuel, run fuel = Some result).
Proof.
  intros n _. unfold search_step. destruct (run n) as [result|] eqn:found.
  - exists n. exact found.
  - split; [exact Logic.I|]. intros result ih. exact ih.
Qed.

Theorem search_fuel_run (h : defined search_fuel) :
  exists fuel, run fuel = Some (value search_fuel h).
Proof.
  refine (funind_graph search_step _ _ 0 _ search_step_funind Logic.I _).
  exact (computational_pfix_graph search_step 0 h).
Qed.

Theorem search_fuel_sound (P : A -> Prop)
    (sound : forall fuel result, run fuel = Some result -> P result)
    (h : defined search_fuel) : P (value search_fuel h).
Proof. destruct (search_fuel_run h) as [fuel found]. now apply (sound fuel). Qed.
End Search.
