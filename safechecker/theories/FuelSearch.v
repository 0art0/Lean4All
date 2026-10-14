(* Distributed under the terms of the MIT license. *)
(** Unbounded search for a successful certified, fuel-bounded computation. *)
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SafeChecker Require Import PartialFixpoint.
From Stdlib Require Import ssreflect ssrbool Lia.
Arguments existT [A]%_type_scope P%_function_scope x _.
Set Default Goal Selector "!".

Section SearchPolicy.
Context {A : Type} (next : nat -> nat) (run : nat -> option A).

Definition search_step_with (n : nat) : orec nat (fun _ => A) A :=
  match run n with
  | Some result => o_ret result
  | None => o_rec (next n) o_ret
  end.

Definition search_fuel_with : partial A := computational_pfix search_step_with 0.

Fixpoint search_reach (n k : nat) : nat :=
  match k with
  | 0 => n
  | S k => search_reach (next n) k
  end.

Lemma search_reach_ge (grows : forall n, n < next n) k : forall n, n + k <= search_reach n k.
Proof.
  induction k as [|k ih]; intro n; cbn; [lia|].
  specialize (ih (next n)). specialize (grows n). lia.
Qed.

(** An earlier successful run may return a different certificate. Neither
    monotonicity nor equality of successful results is needed for search. *)
Lemma search_graph_reach k : forall n,
  (exists result, run (search_reach n k) = Some result) ->
  exists result, graph search_step_with n result.
Proof.
  induction k as [|k ih]; intros n [result found].
  - exists result. unfold graph, search_step_with. cbn in found. rw found. constructor.
  - unfold search_step_with. destruct (run n) as [early|] eqn:tested.
    + exists early. unfold graph, search_step_with. rw tested. constructor.
    + cbn in found.
      destruct (ih (next n) (ex_intro _ result found)) as [answer recursive].
      exists answer. unfold graph, search_step_with. rw tested.
      refine (rec_graph search_step_with (next n) o_ret answer answer recursive _).
      constructor.
Qed.

Theorem search_fuel_with_defined (grows : forall n, n < next n) :
  (exists bound, forall fuel, bound <= fuel -> exists result, run fuel = Some result) ->
  defined search_fuel_with.
Proof.
  intros [bound eventual]. unfold search_fuel_with, computational_pfix. cbn.
  apply (search_graph_reach bound 0). apply eventual.
  pose proof (search_reach_ge grows bound 0). lia.
Qed.

Lemma search_step_with_funind :
  funind search_step_with (fun _ => True)
    (fun _ result => exists fuel, run fuel = Some result).
Proof.
  intros n _. unfold search_step_with. destruct (run n) as [result|] eqn:found.
  - exists n. exact found.
  - split; [exact Logic.I|]. intros result ih. exact ih.
Qed.

Theorem search_fuel_with_run (h : defined search_fuel_with) :
  exists fuel, run fuel = Some (value search_fuel_with h).
Proof.
  refine (funind_graph search_step_with _ _ 0 _ search_step_with_funind Logic.I _).
  exact (computational_pfix_graph search_step_with 0 h).
Qed.

Theorem search_fuel_with_sound (P : A -> Prop)
    (sound : forall fuel result, run fuel = Some result -> P result)
    (h : defined search_fuel_with) : P (value search_fuel_with h).
Proof. destruct (search_fuel_with_run h) as [fuel found]. now apply (sound fuel). Qed.
End SearchPolicy.

(** Linear search also finds isolated successes; a policy that skips bounds
    requires eventual success instead. *)
Section LinearSearch.
Context {A : Type} (run : nat -> option A).

Definition search_fuel : partial A := search_fuel_with S run.

Theorem search_fuel_defined :
  (exists bound, forall fuel, bound <= fuel -> exists result, run fuel = Some result) ->
  defined search_fuel.
Proof. apply search_fuel_with_defined. intro n. lia. Qed.

Lemma search_reach_add k : forall n, search_reach S n k = n + k.
Proof. induction k as [|k ih]; intro n; cbn; [lia|rw ih; lia]. Qed.

Theorem search_fuel_defined_at fuel result :
  run fuel = Some result -> defined search_fuel.
Proof.
  intro found. unfold search_fuel, search_fuel_with, computational_pfix. cbn.
  apply (search_graph_reach S run fuel 0). rw search_reach_add. cbn.
  now exists result.
Qed.

Theorem search_fuel_run (h : defined search_fuel) :
  exists fuel, run fuel = Some (value search_fuel h).
Proof. exact (search_fuel_with_run S run h). Qed.
End LinearSearch.
