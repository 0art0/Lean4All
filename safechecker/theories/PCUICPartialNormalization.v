(* Distributed under the terms of the MIT license. *)
(** * Normalization as a partial function

    The fuel-bounded evaluator computes certificates from syntax. [FuelSearch]
    retries it with fuel [0, 1, 3, 7, ...], using [computational_pfix] from
    [rocq-partial]. Termination is needed only to prove definedness, in [Prop].
    It is erased on extraction, and the transparent accessibility prefix lets
    feasible searches compute in Rocq with opaque definedness proofs. *)
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalCertificate.
From MetaRocq.SafeChecker Require Import FuelSearch PCUICSafeConversion PCUICNormalization
  PCUICNormalizationProperties.
From Stdlib Require Import ssreflect ssrbool Lia.

(** [Partial.Util] redeclares [existT]'s implicit arguments, making the
    predicate implicit.  An [Arguments] command is a global effect on every
    file that LOADS this one, and MetaRocq applies [existT] with the predicate
    explicit, so restore its own convention here. *)
Arguments existT [A]%_type_scope P%_function_scope x _.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section PartialNormalization.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Local Abbreviation run := (run_normalization wfΣ guards).

(** ** The evaluator's answer does not depend on the fuel

    Monotonicity preserves the certificate, so two successful runs of the same
    task agree, whatever bounds they were given. *)
Lemma run_functional {q : normalization_task (cf := cf) (Σ := Σ)} {m m'}
    {r r' : normalization_output (Σ := Σ) q} :
  run m q = Some r -> run m' q = Some r' -> r = r'.
Proof.
  intros h h'. destruct wfΣ as [wfΣ'].
  pose proof (run_normalization_extends wfΣ' guards m (Nat.max m m')
    (Nat.le_max_l _ _) _ _ h).
  pose proof (run_normalization_extends wfΣ' guards m' (Nat.max m m')
    (Nat.le_max_r _ _) _ _ h').
  congruence.
Qed.

(** Doubling skips intermediate bounds, so definedness uses monotonicity
    to obtain eventual success, rather than an isolated successful run. *)
Definition normalize_search (q : normalization_task (cf := cf) (Σ := Σ)) :
    partial (normalization_output (Σ := Σ) q) :=
  search_fuel_with (fun n => S (n + n)) (fun fuel => run fuel q).

Lemma normalize_search_defined (q : normalization_task (cf := cf) (Σ := Σ))
    (n : nat) (r : normalization_output (Σ := Σ) q) :
  run n q = Some r -> defined (normalize_search q).
Proof.
  intro found. apply search_fuel_with_defined; [intro fuel; lia|].
  exists n. intros fuel ge. exists r. destruct wfΣ as [wellformed].
  exact (run_normalization_extends wellformed guards n fuel ge q r found).
Qed.

Lemma normalize_search_run (q : normalization_task (cf := cf) (Σ := Σ))
    (h : defined (normalize_search q)) :
  exists n, run n q = Some (value (normalize_search q) h).
Proof. apply search_fuel_with_run. Qed.

(** So the partial normalizer agrees with the fuel evaluator wherever the
    latter succeeds: this is its specification, and it holds for EVERY
    definedness proof, since the value does not depend on which one. *)
Lemma normalize_search_value (q : normalization_task (cf := cf) (Σ := Σ))
    (h : defined (normalize_search q)) (n : nat)
    (r : normalization_output (Σ := Σ) q) :
  run n q = Some r -> value (normalize_search q) h = r.
Proof.
  intro e. destruct (normalize_search_run q h) as [m em].
  exact (run_functional em e).
Qed.

(** ** A term and its type, normalized together

    [normalize_with_fuel] runs the type task and then the term task AT THE
    TYPE CERTIFICATE the first produced.  In the partial monad that is a
    bind. *)
Definition normalize_partial (Γ : context) (t A : term) (s : sort) :
    partial (normalization_result (Σ := Σ) Γ t A s) :=
  p_bind (normalize_search (task_type Γ A s)) (fun nA =>
    p_bind (normalize_search (task_term Γ t A nA.π1 s nA.π2)) (fun n =>
      p_ret {| normalized_term := n.π1; normalized_type := nA.π1;
               normalization_derivation := n.π2 |})).

(** A fuel bound for the pair, as [normalization_termination] gives it, makes
    the partial normalizer defined.  The type certificate the search returns
    is the one the bound's run produced, by [run_functional], which is what
    lets the second search's task be the same task. *)
Lemma normalize_partial_defined (Γ : context) (t A : term) (s : sort)
    (fuel : nat) :
  normalize_with_fuel wfΣ guards fuel Γ t A s <> None ->
  defined (normalize_partial Γ t A s).
Proof.
  intro succeeds. unfold normalize_with_fuel in succeeds.
  destruct (run fuel (task_type Γ A s)) as [[nA hA]|] eqn:etype;
    [|exact (match succeeds eq_refl with end)].
  destruct (run fuel (task_term Γ t A nA s hA)) as [[n hn]|] eqn:eterm;
    [|exact (match succeeds eq_refl with end)].
  unshelve eexists.
  - exact (normalize_search_defined _ fuel _ etype).
  - (* the first search's answer is the bound's, so the second task agrees *)
    destruct (normalize_search_run (task_type Γ A s)
      (normalize_search_defined _ fuel _ etype)) as [m em].
    rw (run_functional em etype).
    unshelve eexists.
    + exact (normalize_search_defined _ fuel _ eterm).
    + exact Logic.I.
Qed.

(** ** The total normalization interface

    [normalization_function] is total, so it needs definedness everywhere, and
    that is the only thing it needs: no fuel is threaded through it. *)
Definition normalization_function_of_defined
    (dom : forall Γ t A s, ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ A (tSort s) ∥ ->
      defined (normalize_partial Γ t A s)) :
    normalization_function (Σ := Σ) :=
  fun Γ t A s ht hA => value (normalize_partial Γ t A s) (dom Γ t A s ht hA).

Definition annotation_normalization_function_of_defined
    (dom : forall Γ t A s, ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ A (tSort s) ∥ ->
      defined (normalize_partial Γ t A s))
    (head_dom : forall Γ A, ∥ ∑ s : sort, typing Σ Γ A (tSort s) ∥ ->
      defined (normalize_search (task_head Γ A))) :
    annotation_normalization_function (Σ := Σ).
Proof.
  refine {| annotation_normalizer := normalization_function_of_defined dom |}.
  intros Γ A typed.
  pose (head := value (normalize_search (task_head Γ A)) (head_dom Γ A typed)).
  exact (existT _ head.(head_term) (sq (head.(head_reduction), head.(head_normal)))).
Defined.

Definition defined_of_termination
    (terminates : normalization_termination wfΣ guards) :
  forall Γ t A s, ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ A (tSort s) ∥ ->
    defined (normalize_partial Γ t A s).
Proof.
  intros Γ t A s ht hA. destruct ht as [ht']. destruct hA as [hA'].
  pose proof (bound := terminates Γ t A s ht' hA').
  exact (normalize_partial_defined Γ t A s bound.π1 bound.π2).
Defined.

End PartialNormalization.
