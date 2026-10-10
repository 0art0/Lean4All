(* Distributed under the terms of the MIT license. *)
(** * Normalization as a partial function

    [PCUICNormalization] computes normalization certificates with a fuel: the
    worker [run_normalization] takes a bound, every recursive call spends one,
    and an exhausted bound is [None].  The bound then has to come from
    somewhere, and [normalization_termination] supplies it as
    [{fuel : nat & normalize_with_fuel fuel … <> None}].  That is a Σ-type in
    [Type], and [normalization_from_termination] DESTRUCTS it to obtain the
    number it then computes with, so the running code depends on a Type-level
    assumption: the normalizer cannot be run, and extraction cannot erase what
    drives it.

    The [Partial] library (rocq-partial) is built for exactly this situation.
    A [partial A] is a mere proposition [defined] together with a value
    depending on it, and [PFix] defines a partial function from a body written
    in the recursion monad [orec]: the function's [domain] is a PROPOSITION,
    [def] computes the value by recursion on the call tree, and [graph] and
    [funind] are what one reasons with.  Since definedness is propositional it
    is erased, so the function extracts.

    The search body doubles its fuel until the existing evaluator succeeds.
    [PartialFixpoint.computational_pfix] uses the library's call tree and graph
    with a transparent accessibility prefix. This lets feasible searches
    reduce inside Rocq even when the definedness proof is opaque; extraction
    erases accessibility and definedness entirely. *)

(** This file needs the [rocq-partial] library (logical path [Partial],
    opam package [rocq-partial], https://github.com/TheoWinterhalter/rocq-partial).
    It is published in the Rocq archive, which a fresh switch has to be told
    about:

      opam repo add rocq-released https://rocq-prover.org/opam/released
      opam install rocq-partial

    In a switch whose [rocq-equations] is pinned to [~dev], as this one's is,
    the install needs [--ignore-constraints-on=rocq-equations]: the package
    asks for [>= 1.3.1] and [~dev] sorts below every release. *)
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalCertificate.
From MetaRocq.SafeChecker Require Import PartialFixpoint PCUICSafeConversion PCUICNormalization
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
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Local Notation run := (run_normalization wfΣ guards).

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

(** ** The search, as a body in the recursion monad

    The recursive argument is the fuel and the result is the evaluator's
    output.  There is one recursive call and it is a tail call.  The next
    fuel DOUBLES, so reaching a bound [F] re-runs the evaluator a logarithmic
    number of times and the work is linear in the work at [F]; incrementing
    would make it quadratic. *)
Definition fuel_step (q : normalization_task (cf := cf) (Σ := Σ)) (n : nat) :
    orec nat (fun _ => normalization_output (Σ := Σ) q)
      (normalization_output (Σ := Σ) q) :=
  match run n q with
  | Some r => o_ret r
  | None => o_rec (S (n + n)) o_ret
  end.

(** The fuel the search has reached after [k] failures, and the fact that it
    outruns [k]: so every bound is reached. *)
Fixpoint fuel_reach (n k : nat) : nat :=
  match k with
  | 0 => n
  | S k => fuel_reach (S (n + n)) k
  end.

Lemma fuel_reach_ge (k : nat) : forall n, n + k <= fuel_reach n k.
Proof.
  induction k as [|k ih]; intro n; cbn; [lia|].
  specialize (ih (S (n + n))). lia.
Qed.

(** A fuel the search reaches puts the search below it in the graph. *)
Lemma search_graph_reach (q : normalization_task (cf := cf) (Σ := Σ)) (k : nat) :
  forall (n : nat) (r : normalization_output (Σ := Σ) q),
  run (fuel_reach n k) q = Some r -> graph (fuel_step q) n r.
Proof.
  induction k as [|k ih]; intros n r h.
  - cbn in h. unfold graph, fuel_step. rw h. constructor.
  - cbn in h. unfold graph, fuel_step. destruct (run n q) as [r'|] eqn:e.
    + rw (run_functional e h). constructor.
    + refine (rec_graph (fuel_step q) (S (n + n)) o_ret r r _ _);
        [|constructor].
      exact (ih (S (n + n)) r h).
Qed.

Lemma search_domain (q : normalization_task (cf := cf) (Σ := Σ)) (n : nat)
    (r : normalization_output (Σ := Σ) q) :
  run n q = Some r -> domain (fuel_step q) 0.
Proof.
  intro h. exists r. refine (search_graph_reach q n 0 r _).
  destruct wfΣ as [wfΣ'].
  refine (run_normalization_extends wfΣ' guards n (fuel_reach 0 n) _ _ _ h).
  pose proof (fuel_reach_ge n 0). lia.
Qed.

(** ** The partial normalizer

    [computational_pfix] needs no fuel argument or termination proof to be defined; a
    proof is needed only to read a value off it, and that proof is a
    proposition. *)
Definition normalize_search (q : normalization_task (cf := cf) (Σ := Σ)) :
    partial (normalization_output (Σ := Σ) q) :=
  computational_pfix (fuel_step q) 0.

Lemma normalize_search_defined (q : normalization_task (cf := cf) (Σ := Σ))
    (n : nat) (r : normalization_output (Σ := Σ) q) :
  run n q = Some r -> defined (normalize_search q).
Proof. intro h. exact (search_domain q n r h). Qed.

(** Whatever the search returns, the evaluator returned it at some fuel.  This
    is proved by the library's functional induction on the fixed point, not by
    unfolding the search. *)
Lemma fuel_step_funind (q : normalization_task (cf := cf) (Σ := Σ)) :
  funind (fuel_step q) (fun _ => True)
    (fun _ r => exists n, run n q = Some r).
Proof.
  intros n _. unfold fuel_step. destruct (run n q) as [r|] eqn:e.
  - exists n. exact e.
  - split; [exact Logic.I|]. intros v hv. exact hv.
Qed.

Lemma normalize_search_run (q : normalization_task (cf := cf) (Σ := Σ))
    (h : defined (normalize_search q)) :
  exists n, run n q = Some (value (normalize_search q) h).
Proof.
  refine (funind_graph (fuel_step q) _ _ 0 _ (fuel_step_funind q) Logic.I _).
  exact (computational_pfix_graph (fuel_step q) 0 h).
Qed.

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

(** ** The old interface, recovered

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

Definition normalization_function_partial
    (terminates : normalization_termination wfΣ guards) :
    normalization_function (Σ := Σ) :=
  normalization_function_of_defined (defined_of_termination terminates).

End PartialNormalization.
