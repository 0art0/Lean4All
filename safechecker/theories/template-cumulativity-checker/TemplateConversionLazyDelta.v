(* Distributed under the terms of the MIT license. *)
(** A structural congruence phase before delta reduction.

    The reference comparator supplies reduction and fallback. Recursive probes
    descend only into arguments of the original left application. In particular,
    their termination does not depend on the size of the application's normal
    form: a transparent function may discard any of its arguments.

    [head_state] initializes the argument-spine state. [argument_state] supplies
    each pair's comparison state and the state for the remaining arguments.
    The concrete adapters keep a common context; reference inference and the
    soundness proof retain the two dependent argument types. Neither callback
    needs to unfold the function's body.

    Only a positive probe answers the original comparison. Negative and unknown
    results both invoke the reference comparator on the original operands. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module TemplateLazyDelta.
Module T := Ast.

Definition positive_or_else (probe : partial (option bool))
    (fallback : unit -> partial (option bool)) : partial (option bool) :=
  p_bind probe (fun answer =>
    match answer with Some true => p_ret (Some true) | _ => fallback tt end).

Lemma positive_or_else_accept probe fallback :
  probe ↦ Some true -> positive_or_else probe fallback ↦ Some true.
Proof.
  intro accepted. eapply hasdef_bind; [exact accepted|]. apply hasdef_ret.
Qed.

Lemma positive_or_else_reject probe fallback answer result :
  answer <> Some true -> probe ↦ answer -> fallback tt ↦ result ->
  positive_or_else probe fallback ↦ result.
Proof.
  intros negative computed next. eapply hasdef_bind; [exact computed|].
  destruct answer as [[|]|]; [contradiction|exact next|exact next].
Qed.

Section Comparison.
Context {State HeadState : Type}
  (reference : State -> T.term -> T.term -> partial (option bool))
  (same_constant : T.term -> T.term -> bool)
  (head_state : State -> T.term -> T.term -> partial (option HeadState))
  (argument_state : HeadState -> T.term -> T.term ->
    partial (option (State * HeadState))).

Fixpoint arguments
    (recursive : T.term -> State -> T.term -> partial (option bool))
    (xs ys : list T.term) (current : HeadState) {struct xs} : partial (option bool) :=
  match xs, ys with
  | [], [] => p_ret (Some true)
  | a :: xs, b :: ys =>
    p_bind (argument_state current a b) (fun prepared =>
      match prepared with
      | None => p_ret None
      | Some (local, next) =>
        p_bind (recursive a local b) (fun answer =>
          match answer with
          | Some true => arguments recursive xs ys next
          | _ => p_ret answer
          end)
      end)
  | _, _ => p_ret (Some false)
  end.

Fixpoint compare (left : T.term) (state : State) (right : T.term)
    {struct left} : partial (option bool) :=
  match left, right with
  | T.tApp f (x :: xs), T.tApp g (y :: ys) =>
    if same_constant f g then
      positive_or_else
        (p_bind (head_state state f g) (fun initial =>
          match initial with
          | None => p_ret None
          | Some initial => arguments compare (x :: xs) (y :: ys) initial
          end))
        (fun _ => reference state left right)
    else reference state left right
  | _, _ => reference state left right
  end.
End Comparison.
End TemplateLazyDelta.
