(* Distributed under the terms of the MIT license. *)
(** Statements behind the replay of completed weak-head answers at
    [TemplatePartial.whnf_share].

    The extracted checker may answer a weak-head request with the answer that
    a completed run of the reference step gave earlier for the same
    declarations, universe comparison, local context and term. The split
    reference graph gives at most one answer to such a request, and a step
    that returns that answer has exactly the executions of the reference
    step. Hence a body that replays answers of the graph has the graph of
    the reference body. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts.
From Partial Require Import Partial PFix.
From Equations Require Import Equations.

(** In Rocq the hook is the reference step. *)
Lemma whnf_share_reference Σ universes Γ t reference :
 TemplatePartial.whnf_share Σ universes Γ t reference = reference tt.
Proof. reflexivity. Qed.

Section Replay.
Context {A : Type} {B : A -> Type} (reference : forall x, orec A B (B x)).

(** A step that returns an answer of the graph runs as the reference step. *)
Lemma answer_replay x answer result :
 graph reference x answer ->
 orec_graph reference (o_ret (A := A) (B := B) answer) result <->
 orec_graph reference (reference x) result.
Proof.
 intro known. split; intro run.
 - depelim run. exact known.
 - rewrite (graph_functional reference x result answer run known). constructor.
Qed.

(** A body that, request by request, either is the reference step or returns
    an answer of the reference graph. *)
Definition replays (body : forall x, orec A B (B x)) :=
 forall x, body x = reference x \/ exists answer, body x = o_ret answer /\ graph reference x answer.

Section Body.
Context (body : forall x, orec A B (B x)) (faithful : replays body).

Lemma replay_step x v :
 orec_graph reference (body x) v <-> orec_graph reference (reference x) v.
Proof.
 destruct (faithful x) as [same | [answer [same known]]]; rewrite same.
 - reflexivity.
 - now apply answer_replay.
Qed.

Lemma replay_sound a (o : orec A B (B a)) result :
 orec_graph body o result -> orec_graph reference o result.
Proof.
 intro run. induction run.
 - constructor.
 - econstructor. eassumption.
 - econstructor; [|eassumption]. now apply replay_step.
Qed.

Lemma replay_complete a (o : orec A B (B a)) result :
 orec_graph reference o result -> orec_graph body o result.
Proof.
 intro run. induction run.
 - constructor.
 - econstructor. eassumption.
 - econstructor; [|eassumption].
   destruct (faithful x) as [same | [answer [same known]]]; rewrite same.
   + assumption.
   + rewrite (graph_functional reference x v answer run1 known). constructor.
Qed.

(** Replaying answers of the reference graph does not change the graph. *)
Theorem replay_graph x v : graph body x v <-> graph reference x v.
Proof.
 unfold graph. split; intro run.
 - apply replay_step. now apply replay_sound.
 - apply replay_complete. now apply replay_step.
Qed.
End Body.
End Replay.

(** The instance used by the extracted hook: the split reference graph gives
    one answer to a weak-head request, and returning it is running the step. *)
Section Whnf.
Context (Σ : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplateSplit.step Σ universes.

Theorem template_whnf_answer_unique Γ t answer answer' :
 graph body (split_local (request_whnf Γ t)) answer ->
 graph body (split_local (request_whnf Γ t)) answer' -> answer = answer'.
Proof. apply graph_functional. Qed.

Theorem template_whnf_answer_replay Γ t answer result :
 graph body (split_local (request_whnf Γ t)) answer ->
 orec_graph body (o_ret answer) result <->
 orec_graph body (body (split_local (request_whnf Γ t))) result.
Proof. apply answer_replay. Qed.
End Whnf.
