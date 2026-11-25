(* Distributed under the terms of the MIT license. *)
(** Sanity lemmas about the source hook [argument_share].

    The extracted checker may answer one of the three argument comparers of
    UntypedOpaqueConversion.v with [Some true] when a completed run of the
    same comparer returned [Some true] earlier for the same declarations,
    universe comparison, backend, local context and two terms. In Rocq the
    hook is the reference comparison, a comparer has at most one answer, and
    a value that returns this answer has exactly the answers of the comparer.

    These statements hold of every Rocq function. They say nothing about the
    extracted comparer, whose answer depends on the state of the native
    tables, and they are not the justification of the native table. That
    justification is the soundness of a [Some true] whenever a run returns it
    ([opaque_frontend_lazy_sound], [opaque_structural_lazy_sound],
    [opaque_argument_lazy_sound] in UntypedOpaqueCorrectness.v); see the
    header of pipeline/argument_memo.ml. *)
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedOpaqueConversion.
From Partial Require Import Util Partial.

(** In Rocq the hook is the reference comparison. *)
Lemma argument_share_reference level declarations universes
    `{backend : template_split_driver declarations universes} Γ t u reference :
  argument_share level declarations universes Γ t u reference = reference tt.
Proof. reflexivity. Qed.

Section Replay.
Context {A : Type} (reference : partial A).

(** A partial value has at most one answer. *)
Lemma partial_answer_unique answer answer' :
  reference ↦ answer -> reference ↦ answer' -> answer = answer'.
Proof.
  intros [ready computed] [_ computed'].
  now rewrite <- (computed ready), <- (computed' ready).
Qed.

(** A value that returns an answer of the reference has its answers. *)
Lemma partial_answer_replay answer result :
  reference ↦ answer -> p_ret answer ↦ result <-> reference ↦ result.
Proof.
  intro known. split; intro computed.
  - destruct computed as [ready same]. now rewrite <- (same ready).
  - rewrite (partial_answer_unique result answer computed known). apply hasdef_ret.
Qed.
End Replay.

(** The instances used by the extracted hook: each comparer gives one answer
    to its inputs, and returning that answer is running the comparer. *)
Section Comparers.
Context (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison)
  `{backend : template_split_driver declarations universes}.

Theorem argument_share_answer_unique level Γ t u reference answer answer' :
  argument_share level declarations universes Γ t u reference ↦ answer ->
  argument_share level declarations universes Γ t u reference ↦ answer' ->
  answer = answer'.
Proof. apply partial_answer_unique. Qed.

Theorem argument_share_answer_replay level Γ t u reference answer result :
  reference tt ↦ answer ->
  p_ret answer ↦ result <->
  argument_share level declarations universes Γ t u reference ↦ result.
Proof. apply partial_answer_replay. Qed.

Theorem opaque_frontend_answer_unique Γ t u answer answer' :
  opaque_frontend_probe declarations universes Γ t u ↦ answer ->
  opaque_frontend_probe declarations universes Γ t u ↦ answer' -> answer = answer'.
Proof. apply partial_answer_unique. Qed.

Theorem opaque_frontend_answer_replay Γ t u answer result :
  opaque_frontend_probe declarations universes Γ t u ↦ answer ->
  p_ret answer ↦ result <->
  opaque_frontend_probe declarations universes Γ t u ↦ result.
Proof. apply partial_answer_replay. Qed.

Theorem opaque_structural_answer_unique Γ t u answer answer' :
  opaque_structural_probe declarations universes Γ t u ↦ answer ->
  opaque_structural_probe declarations universes Γ t u ↦ answer' -> answer = answer'.
Proof. apply partial_answer_unique. Qed.

Theorem opaque_structural_answer_replay Γ t u answer result :
  opaque_structural_probe declarations universes Γ t u ↦ answer ->
  p_ret answer ↦ result <->
  opaque_structural_probe declarations universes Γ t u ↦ result.
Proof. apply partial_answer_replay. Qed.

Theorem opaque_argument_answer_unique Γ t u answer answer' :
  opaque_argument_probe declarations universes Γ t u ↦ answer ->
  opaque_argument_probe declarations universes Γ t u ↦ answer' -> answer = answer'.
Proof. apply partial_answer_unique. Qed.

Theorem opaque_argument_answer_replay Γ t u answer result :
  opaque_argument_probe declarations universes Γ t u ↦ answer ->
  p_ret answer ↦ result <->
  opaque_argument_probe declarations universes Γ t u ↦ result.
Proof. apply partial_answer_replay. Qed.
End Comparers.

(** The comparers stay what they were before the hook. *)
Lemma opaque_frontend_probe_reference declarations universes
    `{backend : template_split_driver declarations universes} Γ t u :
  opaque_frontend_probe declarations universes Γ t u =
  TemplateConversionStructuralArguments.TemplateStructuralArguments.run declarations universes
    (opaque_reference_probe declarations universes) Γ t u.
Proof. reflexivity. Qed.
Lemma opaque_structural_probe_reference declarations universes
    `{backend : template_split_driver declarations universes} Γ t u :
  opaque_structural_probe declarations universes Γ t u =
  TemplateConversionStructuralArguments.TemplateStructuralArguments.run declarations universes
    (opaque_base_probe declarations universes) Γ t u.
Proof. reflexivity. Qed.
Lemma opaque_argument_probe_reference declarations universes
    `{backend : template_split_driver declarations universes} Γ t u :
  opaque_argument_probe declarations universes Γ t u =
  TemplateConversionStructuralArguments.TemplateStructuralArguments.run declarations universes
    (opaque_nested_probe declarations universes) Γ t u.
Proof. reflexivity. Qed.
