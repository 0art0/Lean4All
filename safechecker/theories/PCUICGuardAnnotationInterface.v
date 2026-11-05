(* Distributed under the terms of the MIT license. *)
(** Annotation transport derived from the core guard correctness specification. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC Require Export PCUICGuardSpecification PCUICAnnotationSkeleton.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySpec PCUICRecursiveSkeleton.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Paired prefixes with equal names and declaration views provide the lookup
    relation required by the guard interface, regardless of universe caches. *)
Lemma guard_annotation_lookup_from_declarations Σ Σ'
    (paired : All2 (fun entry entry' =>
      entry.1 = entry'.1 /\
      guard_declaration_skeleton entry.2 = guard_declaration_skeleton entry'.2)
      Σ.(declarations) Σ'.(declarations)) :
  guard_annotation_lookup_agreement Σ Σ'.
Proof.
  unfold guard_annotation_lookup_agreement, lookup_env.
  induction paired as [|[name decl] [name' decl'] rest rest' same paired IH].
  - intros kn value found. discriminate.
  - destruct same as [names same]. cbn in names, same. subst name'.
    intros kn value found. cbn in found |- *.
    destruct (eq_kername kn name).
    + injection found as <-. exists decl'. split; [reflexivity|exact same].
    + exact (IH kn value found).
Qed.

Section Transport.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.

Lemma guard_annotation_checks kind Σ Γ Γ' ds out
    (contexts : conv_ctx Σ Γ' Γ)
    (same : map skeleton_def ds = map skeleton_def out)
    (guarded : guard kind Σ Γ ds)
    (wellformed : match kind with
      | Fix => wf_fixpoint Σ ds | CoFix => wf_cofixpoint Σ ds end) :
  guard kind Σ Γ' out *
    (match kind with Fix => wf_fixpoint Σ out | CoFix => wf_cofixpoint Σ out end).
Proof.
  split.
  - eapply guard_term_reannotation; [exact same|].
    exact (guard_context_cumulativity kind Σ Γ Γ' ds (cumul_ctx_pb_undec (conv_ctx_cumul_ctx contexts)) guarded).
  - destruct kind.
    + now rw -(wf_fixpoint_same_skeleton Σ ds out same).
    + now rw -(wf_cofixpoint_same_skeleton Σ ds out same).
Qed.

Lemma guard_annotation_lookup_reflexive Σ : guard_annotation_lookup_agreement Σ Σ.
Proof. intros kn decl found. exists decl. split; [exact found|reflexivity]. Qed.

Lemma guard_annotation_lookup_transitive Σ Σ' Σ'' :
  guard_annotation_lookup_agreement Σ Σ' ->
  guard_annotation_lookup_agreement Σ' Σ'' ->
  guard_annotation_lookup_agreement Σ Σ''.
Proof.
  intros first second kn decl found.
  destruct (first kn decl found) as [middle [middle_found same]].
  destruct (second kn middle middle_found) as [last [last_found same']].
  exists last. split; [exact last_found|now transitivity (guard_declaration_skeleton middle)].
Qed.
End Transport.
