(* Distributed under the terms of the MIT license. *)
(** Hereditary source accessibility depends only on computational syntax.
    Cached annotations and the local context do not alter visited children or
    selected reduction. This theorem concerns PCUIC sources, not exact Template
    erasure, which retains some inversion metadata. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICPositivitySkeleton TemplateNestedPositivityNormalization PCUICNestedPositivitySourceTyping.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Program.Equality Wellfounded.Inclusion.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Transport.
Context {cf:checker_flags}(Σ:global_env_ext).
Lemma nested_source_descent_skeleton_depth Γ t Δ child
 (edge:nested_source_descent Σ(Δ,child)(Γ,t)):
 forall Γ' t',annotation_skeleton t=annotation_skeleton t' ->
 exists Δ' child',nested_source_descent Σ(Δ',child')(Γ',t') /\
   annotation_skeleton child=annotation_skeleton child' /\
   Nat.add #|Δ'| #|Γ|=Nat.add #|Δ| #|Γ'|.
Proof.
 dependent destruction edge;intros Γ' original same.
 - destruct original;cbn in same;try discriminate. injection same as names domain body.
   do 2 eexists. split;[apply nsd_product_domain|split;[exact domain|cbn;lia]].
 - destruct original;cbn in same;try discriminate. injection same as names domain body.
   do 2 eexists. split;[apply nsd_product_body|split;[exact body|cbn;lia]].
 - destruct original;cbn in same;try discriminate. injection same as names domain body.
   do 2 eexists. split;[apply nsd_lambda_domain|split;[exact domain|cbn;lia]].
 - destruct original;cbn in same;try discriminate. injection same as names domain body.
   do 2 eexists. split;[apply nsd_lambda_body|split;[exact body|cbn;lia]].
 - destruct original;cbn in same;try discriminate. injection same as names instances arguments.
   pose proof(in_map annotation_skeleton _ _ H)as member. rw arguments in member.
   apply in_map_iff in member. destruct member as[next[equal member]].
   exists Γ',next. split;[now apply nsd_argument|split;[exact(eq_sym equal)|cbn;lia]].
 - match goal with reduced:positivity_step _ _ _ _ |- _ =>
    destruct(skeleton_step_simulation Σ _ Γ' _ _ reduced _ same)as[next[step equal]] end.
   exists Γ',next. split;[now apply nsd_reduction|split;[exact equal|cbn;lia]].
Qed.
Lemma nested_source_descent_skeleton Γ t Δ child
 (edge:nested_source_descent Σ(Δ,child)(Γ,t)):
 forall Γ' t',annotation_skeleton t=annotation_skeleton t' ->
 exists Δ' child',nested_source_descent Σ(Δ',child')(Γ',t') /\
   annotation_skeleton child=annotation_skeleton child'.
Proof.
 intros Γ' t' same.
 destruct(nested_source_descent_skeleton_depth _ _ _ _ edge Γ' t' same)
   as[Δ'[child'[step[aligned depth]]]]. eauto.
Qed.
Theorem nested_source_accessibility_skeleton Γ t
 (accessible:Acc(nested_source_descent Σ)(Γ,t)):
 forall Γ' t',annotation_skeleton t=annotation_skeleton t' ->
 Acc(nested_source_descent Σ)(Γ',t').
Proof.
 remember(Γ,t)as state eqn:erased in accessible. revert Γ t erased.
 induction accessible as[state children ih]. intros Γ t erased Γ' t' same. subst state.
 constructor. intros[Δ child]edge.
 destruct(nested_source_descent_skeleton _ _ _ _ edge Γ t(eq_sym same))
   as[Δ0[child0[smaller equal]]].
 eapply(ih (Δ0,child0) smaller Δ0 child0 eq_refl Δ child). now symmetry.
Qed.
Lemma nested_source_accessibility_reduction Γ t u
 (normal:Acc(nested_source_descent Σ)(Γ,t))(reduced:positivity_reduction Σ Γ t u):
 Acc(nested_source_descent Σ)(Γ,u).
Proof.
 induction reduced in normal|-*;[exact normal|].
 apply IHreduced. eapply Acc_inv;[exact normal|]. now apply nsd_reduction.
Qed.
End Transport.

(** Restrict normalization from a checked extension, such as staged arities,
    to the completed prefix used by raw reduction. *)
Lemma nested_source_descent_extension {cf:checker_flags}{gc:GuardChecker}
 (prefix full:global_env_ext)(valid:wf full)(extends_prefix:extends prefix.1 full.1)
 child parent : nested_source_descent prefix child parent -> nested_source_descent full child parent.
Proof.
 destruct prefix as[small u],full as[large v]. intro edge. destruct edge;
 try solve[constructor;assumption].
 apply nsd_reduction. eapply nested_positivity_step_universes.
 eapply weakening_env_positivity_step;eassumption.
Qed.
Theorem nested_source_accessibility_prefix {cf:checker_flags}{gc:GuardChecker}
 (prefix full:global_env_ext)(valid:wf full)(extends_prefix:extends prefix.1 full.1) state:
 Acc(nested_source_descent full)state -> Acc(nested_source_descent prefix)state.
Proof.
 apply Acc_incl. intros child parent edge.
 eapply nested_source_descent_extension;eassumption.
Qed.
