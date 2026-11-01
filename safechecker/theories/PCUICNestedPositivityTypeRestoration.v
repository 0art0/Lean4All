(* Distributed under the terms of the MIT license. *)
(** Product/head inspection is invariant under annotation skeletons and marker
    restoration. Unlike hereditary source traversal, it never visits arbitrary
    proof arguments or lambda bodies. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityTypeNormalization
 PCUICNestedPositivityMarkerRestoration PCUICNestedPositivityRestorationReduction
 PCUICNestedPositivityRestorationAccessibility PCUICPositivitySkeleton PCUICPositivityReduce.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Program.Equality.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Transport.
Context {cf:checker_flags}(Σ:global_env_ext).
Lemma nested_type_descent_skeleton_depth Γ t Δ child
 (edge:nested_type_descent Σ(Δ,child)(Γ,t)):
 forall Γ' t',annotation_skeleton t=annotation_skeleton t' ->
 exists Δ' child',nested_type_descent Σ(Δ',child')(Γ',t') /\
   annotation_skeleton child=annotation_skeleton child' /\
   Nat.add #|Δ'| #|Γ|=Nat.add #|Δ| #|Γ'|.
Proof.
 dependent destruction edge;intros Γ' original same.
 - destruct original;cbn in same;try discriminate. injection same as names domain body.
   do 2 eexists. split;[apply ntd_product_domain|split;[exact domain|cbn;lia]].
 - destruct original;cbn in same;try discriminate. injection same as names domain body.
   do 2 eexists. split;[apply ntd_product_body|split;[exact body|cbn;lia]].
 - match goal with reduced:positivity_step _ _ _ _ |- _ =>
    destruct(skeleton_step_simulation Σ _ Γ' _ _ reduced _ same)as[next[step equal]] end.
   exists Γ',next. split;[now apply ntd_reduction|split;[exact equal|cbn;lia]].
Qed.
Lemma nested_type_descent_skeleton Γ t Δ child
 (edge:nested_type_descent Σ(Δ,child)(Γ,t)):
 forall Γ' t',annotation_skeleton t=annotation_skeleton t' ->
 exists Δ' child',nested_type_descent Σ(Δ',child')(Γ',t') /\
   annotation_skeleton child=annotation_skeleton child'.
Proof.
 intros Γ' t' same.
 destruct(nested_type_descent_skeleton_depth _ _ _ _ edge Γ' t' same)
   as[Δ'[child'[step[aligned depth]]]]. eauto.
Qed.
Theorem nested_type_accessibility_skeleton Γ t
 (accessible:Acc(nested_type_descent Σ)(Γ,t)):
 forall Γ' t',annotation_skeleton t=annotation_skeleton t' ->
 Acc(nested_type_descent Σ)(Γ',t').
Proof.
 remember(Γ,t)as state eqn:erased in accessible. revert Γ t erased.
 induction accessible as[state children ih]. intros Γ t erased Γ' t' same. subst state.
 constructor. intros[Δ child]edge.
 destruct(nested_type_descent_skeleton _ _ _ _ edge Γ t(eq_sym same))
   as[Δ0[child0[smaller equal]]].
 eapply(ih (Δ0,child0) smaller Δ0 child0 eq_refl Δ child). now symmetry.
Qed.
End Transport.
Section Reflection.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(marker owner:inductive)
 (fresh:lookup_env Σ marker.(inductive_mind)=None).
Lemma nested_restored_type_descent_depth Γ source Δ child
 (edge:nested_type_descent Σ(Δ,child)(Γ,source)):
 forall parameters Γ',exists parameters' Δ' child',
 nested_type_descent Σ(Δ',child')(Γ',nested_restore_marker marker owner parameters source) /\
 annotation_skeleton child'=annotation_skeleton(nested_restore_marker marker owner parameters' child) /\
 Nat.add #|Δ'| #|Γ|=Nat.add #|Δ| #|Γ'|.
Proof.
 dependent destruction edge;intros parameters Γ';cbn[nested_restore_marker].
 - do 3 eexists. split;[apply ntd_product_domain|split;[reflexivity|cbn;lia]].
 - do 3 eexists. split;[apply ntd_product_body|split;[reflexivity|cbn;lia]].
 - match goal with step:positivity_step _ _ _ _ |- _ =>
    destruct(nested_restoration_step wfΣ marker owner parameters fresh _ _ _ step)
      as[actual[restored same]] end.
   exists parameters,Γ',actual. split;[|split;[exact same|cbn;lia]]. apply ntd_reduction.
   now eapply positivity_step_context.
Qed.
Lemma nested_restored_type_descent Γ source Δ child
 (edge:nested_type_descent Σ(Δ,child)(Γ,source)):
 forall parameters Γ',exists parameters' Δ' child',
 nested_type_descent Σ(Δ',child')(Γ',nested_restore_marker marker owner parameters source) /\
 annotation_skeleton child'=annotation_skeleton(nested_restore_marker marker owner parameters' child).
Proof.
 intros parameters Γ'.
 destruct(nested_restored_type_descent_depth _ _ _ _ edge parameters Γ')
   as[parameters'[Δ'[child'[step[aligned depth]]]]]. eauto.
Qed.
Theorem nested_restoration_type_accessibility Γ source parameters
 (normal:Acc(nested_type_descent Σ)(Γ,nested_restore_marker marker owner parameters source)):
 Acc(nested_type_descent Σ)(Γ,source).
Proof.
 remember(Γ,nested_restore_marker marker owner parameters source)as state eqn:erased in normal.
 assert(reflect:forall state,Acc(nested_type_descent Σ)state ->
   forall parameters Γ source,annotation_skeleton(snd state)=
      annotation_skeleton(nested_restore_marker marker owner parameters source) ->
      Acc(nested_type_descent Σ)(Γ,source)).
 { intros start accessible. induction accessible as[[base original] children ih].
   intros prefix context source' same. cbn in same. constructor. intros[Δ child]edge.
   destruct(nested_restored_type_descent _ _ _ _ edge prefix base)
     as[prefix'[Δ'[child'[restored aligned]]]].
   destruct(nested_type_descent_skeleton Σ _ _ _ _ restored base original(eq_sym same))
     as[Δ0[child0[actual matched]]].
   eapply(ih (Δ0,child0) actual prefix' Δ child).
   exact(eq_trans(eq_sym matched)aligned). }
 subst state. eapply reflect;[exact normal|reflexivity].
Qed.
End Reflection.

Theorem nested_restorations_type_accessibility {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)entries Γ source
 (fresh:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (normal:Acc(nested_type_descent Σ)(Γ,nested_restore_markers entries source)):
 Acc(nested_type_descent Σ)(Γ,source).
Proof.
 induction fresh;[exact normal|]. apply IHfresh.
 eapply nested_restoration_type_accessibility with
  (marker:=x.(restoration_marker_head))(owner:=x.(restoration_owner_head))
  (parameters:=x.(restoration_omitted_parameters));eassumption.
Qed.
