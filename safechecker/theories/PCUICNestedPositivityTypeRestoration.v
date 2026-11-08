(* Distributed under the terms of the MIT license. *)
(** Product/head inspection transports along lift erasure and marker
    restoration. Unlike hereditary source traversal, it never visits arbitrary
    proof arguments or lambda bodies. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICSize.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityTypeNormalization
 PCUICNestedPositivityMarkerRestoration PCUICNestedPositivityRestorationReduction
 PCUICNestedPositivityRestorationAccessibility PCUICNestedPositivitySourceAnnotations PCUICPositivitySkeleton PCUICPositivityReduce.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Program.Equality.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Transport.
Context {cf:checker_flags}(Σ:global_env_ext).
(** Type accessibility passes from a term to any term erasing to it, as for
    source accessibility (note 73). *)
Theorem nested_type_accessibility_erasure Γ' t'
 (accessible:Acc(nested_type_descent Σ)(Γ',t')):
 forall Γ t,lift_erasure t t' -> Acc(nested_type_descent Σ)(Γ,t).
Proof.
 remember(Γ',t')as state eqn:erased in accessible. revert Γ' t' erased.
 induction accessible as[state _ ih]. intros Γ' t' erased. subst state.
 intros Γ t. remember(size t)as n eqn:sized. revert Γ t sized.
 induction n as[n inner]using Wf_nat.lt_wf_ind. intros Γ t sized related. subst n.
 constructor. intros[Δ child]edge. dependent destruction edge.
 - destruct(lift_erasure_prod_inv _ _ _ _ _ _ related)as[sA'[sB'[A'[B'[->[hA hB]]]]]].
   exact(ih _ (ntd_product_domain _ _ _ _ _ _ _) _ _ eq_refl _ _ hA).
 - destruct(lift_erasure_prod_inv _ _ _ _ _ _ related)as[sA'[sB'[A'[B'[->[hA hB]]]]]].
   exact(ih _ (ntd_product_body _ _ _ _ _ _ _) _ _ eq_refl _ _ hB).
 - destruct(nested_erasure_step_simulation_size Σ Γ Γ' _ _ _ ltac:(eassumption) related)as[[_ [same smaller]]|[next[[step ha] _]]].
   + exact(inner _ smaller _ _ eq_refl same).
   + exact(ih _ (ntd_reduction _ _ _ _ step) _ _ eq_refl _ _ ha).
 - destruct(lift_erasure_up_inv _ _ _ _ related)as[same|[r[r'[A'[->hA]]]]].
   + exact(inner (size child) ltac:(cbn;lia) _ _ eq_refl same).
   + exact(ih _ (ntd_up _ _ _ _ _) _ _ eq_refl _ _ hA).
Qed.
End Transport.
Section Reflection.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(marker owner:inductive)
 (fresh:lookup_env Σ marker.(inductive_mind)=None).
Theorem nested_restoration_type_accessibility_erasure Γ' original
 (accessible:Acc(nested_type_descent Σ)(Γ',original)):
 forall parameters Γ source,
 lift_erasure(nested_restore_marker marker owner parameters source)original ->
 Acc(nested_type_descent Σ)(Γ,source).
Proof.
 remember(Γ',original)as state eqn:erased in accessible. revert Γ' original erased.
 induction accessible as[state _ ih]. intros Γ' original erased. subst state.
 intros parameters Γ source. remember(size source)as n eqn:sized.
 revert parameters Γ source sized.
 induction n as[n inner]using Wf_nat.lt_wf_ind. intros parameters Γ source sized related. subst n.
 constructor. intros[Δ child]edge. dependent destruction edge;cbn[nested_restore_marker]in related.
 - destruct(lift_erasure_prod_inv _ _ _ _ _ _ related)as[sA'[sB'[A'[B'[->[hA hB]]]]]].
   exact(ih _ (ntd_product_domain _ _ _ _ _ _ _) _ _ eq_refl _ _ _ hA).
 - destruct(lift_erasure_prod_inv _ _ _ _ _ _ related)as[sA'[sB'[A'[B'[->[hA hB]]]]]].
   exact(ih _ (ntd_product_body _ _ _ _ _ _ _) _ _ eq_refl _ _ _ hB).
 - match goal with st:positivity_step _ _ _ _ |- _=>rename st into reduced end.
   destruct(nested_restoration_step_drop wfΣ marker owner parameters fresh _ _ _ reduced)
     as[actual[restored[dropped same]]].
   destruct(nested_erasure_step_simulation_size Σ Γ Γ' _ _ _ restored related)
     as[[drop_restored[aligned smaller]]|[next[[step ha] _]]].
   + apply(inner(size child))with(parameters:=parameters).
     * apply nested_drop_step_size with(st:=reduced). congruence.
     * reflexivity.
     * exact(lift_erasure_trans _ _ _ same aligned).
   + exact(ih _ (ntd_reduction _ _ _ _ step) _ _ eq_refl _ _ _ (lift_erasure_trans _ _ _ same ha)).
 - destruct(lift_erasure_up_inv _ _ _ _ related)as[aligned|[r[r'[A'[->hA]]]]].
   + exact(inner(size child) ltac:(cbn;lia) _ _ _ eq_refl aligned).
   + exact(ih _ (ntd_up _ _ _ _ _) _ _ eq_refl _ _ _ hA).
Qed.
Theorem nested_restoration_type_accessibility Γ source parameters
 (normal:Acc(nested_type_descent Σ)(Γ,nested_restore_marker marker owner parameters source)):
 Acc(nested_type_descent Σ)(Γ,source).
Proof.
 exact(nested_restoration_type_accessibility_erasure _ _ normal parameters Γ source(lift_erasure_refl _)).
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
