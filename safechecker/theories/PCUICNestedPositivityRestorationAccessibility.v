(* Distributed under the terms of the MIT license. *)
(** A normalized restoration supplies hereditary source accessibility for its
    symbolic input. Each computational child is reflected into the restored
    source, with lifted omitted parameters under binders; every selected step
    is simulated up to its computational skeleton. This is a PCUIC source
    theorem and does not establish accessibility of repeated container openings. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICSize.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityMarkerRestoration
 PCUICNestedPositivityRestorationReduction PCUICNestedPositivitySourceAnnotations
 PCUICPositivitySkeleton PCUICPositivityReduce TemplateNestedPositivityNormalization.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Program.Equality.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Reflection.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(marker owner:inductive)
 (fresh:lookup_env Σ marker.(inductive_mind)=None).
Theorem nested_restoration_accessibility_erasure Γ' original
 (accessible:Acc(nested_source_descent Σ)(Γ',original)):
 forall parameters Γ source,
 lift_erasure(nested_restore_marker marker owner parameters source)original ->
 Acc(nested_source_descent Σ)(Γ,source).
Proof.
 remember(Γ',original)as state eqn:erased in accessible. revert Γ' original erased.
 induction accessible as[state _ ih]. intros Γ' original erased. subst state.
 intros parameters Γ source. remember(size source)as n eqn:sized.
 revert parameters Γ source sized.
 induction n as[n inner]using Wf_nat.lt_wf_ind. intros parameters Γ source sized related. subst n.
 constructor. intros[Δ child]edge. dependent destruction edge;cbn[nested_restore_marker]in related.
 - destruct(lift_erasure_prod_inv _ _ _ _ _ _ related)as[sA'[sB'[A'[B'[->[hA hB]]]]]].
   exact(ih _ (nsd_product_domain _ _ _ _ _ _ _) _ _ eq_refl _ _ _ hA).
 - destruct(lift_erasure_prod_inv _ _ _ _ _ _ related)as[sA'[sB'[A'[B'[->[hA hB]]]]]].
   exact(ih _ (nsd_product_body _ _ _ _ _ _ _) _ _ eq_refl _ _ _ hB).
 - dependent destruction related.
   exact(ih _ (nsd_lambda_domain _ _ _ _ _ _ _ _) _ _ eq_refl _ _ _ related1).
 - destruct(lift_erasure_lambda_inv _ _ _ _ _ _ _ related)as[sA'[sB'[A'[B'[b'[->hb]]]]]].
   exact(ih _ (nsd_lambda_body _ _ _ _ _ _ _ _) _ _ eq_refl _ _ _ hb).
 - assert(member:In(nested_restore_marker marker owner parameters child)
     (if eqb ind marker then parameters++map(nested_restore_marker marker owner parameters)args
      else map(nested_restore_marker marker owner parameters)args)).
   { destruct(eqb ind marker);[apply in_or_app;right|];now apply in_map. }
   destruct(eqb ind marker);
   destruct(lift_erasure_ind_inv _ _ _ _ related)as[args'[->hargs]];
   destruct(nested_All2_In_member _ _ _ _ member hargs)as[[a'[member' ha]]];
   exact(ih _ (nsd_argument _ _ _ _ _ _ member') _ _ eq_refl _ _ _ ha).
 - match goal with st:positivity_step _ _ _ _ |- _=>rename st into reduced end.
   destruct(nested_restoration_step_drop wfΣ marker owner parameters fresh _ _ _ reduced)
     as[actual[restored[dropped same]]].
   destruct(nested_erasure_step_simulation_size Σ Γ Γ' _ _ _ restored related)
     as[[drop_restored[aligned smaller]]|[next[[step ha] _]]].
   + apply(inner(size child))with(parameters:=parameters).
     * apply nested_drop_step_size with(st:=reduced). congruence.
     * reflexivity.
     * exact(lift_erasure_trans _ _ _ same aligned).
   + exact(ih _ (nsd_reduction _ _ _ _ step) _ _ eq_refl _ _ _ (lift_erasure_trans _ _ _ same ha)).
 - destruct(lift_erasure_up_inv _ _ _ _ related)as[aligned|[r[r'[A'[->hA]]]]].
   + exact(inner(size child) ltac:(cbn;lia) _ _ _ eq_refl aligned).
   + exact(ih _ (nsd_up _ _ _ _ _) _ _ eq_refl _ _ _ hA).
Qed.
Theorem nested_restoration_accessibility Γ source parameters
 (normal:Acc(nested_source_descent Σ)(Γ,nested_restore_marker marker owner parameters source)):
 Acc(nested_source_descent Σ)(Γ,source).
Proof.
 exact(nested_restoration_accessibility_erasure _ _ normal parameters Γ source(lift_erasure_refl _)).
Qed.
End Reflection.

(** Older restorations surround newer ones: omitted parameters of a newly
    introduced marker may themselves contain older markers. *)
Record nested_restoration_entry := {
 restoration_marker_head : inductive;
 restoration_owner_head : inductive;
 restoration_omitted_parameters : list term
}.
Definition nested_restore_markers (entries:list nested_restoration_entry) source :=
 fold_right(fun entry term=>nested_restore_marker entry.(restoration_marker_head)
   entry.(restoration_owner_head)entry.(restoration_omitted_parameters)term)source entries.
Theorem nested_restorations_accessibility {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)entries Γ source
 (fresh:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (normal:Acc(nested_source_descent Σ)(Γ,nested_restore_markers entries source)):
 Acc(nested_source_descent Σ)(Γ,source).
Proof.
 induction fresh;[exact normal|]. apply IHfresh.
 eapply nested_restoration_accessibility with
  (marker:=x.(restoration_marker_head))(owner:=x.(restoration_owner_head))
  (parameters:=x.(restoration_omitted_parameters));eassumption.
Qed.
