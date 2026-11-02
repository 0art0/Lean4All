(* Distributed under the terms of the MIT license. *)
(** Positivity normalization is interpreted through typed conversion. No
    semantic equation is assumed for an arbitrary untyped reduction. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICOnFreeVars PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityBinderTyping
 PCUICNestedPositivityBinderNormalization.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelGlobal NestedCapturePruning NestedCaptureZeta NestedGenericHeadCaptures
 NestedExpansionNumbering NestedGenericCopyCaptures NestedHeadTranslation.
From Stdlib Require Import ssreflect ssrbool.
Module ModelNestedTypedReduction (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelGlobal.ModelGlobal Z C.
Import L.
Set Default Goal Selector "!".
(** Structural type-let representatives preserve interpretation for every
    assignment, without a typing/normalization/conversion-soundness premise. *)
Lemma nested_type_zeta_interpretation g v : forall t E,
 interp g v E t ≡ interp g v E (capture_type_zeta t).
Proof.
 fix IH 1. intros t E. destruct t; try reflexivity.
 destruct t4; try reflexivity.
 change (interp g v (scons (interp g v E t1) E) t3 ≡
   interp g v E (subst [t1] 0 (capture_type_zeta t3))).
 refine (trans (IH t3 (scons (interp g v E t1) E)) _).
 apply sym. refine (trans (interp_subst g v [t1] 0 (capture_type_zeta t3) E) _).
 apply interp_ext. intro i.
 exact (trans (subst_env_single g v t1 0 E i) (ins_0 (interp g v E t1) E i)).
Qed.
Theorem nested_capture_type_plan_interpretation g v Γ roots protected
 (plan : capture_type_plan Γ roots protected) t : In t roots -> forall E,
 interp g v E t ≡ interp g v (fun i => E (capture_up (ctp_mask _ _ _ plan) i))
   (capture_term (ctp_mask _ _ _ plan) (capture_type_zeta t)).
Proof.
 intros member E. refine (trans (nested_type_zeta_interpretation g v t E) _).
 pose proof (ctp_computed _ _ _ plan) as computed.
 pose proof (capture_prune_valid _ _ _ _ computed) as checked.
 pose proof (proj1 (andb_true_iff _ _) checked) as checks.
 pose proof (proj2 (proj1 (andb_true_iff _ _) (proj1 checks))) as supported.
 assert (present : In (capture_type_zeta t) (capture_type_roots roots)).
 { apply in_map. exact member. }
 pose proof (proj1 (forallb_forall _ _) supported _ present) as support.
 refine (match capture_term_restore _ _ support in _ = result return
   interp g v E result ≡
   interp g v (fun i => E (capture_up (ctp_mask _ _ _ plan) i))
     (capture_term (ctp_mask _ _ _ plan) (capture_type_zeta t))
   with eq_refl => _ end).
 exact (interp_rename g v (capture_up (ctp_mask _ _ _ plan))
   (capture_term (ctp_mask _ _ _ plan) (capture_type_zeta t)) E).
Qed.
(** Whole uniform prefixes are preserved under the computed projection, so
    clients need not assume a separate per-container prefix equation. *)
Theorem nested_capture_type_prefix_interpretation g v Γ roots protected
 (plan : capture_type_plan Γ roots protected) E :
 map (interp g v E) roots ≡
 map (interp g v (fun i => E (capture_up (ctp_mask _ _ _ plan) i)))
   (map (capture_term (ctp_mask _ _ _ plan)) (capture_type_roots roots)).
Proof.
 unfold capture_type_roots. rw !map_map.
 set (left := interp g v E).
 set (right := fun t => interp g v (fun i => E (capture_up (ctp_mask _ _ _ plan) i))
   (capture_term (ctp_mask _ _ _ plan) (capture_type_zeta t))).
 assert (extensional : forall xs, (forall t, In t xs -> left t ≡ right t) ->
   map left xs ≡ map right xs).
 { induction xs as [|t ts IH]; intro same; cbn; [reflexivity|].
   apply fequal2; [apply same; now left|].
   apply IH. intros x member. apply same. now right. }
 apply extensional. intros t member.
 exact (nested_capture_type_plan_interpretation g v Γ roots protected plan t member E).
Qed.
(** Consume the representative plan carried by the actual generic compiler,
    rather than requiring a caller-chosen capture mask or reduction witness. *)
Section GenericCapture.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
 (owner : kername) (md : mutual_inductive_body) (copy : nested_numbered_copy)
 (origin : generic_copy_origin Σ owner md copy) (target : inductive)
 (u : Instance.t) external (protected : nat -> bool)
 (plan : generic_head_capture_plan Σ owner md copy origin target u external protected).
Let representative := ghcp_representatives _ _ _ _ _ _ _ _ _ plan.
Let mask := ctp_mask _ _ _ representative.
Theorem nested_generic_capture_prefix_interpretation g v E :
 map (interp g v E) (generic_head_capture_roots Σ owner md copy origin external) ≡
 map (interp g v (fun i => E (capture_up mask i)))
   (map (capture_term mask)
     (capture_type_roots (generic_head_capture_roots Σ owner md copy origin external))).
Proof. apply nested_capture_type_prefix_interpretation. Qed.
End GenericCapture.
Section Interpretation.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (g : genv)
 (conversion_sound : forall Γ pb t u A, cumulSpec0 typing Σ Γ pb t u A -> Pcm Σ g Γ pb t u A).
Lemma nested_head_reduction_interpretation Γ t u A :
 positivity_reduction Σ Γ t u -> typing Σ Γ t A ->
 forall v E, satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 interp g v E t ≡ interp g v E u.
Proof.
 intros reduced typed v E hv hE.
 destruct (conversion_sound Γ Conv t u A
   (nested_head_reduction_comparison wfΣ hInj hHeads Γ t u reduced A typed)) as [sound].
 exact (sndS (sound v E hv hE)).
Qed.
Lemma nested_binder_reduction_interpretation Γ t u A :
 nested_binder_reduction Σ Γ t u -> typing Σ Γ t A ->
 forall v E, satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 interp g v E t ≡ interp g v E u.
Proof.
 intros reduced typed v E hv hE.
 destruct (conversion_sound Γ Conv t u A
   (nested_binder_reduction_comparison wfΣ hInj hHeads Γ t u reduced A typed)) as [sound].
 exact (sndS (sound v E hv hE)).
Qed.
(* Reduction certificates permit pruning the reduct while preserving the
   interpretation of the original root. This does not require the original
   root to pass the literal lexical capture check. *)
Theorem nested_reduced_capture_interpretation Γ t reduct A roots protected mask :
 positivity_reduction Σ Γ t reduct -> typing Σ Γ t A ->
 capture_prune Γ roots protected = Some mask -> In reduct roots ->
 forall v E, satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 interp g v E t ≡
 interp g v (fun i => E (capture_up mask i)) (capture_term mask reduct).
Proof.
 intros reduced typed computed present v E hv hE.
 eapply trans; [exact (nested_head_reduction_interpretation Γ t reduct A reduced typed v E hv hE)|].
 pose proof (capture_prune_valid Γ roots protected mask computed) as checked.
 pose proof (proj1 (andb_true_iff _ _) checked) as checks.
 pose proof (proj2 (proj1 (andb_true_iff _ _) (proj1 checks))) as roots_supported.
 pose proof (proj1 (forallb_forall (on_free_vars (capture_selected mask)) roots)
   roots_supported reduct present) as supported.
 refine (match capture_term_restore mask reduct supported in _ = result return
   interp g v E result ≡ interp g v (fun i => E (capture_up mask i)) (capture_term mask reduct)
   with eq_refl => _ end).
 exact (interp_rename g v (capture_up mask) (capture_term mask reduct) E).
Qed.
Lemma nested_uniform_prefix_interpretation Γ actual formal :
 All2 (positivity_red Σ Γ) actual formal ->
 All (fun t => ∑ A, typing Σ Γ t A) actual ->
 forall v E, satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 map (interp g v E) actual ≡ map (interp g v E) formal.
Proof.
 intros reduced. induction reduced as [|t u ts us step steps IH]; intros typed v E hv hE.
 - reflexivity.
 - inversion typed as [|? ? [A ht] rest]; subst. cbn. apply fequal2.
   + exact (nested_head_reduction_interpretation Γ t u A step ht v E hv hE).
   + exact (IH rest v E hv hE).
Qed.
End Interpretation.

Theorem nested_modeled_binder_reduction {cf : checker_flags} (Σ : global_env_ext)
 (wfΣ : wf Σ) (modeled : env_model Σ.1)
 (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) Γ t u A :
 nested_binder_reduction Σ Γ t u -> typing Σ Γ t A ->
 forall v E, satisfies v (global_ext_constraints Σ) ->
 sat_ctx (genv_of Σ.1.(declarations)) v E Γ ->
 interp (genv_of Σ.1.(declarations)) v E t ≡ interp (genv_of Σ.1.(declarations)) v E u.
Proof.
 destruct Σ as [base universes]. cbn in *.
 apply (nested_binder_reduction_interpretation (Σ:=(base,universes)) wfΣ hInj hHeads _
   (sound_in base universes base modeled wfΣ eq_refl).2).
Qed.
End ModelNestedTypedReduction.
