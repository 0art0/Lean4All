(* Distributed under the terms of the MIT license. *)
(** Positivity normalization is interpreted through typed conversion. No
    semantic equation is assumed for an arbitrary untyped reduction. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityBinderTyping
 PCUICNestedPositivityBinderNormalization.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelGlobal.
From Stdlib Require Import ssreflect.
Module ModelNestedTypedReduction (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelGlobal.ModelGlobal Z C.
Import L.
Set Default Goal Selector "!".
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
