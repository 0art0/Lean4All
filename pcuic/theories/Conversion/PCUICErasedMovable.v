(* Distributed under the terms of the MIT license. *)
(** Movability read on the erasure: the three obligations of TO_REVIEW
    note 150, proved before any definition changes.

    A1 [app_annotations_chain]: two typed applications of the same head to
    the same argument, as types, are related by a chain whatever their
    stored annotations are. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICClosedTyp PCUICLiftSubst PCUICUnivSubst
  PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAnnotatedSpine
  PCUICAnnotatedTypingBoundary PCUICSubstitution PCUICSubslet PCUICTelescopeWf
  PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICDeepNormalDeterminism PCUICNormalSyntax PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICChainCollapse PCUICQuotReductRetyping.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Section ErasedMovable.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

(** Obligation A1.  The two products are both types of the head, so they are
    chain related ([typing_unique]); [conv_app_step] then compares the two
    nodes at the left codomain, and [conversion_retype] at the given sort. *)
Lemma app_annotations_conv Γ na sA sB A B na' sA' sB' A' B' f a s :
  Σ ;;; Γ |- tApp na sA sB A B f a : tSort s ->
  Σ ;;; Γ |- tApp na' sA' sB' A' B' f a : tSort s ->
  convSpec0 typing Σ Γ (tApp na sA sB A B f a) (tApp na' sA' sB' A' B' f a) (tSort s).
Proof.
  intros h h'.
  destruct (inversion_App_parts h) as [_ [_ [hf ha]]].
  destruct (inversion_App_parts h') as [_ [_ [hf' _]]].
  pose proof (conv_app_step wfΣ hNorm hInj (na'' := na') h hf'
    (typing_unique wfΣ Γ f _ _ hf hf')
    (conv_Refl typing Σ Γ _ _ hf) (conv_Refl typing Σ Γ _ _ ha)) as c.
  exact (conversion_retype wfΣ c h).
Qed.

Lemma app_annotations_chain Γ na sA sB A B na' sA' sB' A' B' f a s s' :
  Σ ;;; Γ |- tApp na sA sB A B f a : tSort s ->
  Σ ;;; Γ |- tApp na' sA' sB' A' B' f a : tSort s' ->
  Chain Σ Γ (tApp na sA sB A B f a) (tApp na' sA' sB' A' B' f a).
Proof.
  intros h h'.
  destruct (inversion_App_parts h) as [_ [_ [hf ha]]].
  destruct (inversion_App_parts h') as [_ [_ [hf' _]]].
  pose proof (conv_app_step wfΣ hNorm hInj (na'' := na') h hf'
    (typing_unique wfΣ Γ f _ _ hf hf')
    (conv_Refl typing Σ Γ _ _ hf) (conv_Refl typing Σ Γ _ _ ha)) as c.
  exact (chain_of_conv (conversion_retype wfΣ c h)).
Qed.

End ErasedMovable.
End AbstractPositivity.
