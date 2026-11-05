(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Typing and head-exposure lemmas shared by direct checking *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping
  PCUICWfUniverses PCUICClosedTyp PCUICConversionChain PCUICCtxInst.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICChainCollapse PCUICDeepNormal PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComplete PCUICComputationalNormalComparison
  PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionComplete
  TemplateBidirectional TemplateAnnotationSearch.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Local Abbreviation whnf := PCUICDeepNormal.whnf.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section SortCompleteness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (normalize : annotated_head_exposure (Σ)).

(** The exposure certificate of a type that is already weak-head normal. *)
Lemma exposure_refl Γ A :
  forall s, typing Σ Γ A (tSort s) ->
    typing Σ Γ A (tSort s) * cumulSpec0 typing Σ Γ Conv A A (tSort s).
Proof. intros s hA. exact (hA, cumul_Refl typing Σ Γ Conv A (tSort s) hA). Qed.

(** Retype a term along an exposure of its type. *)
Lemma exposed_transport_cert {Γ t A X} (ht : typing Σ Γ t A)
    (convs : forall s, typing Σ Γ A (tSort s) ->
      typing Σ Γ X (tSort s) * cumulSpec0 typing Σ Γ Conv A X (tSort s)) :
    typing Σ Γ t X.
Proof.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) ht) as [s hA].
  destruct (convs s hA) as [hX conv].
  eapply type_Conv; [exact ht|exact hX|exact conv].
Qed.
End SortCompleteness.

Section HeadAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ) (normalize : annotated_head_exposure (Σ)).

(** Uniqueness relates the two assigned types by a chain of conversions and
    lifts.  When neither weak-head form is a lift, the chain collapses to an
    agreement of their weak-head constructors.  (Without that premise the
    statement is false: [t : nat] and [t : tUp Set Type1 nat].) *)
Lemma inferred_type_head_agreement {Γ t I E X}
    (inferred : typing Σ Γ t I) (assigned : typing Σ Γ t E)
    (convs : forall s, typing Σ Γ I (tSort s) ->
      typing Σ Γ X (tSort s) * cumulSpec0 typing Σ Γ Conv I X (tSort s))
    (normal : TypingCertificates.whnf Σ Γ X)
    (expected_normal : TypingCertificates.whnf Σ Γ E)
    (core : PCUICChainCollapse.lift_core X = X)
    (expected_core : PCUICChainCollapse.lift_core E = E) : deep_type_ctor_agree Σ Γ Conv E X.
Proof.
  pose proof (hX := exposed_transport_cert wfΣ inferred convs).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) assigned) as [s hE].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hX) as [sX hXs].
  exact (PCUICChainCollapse.chain_ctor_agree wfΣ hNorm hInj hE hXs expected_normal normal
    expected_core core (typing_unique wfΣ Γ t E X assigned hX)).
Qed.

(** A function's inferred head is a product even if its initially inferred
    type differs from the product supplied by declarative typing. *)
Lemma inferred_product_head {Γ t I na sA sB A B X}
    (inferred : typing Σ Γ t I)
    (assigned : typing Σ Γ t (tProd na sA sB A B))
    (convs : forall s, typing Σ Γ I (tSort s) ->
      typing Σ Γ X (tSort s) * cumulSpec0 typing Σ Γ Conv I X (tSort s))
    (normal : TypingCertificates.whnf Σ Γ X)
    (core : PCUICChainCollapse.lift_core X = X) :
    {na' & {sA' & {sB' & {A' & {B' & X = tProd na' sA' sB' A' B'}}}}}.
Proof.
  pose proof (agreement := inferred_type_head_agreement inferred assigned convs normal
    (TypingCertificates.dn_whnf_prod Σ Γ na sA sB A B) core eq_refl).
  destruct (deep_product_agreement_left agreement) as [na' [sA' [sB' [A' [B' [shape rest]]]]]].
  now exists na', sA', sB', A', B'.
Qed.
End HeadAgreement.
