(* Distributed under the terms of the MIT license. *)
(** Local inspection of types descends through products and selected head
    reductions only. Deep type certificates retain those head reductions even
    in SProp mode. Thus this relation is accessible without proof-body
    normalization. It excludes recursive visits into inductive arguments and
    lambda bodies, and does not include container openings. *)
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICWfUniverses PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormalRenaming
 PCUICNormalCertificate PCUICNormalComplete PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityNormalizationOrder
 TemplateNestedPositivityNormalization TemplateNestedPositivityHeadNormalization
 PCUICNestedPositivitySourceTyping.
From Stdlib Require Import ssreflect ssrbool Lia Wellfounded.Inclusion.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Local Open Scope type_scope.
Module C:=TypingCertificates.
Set Default Goal Selector "!".
Section TypeDescent.
Context {cf:checker_flags}.
Inductive nested_type_descent (Σ:global_env_ext) : (context*term)->(context*term)->Prop :=
| ntd_product_domain Γ na sa sb A B:
 nested_type_descent Σ(Γ,A)(Γ,tProd na sa sb A B)
| ntd_product_body Γ na sa sb A B:
 nested_type_descent Σ(vass na sa A::Γ,B)(Γ,tProd na sa sb A B)
| ntd_reduction Γ t u: positivity_step Σ Γ t u ->
 nested_type_descent Σ(Γ,u)(Γ,t).
Derive Signature for nested_type_descent.
Lemma nested_type_descent_source Σ child parent:
 nested_type_descent Σ child parent -> nested_source_descent Σ child parent.
Proof. destruct 1;constructor;assumption. Qed.
End TypeDescent.
Section Normalization.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)(injectivity:Property1 Σ)(neutral_heads:DeclarativeNeutralInjectivity Σ)(normalization:C.DeepNormalizationIn Σ).
Lemma nested_type_head_accessible Γ t n s (normal:C.deep_type Σ Γ t n s):
 Acc(fun next source=>∥positivity_step Σ Γ source next∥)t.
Proof.
 unfold C.deep_type in normal. depelim normal.
 unfold C.deep_red_type in normal1. depelim normal1.
 eapply positivity_head_chain_accessible; eassumption.
Qed.
Lemma nested_type_reduct_rank Γ t n s result
 (normal:C.deep_type Σ Γ t n s)(step:positivity_step Σ Γ t result):
 ∑ m,C.deep_type Σ Γ result m s * (PCUICNestedPositivityNormalizationOrder.nf_core_size m=PCUICNestedPositivityNormalizationOrder.nf_core_size n).
Proof.
 destruct(nested_type_as_normal_rank valid injectivity normalization _ _ _ _ normal)
   as[m[nS[term_normal size]]].
 exists m. split;[|exact size].
 eapply PCUICNormalComplete.deep_normal_sort_type;[exact valid|].
 exact(nested_normal_reduct valid injectivity neutral_heads normalization _ _ _ _ _ _ _ term_normal step).
Qed.
Theorem nested_type_normal_accessible Γ t n s (normal:C.deep_type Σ Γ t n s):
 Acc(nested_type_descent Σ)(Γ,t).
Proof.
 remember(PCUICNestedPositivityNormalizationOrder.nf_core_size n)as bound eqn:rank.
 revert Γ t n s normal rank.
 induction bound using lt_wf_ind. intros Γ t n s normal rank.
 pose proof(nested_type_head_accessible _ _ _ _ normal)as head.
 revert n s normal rank.
 induction head as[t children ih]. intros n s normal rank.
 constructor. intros[Δ child]edge. depelim edge.
 - destruct(nested_product_normal_children valid injectivity normalization _ _ _ _ _ _ _ _ normal)
     as[nA[nB[domain[codomain[smaller _]]]]].
   eapply(H(PCUICNestedPositivityNormalizationOrder.nf_core_size nA));[lia|exact domain|reflexivity].
 - destruct(nested_product_normal_children valid injectivity normalization _ _ _ _ _ _ _ _ normal)
     as[nA[nB[domain[codomain[_ smaller]]]]].
   eapply(H(PCUICNestedPositivityNormalizationOrder.nf_core_size nB));[lia|exact codomain|reflexivity].
 - match goal with step:positivity_step _ _ _ _ |- _ =>
     destruct(nested_type_reduct_rank _ _ _ _ _ normal step)as[m[next same]];
     exact(ih _ (sq step) m s next(ltac:(lia))) end.
Qed.
Theorem nested_sorted_type_accessible Γ t s (typed:typing Σ Γ t(tSort s)):
 Acc(nested_type_descent Σ)(Γ,t).
Proof.
 destruct(@C.deep_type_normalization_in _ _ Σ normalization Γ t(tSort s)(Sort.super s)
   typed(type_Sort Σ Γ s(typing_wf_local typed)(typing_wf_sort valid typed)))as[nS[n normal]].
 exact(nested_type_normal_accessible _ _ _ _(PCUICNormalComplete.deep_normal_sort_type valid normal)).
Qed.
End Normalization.

(** Raw lookup may use a completed prefix while the source is typed in its
    checked extension, including the staged arity environment. *)
Lemma nested_type_descent_extension {cf:checker_flags}{gc:GuardChecker}
 (prefix full:global_env_ext)(valid:wf full)(extends_prefix:extends prefix.1 full.1)
 child parent:nested_type_descent prefix child parent -> nested_type_descent full child parent.
Proof.
 destruct prefix as[small u],full as[large v]. intro edge. destruct edge;
 try solve[constructor;assumption].
 apply ntd_reduction. eapply nested_positivity_step_universes.
 eapply weakening_env_positivity_step;eassumption.
Qed.
Theorem nested_type_accessibility_prefix {cf:checker_flags}{gc:GuardChecker}
 (prefix full:global_env_ext)(valid:wf full)(extends_prefix:extends prefix.1 full.1)state:
 Acc(nested_type_descent full)state -> Acc(nested_type_descent prefix)state.
Proof.
 apply Acc_incl. intros child parent edge.
 eapply nested_type_descent_extension;eassumption.
Qed.
