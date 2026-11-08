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
 PCUICNestedPositivitySourceTyping PCUICNestedPositivityTypedAbstraction.
From MetaRocq.SafeChecker Require PCUICNestedPositivityTypedSourceNormalization PCUICPositivityTypedReduction.
From MetaRocq.PCUIC Require PCUICAnnotatedSpine PCUICTelescopeWf PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction.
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
 nested_type_descent Σ(Γ,u)(Γ,t)
| ntd_up Γ s s' A:
 nested_type_descent Σ(Γ,A)(Γ,tUp s s' A).
Derive Signature for nested_type_descent.
Lemma nested_type_descent_source Σ child parent:
 nested_type_descent Σ child parent -> nested_source_descent Σ child parent.
Proof. destruct 1;[apply nsd_product_domain|apply nsd_product_body|apply nsd_reduction;assumption|apply nsd_up]. Qed.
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
(** A sorted type stays sorted along the type descent, so its type
    descent is part of the typed source descent. *)
Lemma nested_type_descent_sorted Γ t s Δ child
 (typed:typing Σ Γ t(tSort s))(edge:nested_type_descent Σ(Δ,child)(Γ,t)):
 ∥∑ s',typing Σ Δ child(tSort s')∥.
Proof.
 depelim edge.
 - apply sq. eexists. exact(unlift_TypUniv(PCUICAnnotatedSpine.annotated_prod_decl typed)).
 - apply sq. eexists. exact(PCUICTelescopeWf.inversion_Prod_codom typed).
 - apply sq. eexists. exact(PCUICPositivityTypedReduction.positivity_step_typing valid injectivity neutral_heads normalization _ _ _ ltac:(eassumption) _ typed).1.
 - apply sq. eexists. exact(PCUICConversionBoundary.inversion_tUp typed).1.
Qed.
Theorem nested_sorted_type_accessible(comparison:PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ) Γ t s
 (typed:typing Σ Γ t(tSort s)):
 Acc(nested_type_descent Σ)(Γ,t).
Proof.
 pose proof(PCUICNestedPositivityTypedSourceNormalization.nested_typed_source_accessible
   valid injectivity normalization comparison _ _ _ typed) as accessible.
 remember(Γ,t) as state eqn:same. revert Γ t s typed same.
 induction accessible as [state _ ih]. intros Γ t s typed same. subst state.
 constructor. intros [Δ child] edge.
 destruct(nested_type_descent_sorted _ _ _ _ _ typed edge) as [[s' child_typed]].
 eapply ih; [|exact child_typed|reflexivity].
 split; [exact(nested_type_descent_source _ _ _ edge)|].
 apply sq. exists(tSort s),(Sort.super s). split; [split; [exact typed|]|].
 - exact(type_Sort Σ Γ s(typing_wf_local typed)(typing_wf_sort valid typed)).
 - destruct s; cbn; discriminate.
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
