(* Distributed under the terms of the MIT license. *)
(** Higher-order parameter descent for applications to fresh bound variables.
    Function normalization retains the eta application as a smaller child.
    Conversion transports that bound from the weak-head function to the
    original actual parameter. For SProp functions the decreasing measure is
    the proposition's product structure; it does not assert head termination
    of proof bodies.

    Finite residual paths preserve the bound through reduction, conversion,
    weakening, and repeated fresh applications. Typed beta expansions include
    identity and constant functions applied to supplied arguments. A frontier containing an application is
    accessible under the existing kernel contract. This is one component of
    container-opening termination, not a proof for arbitrary supplied
    arguments or for the complete opening relation. *)
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICLiftSubst PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormalRenaming PCUICNormalCertificate
 PCUICNormalComplete PCUICNormalSound PCUICNormalInjectivity PCUICNormalComparisonInduction
 PCUICNormalComparisonSteps PCUICComputationalNormalComparison PCUICComputationalNormalSound.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityParameterDescent
 PCUICPositivityTypedReduction PCUICNestedPositivitySourceNormalization PCUICNestedPositivityNormalizationOrder
 TemplateDirectKernelEnvironment.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Module C:=TypingCertificates.
Section HigherOrder.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)(injectivity:Property1 Σ)
 (normalization:C.DeepNormalizationIn Σ)(comparison:DeclarativeComparisonInjectivity Σ).
Lemma nested_normal_rank_retype Γ f n T nT s U
 (normal:C.deep_normal Σ Γ f n T nT s)(typed:typing Σ Γ f U):
 ∑ m nU su, C.deep_normal Σ Γ f m U nU su * (nf_size m=nf_size n).
Proof.
 destruct(annotated_typing_boundary(wfΣ:=valid)typed)as[su sorted].
 destruct(@C.deep_type_normalization_in _ _ Σ normalization _ _ _ _ typed sorted)
   as[nU[m retyped]].
 exists m,nU,su. split;[exact retyped|].
 pose proof(C.deep_normal_soundness Σ _ _ _ _ _ _ normal)as original.
 pose proof(C.deep_type_has_type Σ _ _ _ _(C.deep_normal_boundary Σ _ _ _ _ _ _ normal))as original_sorted.
 pose proof(ComputationalSoundness.typing_types_comparison valid original typed original_sorted)as types.
 symmetry. apply(nested_nf_eqb_size Σ).
 eapply(PCUICNormalComplete.comparison_complete_observe valid normalization injectivity
   (joint_steps_certified_neutral_app valid normalization injectivity comparison)).
 - exact types.
 - apply cumul_Refl. exact original.
 - exact normal.
 - exact retyped.
Qed.

(** Conversion changes syntax and cached annotations without changing the
    normal-form rank. This also covers supplied arguments that compute to
    the canonical fresh variables used by function certificates. *)
Lemma nested_normal_rank_conversion Γ f g T n A nA s
 (normal:C.deep_normal Σ Γ f n A nA s)
 (converted:cumulSpec0 typing Σ Γ Conv f g T):
 ∑ m nB, C.deep_normal Σ Γ g m A nB s * (nf_size m=nf_size n).
Proof.
 pose proof(C.deep_normal_soundness Σ _ _ _ _ _ _ normal)as typed.
 pose proof(C.deep_type_has_type Σ _ _ _ _(C.deep_normal_boundary Σ _ _ _ _ _ _ normal))as sorted.
 pose proof(conversion_retype valid converted typed)as retyped.
 pose proof(cumul_typing valid _ _ _ _ _ retyped).2 as target_typed.
 destruct(@C.deep_type_normalization_in _ _ Σ normalization _ _ _ _ target_typed sorted)
   as[nB[m target_normal]].
 exists m,nB. split;[exact target_normal|].
 symmetry. apply(nested_nf_eqb_size Σ).
 exact(PCUICNormalComplete.deep_normal_comparison_complete valid normalization injectivity
   (joint_steps_certified_neutral_app valid normalization injectivity comparison)
   _ _ _ _ _ _ _ _ _ _ normal target_normal retyped).
Qed.
Lemma nested_term_below_conversion Γ f g T bound
 (below:nested_term_below(Σ:=Σ)Γ f bound)
 (converted:cumulSpec0 typing Σ Γ Conv f g T):
 nested_term_below(Σ:=Σ)Γ g bound.
Proof.
 destruct below as[n[A[nA[s[normal smaller]]]]].
 destruct(nested_normal_rank_conversion _ _ _ _ _ _ _ _ normal converted)
   as[m[nB[target size]]].
 exists m,A,nB,s. split;[exact target|lia].
Qed.

Lemma nested_fresh_application_rank Γ f na sa sb A B n nT s
 (normal:C.deep_normal Σ Γ f n(tProd na sa sb A B)nT s):
 nested_term_below(Σ:=Σ)(Γ,,vass na sa A)
   (tApp na sa sb(lift0 1 A)(lift 1 1 B)(lift0 1 f)(tRel 0))(nf_size n).
Proof.
 pose proof(C.deep_normal_soundness Σ _ _ _ _ _ _ normal)as typed.
 pose proof(C.deep_type_has_type Σ _ _ _ _(C.deep_normal_boundary Σ _ _ _ _ _ _ normal))as sorted.
 pose proof(ComputationalComparison.comp_eta_expansion_typing valid sorted typed)as applied.
 pose proof(inversion_Prod_codom sorted)as codomain.
 destruct(@C.deep_type_normalization_in _ _ Σ normalization _ _ _ _ applied codomain)
   as[mB[m application]].
 unfold C.deep_normal in normal. depelim normal.
 2:{ unfold C.deep_type in normal. depelim normal.
     rename normal1 into reducing. rename normal2 into head.
     unfold C.deep_red_type in reducing. depelim reducing.
     unfold C.whred in reducing1. depelim reducing1.
     - unfold C.deep_type_whnf in head. depelim head.
       + apply PCUICNormalComplete.normal_sort_eqb_prop_l in e.
         assert(proof_sort:sb=sSProp)by(destruct sa,sb;cbn in e;congruence).
         subst sb. exists(nfProof nB),B,nB,sSProp. split.
         * apply C.dn_normal_proof;assumption.
         * cbn[nf_size];lia.
       + exfalso. now eapply deep_whne_not_product.
     - exfalso. eapply(PCUICNormalComplete.deep_whnf_nostep valid normalization injectivity).
       + apply C.dn_whnf_prod.
       + exact reducing1_1. }
 rename normal1 into type_reduces. rename normal2 into term_reduces. rename normal3 into head.
 unfold C.deep_red_type in type_reduces. depelim type_reduces.
 unfold C.whred in type_reduces1. depelim type_reduces1.
 - unfold C.deep_normal_whnf in head. depelim head;try contradiction;try discriminate.
   unfold C.deep_red_term in term_reduces. depelim term_reduces.
   pose proof(eta_application_head_conversion valid codomain c0)as converted.
   pose proof(PCUICNormalComplete.deep_normal_comparison_complete valid normalization injectivity
     (joint_steps_certified_neutral_app valid normalization injectivity comparison)
     _ _ _ _ _ _ _ _ _ _ application head3 converted)as equal.
   exists m,B,mB,sb. split;[exact application|].
   pose proof(nested_nf_eqb_size Σ _ _ equal)as size. cbn[nf_size];lia.
 - exfalso. eapply(PCUICNormalComplete.deep_whnf_nostep valid normalization injectivity).
   + apply C.dn_whnf_prod.
   + exact type_reduces1_1.
Qed.
Lemma nested_fresh_application_below Γ f na sa sb A B bound
 (below:nested_term_below(Σ:=Σ)Γ f bound)
 (typed:typing Σ Γ f(tProd na sa sb A B)):
 nested_term_below(Σ:=Σ)(Γ,,vass na sa A)
   (tApp na sa sb(lift0 1 A)(lift 1 1 B)(lift0 1 f)(tRel 0))bound.
Proof.
 destruct below as[n[T[nT[s[normal smaller]]]]].
 destruct(nested_normal_rank_retype _ _ _ _ _ _ _ normal typed)as[m[nU[su[retyped size]]]].
 destruct(nested_fresh_application_rank _ _ _ _ _ _ _ _ _ _ retyped)
   as[k[V[nV[sv[application decreased]]]]].
 exists k,V,nV,sv. split;[exact application|lia].
Qed.
End HigherOrder.

(** Residuals may reduce, convert, move under local binders, or consume fresh bound
    variables. The application constructor does not cover arbitrary supplied
    arguments: their substitution may activate further computation. *)
Section Residual.
Context {cf:checker_flags}{gc:GuardChecker}(Σ:global_env_ext).
Inductive nested_parameter_residual : context -> term -> context -> term -> Type :=
| npr_refl Γ f : nested_parameter_residual Γ f Γ f
| npr_reduction Γ f Δ t result :
    nested_parameter_residual Γ f Δ t -> positivity_reduction Σ Δ t result ->
    nested_parameter_residual Γ f Δ result
| npr_conversion Γ f Δ t result T :
    nested_parameter_residual Γ f Δ t -> cumulSpec0 typing Σ Δ Conv t result T ->
    nested_parameter_residual Γ f Δ result
| npr_lift Γ f Δ t Ξ :
    nested_parameter_residual Γ f Δ t -> wf_local Σ(Δ,,,Ξ) ->
    nested_parameter_residual Γ f(Δ,,,Ξ)(lift0 #|Ξ| t)
| npr_application Γ f Δ t na sa sb A B :
    nested_parameter_residual Γ f Δ t -> typing Σ Δ t(tProd na sa sb A B) ->
    nested_parameter_residual Γ f(Δ,,vass na sa A)
      (tApp na sa sb(lift0 1 A)(lift 1 1 B)(lift0 1 t)(tRel 0)).
(** One frontier crossing consumes a fresh variable; either side may contain
    any finite residual path. This groups nondecreasing reductions and lifts
    with a genuinely decreasing application. *)
Inductive nested_parameter_application_frontier :
 (context * term) -> (context * term) -> Type :=
| npaf_intro Γ f Δ t Ξ result na sa sb A B :
    nested_parameter_residual Γ f Δ t ->
    typing Σ Δ t(tProd na sa sb A B) ->
    nested_parameter_residual (Δ,,vass na sa A)
      (tApp na sa sb(lift0 1 A)(lift 1 1 B)(lift0 1 t)(tRel 0)) Ξ result ->
    nested_parameter_application_frontier(Ξ,result)(Γ,f).
End Residual.
Derive Signature for nested_parameter_application_frontier.

Section ResidualRank.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)(injectivity:Property1 Σ)
 (normalization:C.DeepNormalizationIn Σ)(comparison:DeclarativeComparisonInjectivity Σ).
(** A typed finite reduction can also be traversed backwards for rank
    purposes. This proves provenance for supplied beta redexes without
    changing the operational checker or assuming their result is fresh. *)
Lemma nested_parameter_residual_expansion Γ f Δ source result T
 (residual:nested_parameter_residual Σ Γ f Δ result)
 (reduces:positivity_reduction Σ Δ source result)
 (typed:typing Σ Δ source T):
 nested_parameter_residual Σ Γ f Δ source.
Proof.
 induction reduces in residual,typed|-*.
 - exact residual.
 - destruct(positivity_step_typing valid injectivity (comparison_neutral_injectivity comparison) _ _ _ p _ typed)as[next converted].
   eapply npr_conversion;[exact(IHreduces residual next)|].
   now apply cumul_Sym.
Qed.

Lemma nested_parameter_residual_identity_application Γ f Δ na sa A arg T
 (residual:nested_parameter_residual Σ Γ f Δ arg)
 (typed:typing Σ Δ
   (tApp na sa sa A(lift0 1 A)(tLambda na sa sa A(lift0 1 A)(tRel 0))arg)T):
 nested_parameter_residual Σ Γ f Δ
   (tApp na sa sa A(lift0 1 A)(tLambda na sa sa A(lift0 1 A)(tRel 0))arg).
Proof.
 eapply nested_parameter_residual_expansion;[exact residual| |exact typed].
 pose proof(pos_beta Σ Δ na sa sa A(lift0 1 A)na sa sa A(lift0 1 A)(tRel 0)arg)as beta.
 change(positivity_step Σ Δ
   (tApp na sa sa A(lift0 1 A)(tLambda na sa sa A(lift0 1 A)(tRel 0))arg)
   (lift0 0 arg))in beta.
 rw lift0_id in beta.
 eapply pos_red_step;[exact beta|apply pos_red_refl].
Qed.

Lemma nested_parameter_residual_constant_application Γ f Δ na sa sb A B value arg T
 (residual:nested_parameter_residual Σ Γ f Δ value)
 (typed:typing Σ Δ
   (tApp na sa sb A B(tLambda na sa sb A B(lift0 1 value))arg)T):
 nested_parameter_residual Σ Γ f Δ
   (tApp na sa sb A B(tLambda na sa sb A B(lift0 1 value))arg).
Proof.
 eapply nested_parameter_residual_expansion;[exact residual| |exact typed].
 pose proof(pos_beta Σ Δ na sa sb A B na sa sb A B(lift0 1 value)arg)as beta.
 change(positivity_step Σ Δ
   (tApp na sa sb A B(tLambda na sa sb A B(lift0 1 value))arg)
   (subst[arg]0(lift0(#|[arg]|+0)value)))in beta.
 rw simpl_subst // lift0_id in beta.
 eapply pos_red_step;[exact beta|apply pos_red_refl].
Qed.

Lemma nested_parameter_residual_below Γ f Δ target bound
 (residual:nested_parameter_residual Σ Γ f Δ target):
 nested_term_below(Σ:=Σ)Γ f bound -> nested_term_below(Σ:=Σ)Δ target bound.
Proof.
 induction residual;intro below.
 - exact below.
 - eapply nested_term_below_reduction;[exact valid|exact injectivity|exact(comparison_neutral_injectivity comparison)|exact normalization|eassumption|].
   now apply IHresidual.
 - eapply nested_term_below_conversion;[exact valid|exact injectivity|exact normalization|exact comparison| |eassumption].
   now apply IHresidual.
 - eapply nested_term_below_lift;[exact valid|eassumption|]. now apply IHresidual.
 - eapply nested_fresh_application_below;[exact valid|exact injectivity|exact normalization|exact comparison| |eassumption].
   now apply IHresidual.
Qed.
Lemma nested_parameter_application_frontier_rank Γ f Δ target n T nT s
 (normal:C.deep_normal Σ Γ f n T nT s)
 (frontier:nested_parameter_application_frontier Σ(Δ,target)(Γ,f)):
 nested_term_below(Σ:=Σ)Δ target(nf_size n).
Proof.
 depelim frontier.
 assert(below:nested_term_below(Σ:=Σ)Γ f(S(nf_size n))).
 { exists n,T,nT,s. split;[exact normal|lia]. }
 pose proof(nested_parameter_residual_below _ _ _ _ _ n0 below)as before.
 destruct before as[m[U[nU[su[certificate smaller]]]]].
 destruct(nested_normal_rank_retype valid injectivity normalization comparison
   _ _ _ _ _ _ _ certificate t0)as[k[nV[sv[retyped size]]]].
 destruct(nested_fresh_application_rank valid injectivity normalization comparison
   _ _ _ _ _ _ _ _ _ _ retyped)as[l[V[nW[sw[application decreased]]]]].
 eapply nested_parameter_residual_below;[exact n1|].
 exists l,V,nW,sw. split;[exact application|lia].
Qed.

Theorem nested_parameter_application_frontier_accessible Γ f n T nT s
 (normal:C.deep_normal Σ Γ f n T nT s):
 Acc(fun child parent=>∥nested_parameter_application_frontier Σ child parent∥)(Γ,f).
Proof.
 remember(nf_size n)as rank eqn:size.
 revert Γ f n T nT s normal size.
 induction rank using lt_wf_ind.
 intros Γ f n T nT s normal size. constructor. intros[Δ target][frontier].
 destruct(nested_parameter_application_frontier_rank _ _ _ _ _ _ _ _ normal frontier)
   as[m[U[nU[su[certificate smaller]]]]].
 eapply H;[rw size;exact smaller|exact certificate|reflexivity].
Qed.
End ResidualRank.

Theorem nested_typed_higher_order_parameter_rank
 {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)(assumptions:direct_kernel_assumptions)
 Γ ind u args T count index parameter
 (typed:typing Σ Γ(tInd ind u args)T)
 (selected:nth_error(List.rev(firstn count args))index=Some parameter):
 ∥∑ n nT s, C.deep_normal Σ Γ(tInd ind u args)n T nT s *
   (forall Δ target,nested_parameter_residual Σ Γ parameter Δ target ->
    nested_term_below(Σ:=Σ)Δ target(nf_size n))∥.
Proof.
 destruct(kernel_injectivity assumptions Σ valid)as[injectivity].
 destruct(kernel_normalization assumptions Σ valid)as[normalization].
 destruct(kernel_comparison assumptions Σ valid)as[comparison].
 destruct(annotated_typing_boundary(wfΣ:=valid)typed)as[s sorted].
 destruct(@C.deep_type_normalization_in _ _ Σ normalization _ _ _ _ typed sorted)
   as[nT[n normal]].
 apply sq. exists n,nT,s. split;[exact normal|]. intros Δ target residual.
 eapply nested_parameter_residual_below;[exact valid|exact injectivity|exact normalization|exact comparison|exact residual|].
 pose proof(nested_inductive_term_children valid injectivity (comparison_neutral_injectivity comparison) normalization comparison
   _ _ _ _ _ _ _ _ normal)as children.
 exact(All_nth_error _ _ _ _ _ (All_rev _ _ _ (All_firstn children))selected).
Qed.

Corollary nested_typed_parameter_application_frontier_accessible
 {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)(assumptions:direct_kernel_assumptions)
 Γ f T(typed:typing Σ Γ f T):
 Acc(fun child parent=>∥nested_parameter_application_frontier Σ child parent∥)(Γ,f).
Proof.
 destruct(kernel_injectivity assumptions Σ valid)as[injectivity].
 destruct(kernel_normalization assumptions Σ valid)as[normalization].
 destruct(kernel_comparison assumptions Σ valid)as[comparison].
 destruct(annotated_typing_boundary(wfΣ:=valid)typed)as[s sorted].
 destruct(@C.deep_type_normalization_in _ _ Σ normalization _ _ _ _ typed sorted)
   as[nT[n normal]].
 exact(nested_parameter_application_frontier_accessible valid injectivity normalization comparison
   _ _ _ _ _ _ normal).
Qed.
