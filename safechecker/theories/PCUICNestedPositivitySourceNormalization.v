(* Distributed under the terms of the MIT license. *)
(** Structural source descent decreases normal-form size in both Prop and
    SProp modes. An SProp lambda uses the retained normal product type to bound
    its domain and proof body; a nonproof lambda uses eta contraction.
    Head reductions preserve the rank. Their accessibility is currently
    derived only in Prop mode, because proof certificates do not retain a
    head-reduction chain. Thus hereditary source accessibility below still
    requires Prop mode. Instantiated symbolic-field inspection is separate. *)
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICWfUniverses PCUICSigmaCalculus PCUICAnnotatedSpine PCUICLiftSubst PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSyntax PCUICNormalForms PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete PCUICNormalSound PCUICNormalRenaming PCUICNormalComparisonInduction PCUICComputationalNormalSound.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityNormalizationOrder TemplateNestedPositivityHeadNormalization TemplateNestedPositivityNormalization PCUICPositivityReduce.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Module C:=TypingCertificates.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Normalization.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)(hNorm:C.DeepNormalizationIn Σ)
 (hCompare:DeclarativeComparisonInjectivity Σ).
Lemma nested_lambda_domain_rank Γ na sa sb A B b na' sa' sb' A' B' s nA
 (typed:typing Σ Γ (tLambda na sa sb A B b) (tProd na' sa' sb' A' B'))
 (sorted:typing Σ Γ (tProd na' sa' sb' A' B') (tSort s))
 (normal:C.deep_type Σ Γ A' nA sa') :
 ∑ n nS, C.deep_normal Σ Γ A n (tSort sa) nS (Sort.super sa) * (nf_size n=nf_size nA).
Proof.
 destruct(ComputationalSoundness.annotated_lambda_parts typed) as [dom [cod body]].
 pose proof(ComputationalSoundness.annotated_lambda_principal_typing typed) as principal.
 assert(principal_sorted:typing Σ Γ (tProd na sa sb A B) (tSort(Sort.sort_of_product sa sb))).
 { apply type_Prod; assumption. }
 pose proof(ComputationalSoundness.typing_types_comparison wfΣ typed principal sorted) as products.
 pose proof(property1_product_injective hInj _ _ _ _ _ _ _ _ _ _ _ _ _ _ sorted principal_sorted products) as agreement.
 destruct agreement as [_ [_ [_ [_ [_ [domains _]]]]]].
 pose proof(unlift_TypUniv dom) as dom_typed.
 pose proof(type_Sort Σ Γ sa (typing_wf_local dom_typed) (typing_wf_sort wfΣ dom_typed)) as dom_sorted.
 destruct(@C.deep_type_normalization_in _ _ Σ hNorm _ _ _ _ dom_typed dom_sorted) as [nS [n norm]].
 exists n,nS. split; [exact norm|].
 symmetry. apply(nested_nf_eqb_size Σ).
 eapply(PCUICNormalComplete.type_comparison_complete_of_conversion wfΣ hNorm hInj
   (joint_steps_certified_neutral_app wfΣ hNorm hInj hCompare) domains);
   [exact normal|exact(PCUICNormalComplete.deep_normal_sort_type wfΣ norm)].
Qed.

Definition nested_term_below Γ t bound :=
 ∑ n A nA s, C.deep_normal Σ Γ t n A nA s * (nf_size n<bound).
Lemma nested_lambda_not_ind Γ na sa sb A B b ind u args
 (typed:typing Σ Γ (tLambda na sa sb A B b) (tInd ind u args)) : False.
Proof.
 destruct(ComputationalSoundness.annotated_lambda_parts typed) as [dom [cod body]].
 pose proof(ComputationalSoundness.annotated_lambda_principal_typing typed) as principal.
 assert(sorted:typing Σ Γ (tProd na sa sb A B) (tSort(Sort.sort_of_product sa sb))).
 { apply type_Prod;assumption. }
 destruct(annotated_typing_boundary (wfΣ:=wfΣ) typed) as [s ind_sorted].
 pose proof(ComputationalSoundness.typing_types_comparison wfΣ principal typed sorted) as types.
 pose proof(hInj Γ Conv _ _ _ _ _ (C.dn_whnf_prod _ _ _ _ _ _ _)
   (C.dn_whnf_ind _ _ _ _ _) sorted ind_sorted types) as agreement.
 destruct(deep_product_agreement_left agreement) as [na' [sa' [sb' [A' [B' [impossible _]]]]]].
 discriminate impossible.
Qed.
(** An erased proof still retains the normal form of its proposition. For a
    lambda this proposition is a product, whose domain and codomain bound the
    recursive visits even when the body itself inhabits SProp. *)
Lemma nested_lambda_proof_children Γ na sa sb A B b T nT
 (typed:typing Σ Γ(tLambda na sa sb A B b)T)
 (normal:C.deep_type Σ Γ T nT sSProp):
 nested_term_below Γ A(nf_size(nfProof nT)) *
 (∑ Δ,nested_term_below Δ b(nf_size(nfProof nT))).
Proof.
 destruct(ComputationalSoundness.annotated_lambda_parts typed)as[dom[cod body]].
 pose proof(ComputationalSoundness.annotated_lambda_principal_typing typed)as principal.
 pose proof(C.deep_type_has_type Σ _ _ _ _ normal)as sorted.
 pose proof(ComputationalSoundness.typing_types_comparison wfΣ typed principal sorted)as types.
 pose proof(cumul_typing wfΣ _ _ _ _ _ types).2 as principal_sorted.
 pose proof(type_Sort Σ Γ sSProp(typing_wf_local principal_sorted)
   (typing_wf_sort wfΣ principal_sorted))as sort_sorted.
 destruct(@C.deep_type_normalization_in _ _ Σ hNorm _ _ _ _ principal_sorted sort_sorted)
   as[nSort[nProd principal_normal]].
 pose proof(PCUICNormalComplete.deep_normal_sort_type wfΣ principal_normal)as product_normal.
 assert(size:nf_size nT=nf_size nProd).
 { apply(nested_nf_eqb_size Σ).
   eapply(PCUICNormalComplete.type_comparison_complete_of_conversion wfΣ hNorm hInj
     (joint_steps_certified_neutral_app wfΣ hNorm hInj hCompare)types);eassumption. }
 unfold C.deep_type in product_normal. depelim product_normal.
 rename product_normal1 into reducing. rename product_normal2 into head.
 unfold C.deep_red_type in reducing. depelim reducing.
 unfold C.whred in reducing1. depelim reducing1.
 - unfold C.deep_type_whnf in head. depelim head.
   + apply PCUICNormalComplete.normal_sort_eqb_prop_l in e.
     assert(proof_sort:sb=sSProp)by(destruct sa,sb;cbn in e;congruence).
     subst sb.
     destruct(nested_type_as_normal_rank wfΣ hInj hNorm _ _ _ _ head1)
       as[m[nS[domain rank]]].
     split.
     * exists m,(tSort sa),nS,(Sort.super sa). split;[exact domain|].
       cbn[nf_size]in size|-*;lia.
     * exists(vass na sa A::Γ),(nfProof nB),B,nB,sSProp. split.
       -- apply C.dn_normal_proof;assumption.
       -- cbn[nf_size]in size|-*;lia.
   + exfalso. now eapply deep_whne_not_product.
 - exfalso. eapply(PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj).
   + apply C.dn_whnf_prod.
   + exact reducing1_1.
Qed.

Lemma nested_lambda_nonproof_children Γ na sa sb A B b n T nT s
 (cert:C.deep_normal Σ Γ (tLambda na sa sb A B b) n T nT s)
 (nonproof:Sort.is_sprop s=false) :
 nested_term_below Γ A (nf_size n) * (∑ Δ, nested_term_below Δ b (nf_size n)).
Proof.
 unfold C.deep_normal in cert. depelim cert; [|discriminate].
 rename cert2 into reducing. rename cert3 into normal.
 unfold C.deep_red_term in reducing. depelim reducing.
 unfold C.whred in reducing1. depelim reducing1.
 - unfold C.deep_normal_whnf in normal. depelim normal; try (exfalso;head_absurd;fail).
   + split.
     * destruct(nested_lambda_domain_rank Γ na sa sb A B b na0 sA sB A0 B0 s nA t t2 normal1)
         as [n [nS [dom rank]]].
       exists n,(tSort sa),nS,(Sort.super sa). split; [exact dom|cbn[nf_size];lia].
     * assert(contracted:positivity_step Σ (vass na0 sA A0::Γ)
         (tApp na0 sA sB (lift0 1 A0) (lift 1 1 B0)
           (lift0 1(tLambda na sa sb A B b)) (tRel 0))
         (subst0 [tRel 0] (lift 1 1 b))) by constructor.
       rw (subst_reli_lift_id 0 0 b (Nat.le_refl 0)) lift0_id in contracted.
       exists(vass na0 sA A0::Γ),nf,B0,nB,sB. split.
       -- exact(nested_normal_reduct wfΣ hInj hHeads hNorm _ _ _ _ _ _ _ normal3 contracted).
       -- cbn[nf_size];lia.
   + exfalso. eapply nested_lambda_not_ind; eassumption.
   + exfalso. match goal with H:C.certified_derivation _ (C.nj_neutral _ _ _ _ _) |- _ =>
       pose proof(PCUICNormalComplete.neutral_not_value_former wfΣ _ _ _ _ _ H) as impossible end.
     discriminate impossible.
 - exfalso. eapply(PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj).
   + apply C.dn_whnf_lambda.
   + exact reducing1_1.
Qed.

Lemma nested_lambda_normal_children Γ na sa sb A B b n T nT s
 (cert:C.deep_normal Σ Γ(tLambda na sa sb A B b)n T nT s):
 nested_term_below Γ A(nf_size n) * (∑ Δ,nested_term_below Δ b(nf_size n)).
Proof.
 destruct(Sort.is_sprop s)eqn:proof_sort.
 - unfold C.deep_normal in cert. depelim cert;[congruence|].
   eapply nested_lambda_proof_children;eassumption.
 - eapply nested_lambda_nonproof_children;eassumption.
Qed.

Lemma nested_product_sorted Γ na sa sb A B T
 (typed:typing Σ Γ (tProd na sa sb A B) T) :
 typing Σ Γ (tProd na sa sb A B) (tSort(Sort.sort_of_product sa sb)).
Proof. depind typed; [apply type_Prod; assumption|eauto]. Qed.
Lemma nested_inductive_sorted Γ ind u args T
 (typed:typing Σ Γ (tInd ind u args) T) :
 ∑ s, typing Σ Γ (tInd ind u args) (tSort s).
Proof. depind typed; [eexists; eapply type_Ind; eassumption|eauto]. Qed.
Lemma nested_normal_prop_sort (prop_mode:use_sprop=false) Γ t n T nT s
 (cert:C.deep_normal Σ Γ t n T nT s) : Sort.is_sprop s=false.
Proof.
 pose proof(C.deep_normal_boundary Σ _ _ _ _ _ _ cert) as boundary.
 pose proof(typing_wf_sort wfΣ (C.deep_type_has_type Σ _ _ _ _ boundary)) as valid.
 destruct s;cbn in *;congruence.
Qed.

Lemma nested_product_term_children Γ na sa sb A B n T nT s
 (cert:C.deep_normal Σ Γ (tProd na sa sb A B) n T nT s) :
 nested_term_below Γ A (nf_size n) * nested_term_below (vass na sa A::Γ) B (nf_size n).
Proof.
 pose proof(C.normal_derivation_typing Σ _ cert) as typed.
 destruct(PCUICNormalComplete.deep_normal_typed_at_sort wfΣ hNorm hInj cert
   (nested_product_sorted _ _ _ _ _ _ _ typed)) as [S normal].
 destruct(nested_product_normal_children wfΣ hInj hNorm _ _ _ _ _ _ _ _ normal)
   as [nA [nB [dom [cod [smallerA smallerB]]]]].
 split.
 - destruct(nested_type_as_normal_rank wfΣ hInj hNorm _ _ _ _ dom) as [m [nS [child rank]]].
   exists m,(tSort sa),nS,(Sort.super sa). split; [exact child|lia].
 - destruct(nested_type_as_normal_rank wfΣ hInj hNorm _ _ _ _ cod) as [m [nS [child rank]]].
   exists m,(tSort sb),nS,(Sort.super sb). split; [exact child|lia].
Qed.
Lemma nested_inductive_term_children Γ ind u args n T nT s
 (cert:C.deep_normal Σ Γ (tInd ind u args) n T nT s) :
 All(fun arg=>nested_term_below Γ arg(nf_size n)) args.
Proof.
 pose proof(C.normal_derivation_typing Σ _ cert) as typed.
 destruct(nested_inductive_sorted _ _ _ _ _ typed) as [S sorted].
 destruct(PCUICNormalComplete.deep_normal_typed_at_sort wfΣ hNorm hInj cert sorted) as [U normal].
 exact(nested_inductive_normal_children wfΣ hInj hNorm _ _ _ _ _ _ normal).
Qed.
Lemma nested_source_descent_rank Γ t Δ child n T nT s
 (cert:C.deep_normal Σ Γ t n T nT s)
 (edge:nested_source_descent Σ (Δ,child)(Γ,t)) :
 ∥ positivity_step Σ Γ t child + (∑ Ξ, nested_term_below Ξ child(nf_size n)) ∥.
Proof.
 depelim edge.
 - apply sq;right. eexists. exact(nested_product_term_children _ _ _ _ _ _ _ _ _ _ cert).1.
 - apply sq;right. eexists. exact(nested_product_term_children _ _ _ _ _ _ _ _ _ _ cert).2.
 - apply sq;right. eexists. exact(nested_lambda_normal_children _ _ _ _ _ _ _ _ _ _ _ cert).1.
 - apply sq;right. exact(nested_lambda_normal_children _ _ _ _ _ _ _ _ _ _ _ cert).2.
 - match goal with member:In _ _ |- _ =>
     destruct(All_In _ _ _ member (nested_inductive_term_children _ _ _ _ _ _ _ _ cert)) as [below] end.
   apply sq;right. eexists. exact below.
 - apply sq;left;assumption.
Qed.

Theorem nested_source_normal_accessible (prop_mode:use_sprop=false) Γ t n T nT s
 (cert:C.deep_normal Σ Γ t n T nT s) :
 Acc(nested_source_descent Σ)(Γ,t).
Proof.
 remember(nf_size n) as bound eqn:rank.
 revert Γ t n T nT s cert rank.
 induction bound using lt_wf_ind. intros Γ t n T nT s cert rank.
 pose proof(positivity_normal_accessible wfΣ hInj hHeads hNorm _ _ _ _ _ _ cert
   (nested_normal_prop_sort prop_mode _ _ _ _ _ _ cert)) as access.
 revert n T nT s cert rank.
 induction access as [t below head_ih]. intros n T nT s cert rank.
 constructor. intros [Δ child] edge.
 destruct(nested_source_descent_rank _ _ _ _ _ _ _ _ cert edge)
   as [choice].
 destruct choice as [step | [Ξ [m [U [nU [su [next smaller]]]]]]].
 - eapply nested_source_accessibility_context.
   exact(head_ih child (sq step) n T nT s
     (nested_normal_reduct wfΣ hInj hHeads hNorm _ _ _ _ _ _ _ cert step) rank).
 - eapply nested_source_accessibility_context.
   exact(H (nf_size m) (ltac:(lia)) Ξ child m U nU su next eq_refl).
Qed.
Theorem nested_typed_prop_source_accessible (prop_mode:use_sprop=false) Γ t T
 (typed:typing Σ Γ t T) : Acc(nested_source_descent Σ)(Γ,t).
Proof.
 destruct(annotated_typing_boundary (wfΣ:=wfΣ) typed) as [s sorted].
 destruct(@C.deep_type_normalization_in _ _ Σ hNorm _ _ _ _ typed sorted) as [nT [n normal]].
 exact(nested_source_normal_accessible prop_mode _ _ _ _ _ _ normal).
Qed.
End Normalization.
