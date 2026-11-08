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
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityNormalizationOrder TemplateNestedPositivityHeadNormalization TemplateNestedPositivityNormalization PCUICPositivityReduce TemplateConversionSimulations.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require PCUICConversionBoundary.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp PCUICAnnotatedTypingUnique PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICChainCollapse.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionElChains.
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
 ∑ n nS, C.deep_normal Σ Γ A n (tSort sa) nS (Sort.super sa) * (nf_core_size n=nf_core_size nA).
Proof.
 destruct(ComputationalSoundness.annotated_lambda_parts typed) as [dom [cod body]].
 pose proof(ComputationalSoundness.annotated_lambda_principal_typing typed) as principal.
 assert(principal_sorted:typing Σ Γ (tProd na sa sb A B) (tSort(Sort.sort_of_product sa sb))).
 { apply type_Prod; assumption. }
 pose proof(typing_unique wfΣ _ _ _ _ principal typed) as products.
 destruct(chain_products_domains wfΣ hNorm hInj principal_sorted sorted products) as [_ [_ domains]].
 pose proof(unlift_TypUniv dom) as dom_typed.
 pose proof(type_Sort Σ Γ sa (typing_wf_local dom_typed) (typing_wf_sort wfΣ dom_typed)) as dom_sorted.
 destruct(@C.deep_type_normalization_in _ _ Σ hNorm _ _ _ _ dom_typed dom_sorted) as [nS [n norm]].
 exists n,nS. split; [exact norm|].
 exact(nested_chain_core_size wfΣ hInj hNorm hCompare Γ A A' n nA sa sa'
   (PCUICNormalComplete.deep_normal_sort_type wfΣ norm) normal domains).
Qed.

Definition nested_term_below Γ t bound :=
 ∑ n A nA s, C.deep_normal Σ Γ t n A nA s * (nf_core_size n<bound).
Lemma nested_lambda_not_ind Γ na sa sb A B b ind u args
 (typed:typing Σ Γ (tLambda na sa sb A B b) (tInd ind u args)) : False.
Proof.
 destruct(ComputationalSoundness.annotated_lambda_parts typed) as [dom [cod body]].
 pose proof(ComputationalSoundness.annotated_lambda_principal_typing typed) as principal.
 assert(sorted:typing Σ Γ (tProd na sa sb A B) (tSort(Sort.sort_of_product sa sb))).
 { apply type_Prod;assumption. }
 exact(chain_prod_ind_absurd wfΣ hNorm hInj sorted (typing_unique wfΣ _ _ _ _ principal typed)).
Qed.
(** An erased proof still retains the normal form of its proposition. For a
    lambda this proposition is a product, whose domain and codomain bound the
    recursive visits even when the body itself inhabits SProp. *)
Lemma nested_lambda_proof_children Γ na sa sb A B b T nT
 (typed:typing Σ Γ(tLambda na sa sb A B b)T)
 (normal:C.deep_type Σ Γ T nT sSProp):
 nested_term_below Γ A(nf_core_size(nfProof nT)) *
 (∑ Δ,nested_term_below Δ b(nf_core_size(nfProof nT))).
Proof.
 destruct(ComputationalSoundness.annotated_lambda_parts typed)as[dom[cod body]].
 pose proof(ComputationalSoundness.annotated_lambda_principal_typing typed)as principal.
 pose proof(C.deep_type_has_type Σ _ _ _ _ normal)as sorted.
 pose proof(typing_unique wfΣ _ _ _ _ typed principal)as types.
 assert(principal_sorted:typing Σ Γ (tProd na sa sb A B) (tSort(Sort.sort_of_product sa sb))).
 { apply type_Prod;assumption. }
 pose proof(type_Sort Σ Γ _ (typing_wf_local principal_sorted)
   (typing_wf_sort wfΣ principal_sorted))as sort_sorted.
 destruct(@C.deep_type_normalization_in _ _ Σ hNorm _ _ _ _ principal_sorted sort_sorted)
   as[nSort[nProd principal_normal]].
 pose proof(PCUICNormalComplete.deep_normal_sort_type wfΣ principal_normal)as product_normal.
 assert(size:nf_core_size nT=nf_core_size nProd).
 { exact(nested_chain_core_size wfΣ hInj hNorm hCompare Γ _ _ nT nProd _ _ normal product_normal types). }
 pose proof(PCUICNormalComplete.chain_sort_indices wfΣ hNorm hInj types sorted principal_sorted) as relevance.
 assert(proof_sort:sb=sSProp) by (destruct sa,sb;cbv [Sort.sort_of_product Sort.sort_of_product_ Sort.sup_ relevance_of_sort] in relevance;first[reflexivity|discriminate|idtac relevance;fail]).
 subst sb.
 unfold C.deep_type in product_normal. depelim product_normal.
 rename product_normal1 into reducing. rename product_normal2 into head.
 unfold C.deep_red_type in reducing. depelim reducing.
 unfold C.whred in reducing1. depelim reducing1.
 - unfold C.deep_type_whnf in head. depelim head.
   + destruct(nested_type_as_normal_rank wfΣ hInj hNorm _ _ _ _ head1)
       as[m[nS[domain rank]]].
     split.
     * exists m,(tSort sa),nS,(Sort.super sa). split;[exact domain|].
       cbn[nf_core_size]in size|-*;lia.
     * exists(vass na sa A::Γ),(nfProof nB),B,nB,sSProp. split.
       -- apply C.dn_normal_proof;assumption.
       -- cbn[nf_core_size]in size|-*;lia.
   + exfalso. now eapply deep_whne_not_product.
 - exfalso. eapply(PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj).
   + apply C.dn_whnf_prod.
   + exact reducing1_1.
Qed.

Fixpoint nested_up_depth t := match t with tUp _ _ X => S(nested_up_depth X) | _ => 0 end.
(** A lambda checked at a lifted type is checked at the type below the lift,
    with the same normal form. *)
Lemma nested_lambda_whnf_children Γ na sa sb A B b n : forall T nT s,
 C.certified_derivation Σ (C.nj_normal_whnf Γ (tLambda na sa sb A B b) n T nT s) ->
 Sort.is_sprop s=false ->
 nested_term_below Γ A (nf_core_size n) * (∑ Δ, nested_term_below Δ b (nf_core_size n)).
Proof.
 intros T. induction T as [T IH] using (well_founded_induction_type (Wf_nat.well_founded_ltof _ nested_up_depth)).
 intros nT s normal nonproof.
 depelim normal; try (exfalso;head_absurd;fail).
 + split.
   * destruct(nested_lambda_domain_rank Γ na sa sb A B b na0 sA sB A0 B0 s nA ltac:(eassumption) ltac:(eassumption) normal1)
       as [n [nS [dom rank]]].
     exists n,(tSort sa),nS,(Sort.super sa). split; [exact dom|cbn[nf_core_size];lia].
   * assert(contracted:positivity_step Σ (vass na0 sA A0::Γ)
       (tApp na0 sA sB (lift0 1 A0) (lift 1 1 B0)
         (lift0 1(tLambda na sa sb A B b)) (tRel 0))
       (subst0 [tRel 0] (lift 1 1 b))) by constructor.
     rw (subst_reli_lift_id 0 0 b (Nat.le_refl 0)) lift0_id in contracted.
     exists(vass na0 sA A0::Γ),nf,B0,nB,sB. split.
     -- exact(nested_normal_reduct wfΣ hInj hHeads hNorm _ _ _ _ _ _ _ normal3 contracted).
     -- cbn[nf_core_size];lia.
 + exfalso. eapply nested_lambda_not_ind; eassumption.
 + exfalso. match goal with H:C.certified_derivation _ (C.nj_neutral _ _ _ _ _) |- _ =>
     pose proof(PCUICNormalComplete.neutral_not_value_former wfΣ _ _ _ _ _ H) as impossible end.
   discriminate impossible.
 + match goal with H:C.certified_derivation _ (C.nj_normal_whnf _ _ _ ?X _ ?s0) |- _ =>
     eapply(IH X);[unfold Wf_nat.ltof;cbn;lia|exact H|] end.
   match goal with l:leq_sort _ ?s0 ?s', e:normal_sort_eqb _ ?s ?s' = true |- Sort.is_sprop ?s0 = false =>
     destruct s0;try reflexivity;destruct s';cbn in l;try contradiction;destruct s;cbn in e,nonproof;congruence end.
Qed.

Lemma nested_lambda_nonproof_children Γ na sa sb A B b n T nT s
 (cert:C.deep_normal Σ Γ (tLambda na sa sb A B b) n T nT s)
 (nonproof:Sort.is_sprop s=false) :
 nested_term_below Γ A (nf_core_size n) * (∑ Δ, nested_term_below Δ b (nf_core_size n)).
Proof.
 unfold C.deep_normal in cert. depelim cert; [|discriminate].
 rename cert2 into reducing. rename cert3 into normal.
 unfold C.deep_red_term in reducing. depelim reducing.
 unfold C.whred in reducing1. depelim reducing1.
 - unfold C.deep_normal_whnf in normal. exact(nested_lambda_whnf_children _ _ _ _ _ _ _ _ _ _ _ normal nonproof).
 - exfalso. eapply(PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj).
   + apply C.dn_whnf_lambda.
   + exact reducing1_1.
Qed.

Lemma nested_lambda_normal_children Γ na sa sb A B b n T nT s
 (cert:C.deep_normal Σ Γ(tLambda na sa sb A B b)n T nT s):
 nested_term_below Γ A(nf_core_size n) * (∑ Δ,nested_term_below Δ b(nf_core_size n)).
Proof.
 destruct(Sort.is_sprop s)eqn:proof_sort.
 - unfold C.deep_normal in cert. depelim cert;[congruence|].
   eapply nested_lambda_proof_children;eassumption.
 - eapply nested_lambda_nonproof_children;eassumption.
Qed.

Lemma nested_product_sorted Γ na sa sb A B T
 (typed:typing Σ Γ (tProd na sa sb A B) T) :
 typing Σ Γ (tProd na sa sb A B) (tSort(Sort.sort_of_product sa sb)).
Proof. depind typed; first [apply type_Prod; assumption|eauto]. Qed.
Lemma nested_inductive_sorted Γ ind u args T
 (typed:typing Σ Γ (tInd ind u args) T) :
 ∑ s, typing Σ Γ (tInd ind u args) (tSort s).
Proof. depind typed; first [eexists; eapply type_Ind; eassumption|eauto]. Qed.
Lemma nested_normal_prop_sort (prop_mode:use_sprop=false) Γ t n T nT s
 (cert:C.deep_normal Σ Γ t n T nT s) : Sort.is_sprop s=false.
Proof.
 pose proof(C.deep_normal_boundary Σ _ _ _ _ _ _ cert) as boundary.
 pose proof(typing_wf_sort wfΣ (C.deep_type_has_type Σ _ _ _ _ boundary)) as valid.
 destruct s;cbn in *;congruence.
Qed.

Lemma nested_product_term_children Γ na sa sb A B n T nT s
 (cert:C.deep_normal Σ Γ (tProd na sa sb A B) n T nT s) :
 nested_term_below Γ A (nf_core_size n) * nested_term_below (vass na sa A::Γ) B (nf_core_size n).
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
 All(fun arg=>nested_term_below Γ arg(nf_core_size n)) args.
Proof.
 pose proof(C.normal_derivation_typing Σ _ cert) as typed.
 destruct(nested_inductive_sorted _ _ _ _ _ typed) as [S sorted].
 destruct(PCUICNormalComplete.deep_normal_typed_at_sort wfΣ hNorm hInj cert sorted) as [U normal].
 exact(nested_inductive_normal_children wfΣ hInj hNorm _ _ _ _ _ _ normal).
Qed.
Lemma nested_up_child Γ s s' A n T nT s0
 (cert:C.deep_normal Σ Γ (tUp s s' A) n T nT s0) :
 ∑ m nS, C.deep_normal Σ Γ A m (tSort s) nS (Sort.super s) * (nf_core_size m=nf_core_size n).
Proof.
 pose proof(C.normal_derivation_typing Σ _ cert) as typed. cbn in typed.
 destruct(PCUICConversionBoundary.inversion_tUp typed) as [A_typed [wf_target order]].
 pose proof(type_Up Σ Γ A s s' A_typed wf_target order) as up_typed.
 destruct(PCUICNormalComplete.deep_normal_typed_at_sort wfΣ hNorm hInj cert up_typed) as [R up_type].
 pose proof(type_Sort Σ Γ s (typing_wf_local A_typed) (typing_wf_sort wfΣ A_typed)) as A_sorted.
 destruct(@C.deep_type_normalization_in _ _ Σ hNorm _ _ _ _ A_typed A_sorted) as [nS [m normal]].
 exists m,nS. split; [exact normal|].
 exact(nested_chain_core_size wfΣ hInj hNorm hCompare Γ A (tUp s s' A) m n s R
   (PCUICNormalComplete.deep_normal_sort_type wfΣ normal) up_type
   (chain_raise A_typed wf_target order (chain_nil _ _ _))).
Qed.

Lemma positivity_step_not_up Γ a b t u : positivity_step Σ Γ (tUp a b t) u -> False.
Proof.
 intros step. inversion step; subst.
 all: match goal with
   | H : mkApps _ _ = tUp _ _ _ |- _ => discriminate(mkApps_up_head _ _ _ _ _ H)
   | H : tUp _ _ _ = mkApps _ _ |- _ => discriminate(mkApps_up_head _ _ _ _ _ (eq_sym H))
   end.
Qed.

Fixpoint nested_root_lifts (t : term) : nat :=
 match t with tUp _ _ A => S (nested_root_lifts A) | _ => 0 end.

Lemma nested_source_descent_rank Γ t Δ child n T nT s
 (cert:C.deep_normal Σ Γ t n T nT s)
 (edge:nested_source_descent Σ (Δ,child)(Γ,t)) :
 ∥ positivity_step Σ Γ t child + (∑ Ξ, nested_term_below Ξ child(nf_core_size n))
   + ((Δ = Γ) * (∑ s s', t = tUp s s' child) * ∑ m U nU su, C.deep_normal Σ Γ child m U nU su * (nf_core_size m = nf_core_size n)) ∥.
Proof.
 depelim edge.
 - apply sq;left;right. eexists. exact(nested_product_term_children _ _ _ _ _ _ _ _ _ _ cert).1.
 - apply sq;left;right. eexists. exact(nested_product_term_children _ _ _ _ _ _ _ _ _ _ cert).2.
 - apply sq;left;right. eexists. exact(nested_lambda_normal_children _ _ _ _ _ _ _ _ _ _ _ cert).1.
 - apply sq;left;right. exact(nested_lambda_normal_children _ _ _ _ _ _ _ _ _ _ _ cert).2.
 - match goal with member:In _ _ |- _ =>
     destruct(All_In _ _ _ member (nested_inductive_term_children _ _ _ _ _ _ _ _ cert)) as [below] end.
   apply sq;left;right. eexists. exact below.
 - apply sq;left;left;assumption.
 - apply sq;right. split; [split; [reflexivity|do 2 eexists; reflexivity]|].
   destruct(nested_up_child _ _ _ _ _ _ _ _ cert) as [m [nS [normal size]]].
   do 4 eexists. split; [exact normal|exact size].
Qed.

Theorem nested_source_normal_accessible (prop_mode:use_sprop=false) Γ t n T nT s
 (cert:C.deep_normal Σ Γ t n T nT s) :
 Acc(nested_source_descent Σ)(Γ,t).
Proof.
 remember(nf_core_size n) as bound eqn:rank.
 revert Γ t n T nT s cert rank.
 induction bound using lt_wf_ind. intros Γ t n T nT s cert rank.
 assert(head:Acc(nested_head_descent Σ Γ) t).
 { apply(nested_head_typed_accessible wfΣ hInj hHeads hNorm).
   pose proof(C.normal_derivation_typing Σ _ cert) as typed. cbn in typed.
   destruct(annotated_typing_boundary (wfΣ:=wfΣ) typed) as [s' sorted].
   exists T, s'. split; [split; assumption|].
   pose proof(typing_wf_sort wfΣ sorted) as valid_sort.
   destruct s'; cbn in *; congruence. }
 enough(general:forall x, Acc(nested_head_descent Σ Γ) x -> forall t n T nT s,
   C.deep_normal Σ Γ t n T nT s -> bound = nf_core_size n ->
   source_surface_core t = source_surface_core x -> Acc(nested_source_descent Σ)(Γ,t)).
 { exact(general t head t n T nT s cert rank eq_refl). }
 clear t n T nT s cert rank head.
 intros x head. induction head as [x below head_ih].
 intros t n T nT s cert rank core_same.
 remember(nested_root_lifts t) as lifts eqn:depth.
 revert t n T nT s cert rank core_same depth.
 induction lifts as [lifts lifts_ih] using lt_wf_ind. intros t n T nT s cert rank core_same depth.
 constructor. intros [Δ child] edge.
 destruct(nested_source_descent_rank _ _ _ _ _ _ _ _ cert edge)
   as [choice].
 destruct choice as [[step | [Ξ [m [U [nU [su [next smaller]]]]]]]|[[same [s0 [s1 shape]]] [m [U [nU [su [next size]]]]]]].
 - destruct(term_up_shape t) as [[a [b [t0 ->]]]|unlifted].
   + exfalso. exact(positivity_step_not_up _ _ _ _ _ step).
   + rewrite(surface_core_unlifted t unlifted) in core_same.
     eapply nested_source_accessibility_context.
     refine(head_ih child _ child n T nT s
       (nested_normal_reduct wfΣ hInj hHeads hNorm _ _ _ _ _ _ _ cert step) rank eq_refl).
     unfold nested_head_descent. rewrite -core_same. exact(sq step).
 - eapply nested_source_accessibility_context.
   exact(H (nf_core_size m) (ltac:(lia)) Ξ child m U nU su next eq_refl).
 - subst Δ t. cbn in depth, core_same.
   exact(lifts_ih (nested_root_lifts child) ltac:(lia) child m U nU su next ltac:(lia) core_same eq_refl).
Qed.
Theorem nested_typed_prop_source_accessible (prop_mode:use_sprop=false) Γ t T
 (typed:typing Σ Γ t T) : Acc(nested_source_descent Σ)(Γ,t).
Proof.
 destruct(annotated_typing_boundary (wfΣ:=wfΣ) typed) as [s sorted].
 destruct(@C.deep_type_normalization_in _ _ Σ hNorm _ _ _ _ typed sorted) as [nT [n normal]].
 exact(nested_source_normal_accessible prop_mode _ _ _ _ _ _ normal).
Qed.
End Normalization.
