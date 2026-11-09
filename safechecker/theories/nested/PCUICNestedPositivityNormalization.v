(* Distributed under the terms of the MIT license. *)

(** * PCUICNestedPositivityNormalization *)

(** Normal-form ranks for hereditary constructor-source traversal. Selected
    reductions preserve the form; binder/type and inductive-argument children
    have smaller forms. PCUICNestedPositivitySourceNormalization combines these
    ranks with lambda-domain comparison and head-reduction accessibility. *)
From Equations Require Import Equations.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICCumulativitySpec PCUICWfUniverses.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySpec PCUICCertifiedComparisonOrder
  TemplateNestedPositivityReflection.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormalRenaming PCUICNormalCertificate PCUICNormalComplete PCUICNormalInjectivity PCUICNormalSound.
From MetaRocq.PCUIC Require Import PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonSteps PCUICNormalComparisonInduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC Require PCUICSigmaCalculus PCUICAnnotatedSpine PCUICLiftSubst PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICAstUtils PCUICGlobalEnv PCUICNestedPositivity PCUICTelescopeWf PCUICPositivityReduction PCUICInduction PCUICUnivSubst PCUICConversionBoundary PCUICAnnotatedTypingUnique PCUICSize.
From MetaRocq.PCUIC.Conversion Require PCUICNormalSyntax PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICNormalCertificateRename PCUICNormalComparisonSteps PCUICComputationalNormalComparison PCUICChainCollapse.
From Stdlib Require Wellfounded.Inclusion Program.Equality.
From MetaRocq.SafeChecker Require PCUICNestedPositivityTransport TemplateDirectInductiveCorrectness PCUICNestedPositivityAbstraction PCUICSafeConversionElChains PCUICNestedPositivitySyntax.
Set Default Goal Selector "!".
(** The size of a normal form ignoring its lifts: [el_gen] compares forms up
    to [nfUp] layers, so equal forms have equal core sizes. *)
Fixpoint nf_core_size (n : normal_form) : nat :=
  match n with
  | nfProof a => S (nf_core_size a)
  | nfProd _ _ _ a b => S (nf_core_size a + nf_core_size b)
  | nfLambda _ _ _ a b t => S (nf_core_size a + nf_core_size b + nf_core_size t)
  | nfConst _ u => S (nf_core_size u)
  | nfInd _ u a => S (nf_core_size u + nf_core_size a)
  | nfConstruct _ _ u a => S (nf_core_size u + nf_core_size a)
  | nfPrimArray u a d v => S (nf_core_size u + nf_core_size a + nf_core_size d + nf_core_size v)
  | nfApp _ _ _ g a b t => S (nf_core_size g + nf_core_size a + nf_core_size b + nf_core_size t)
  | nfCase _ _ _ _ u a ctx p bs c ts =>
      S (nf_core_size u + nf_core_size a + nf_core_size ctx + nf_core_size p + nf_core_size bs
         + nf_core_size c + nf_core_size ts)
  | nfProj _ u pars _ c => S (nf_core_size u + nf_core_size pars + nf_core_size c)
  | nfFix _ ds a | nfCoFix _ ds a => S (nf_core_size ds + nf_core_size a)
  | nfMfix _ _ _ t b => S (nf_core_size t + nf_core_size b)
  | nfBranch ctx t b => S (nf_core_size ctx + nf_core_size t + nf_core_size b)
  | nfAssum _ _ t => S (nf_core_size t)
  | nfDef _ _ t b => S (nf_core_size t + nf_core_size b)
  | nfArg _ _ _ a b t => S (nf_core_size a + nf_core_size b + nf_core_size t)
  | nfCons a b => S (nf_core_size a + nf_core_size b)
  | nfUp _ _ a => nf_core_size a
  | _ => 1
  end.

Definition core_respecting (eqf : normal_form -> normal_form -> bool) (bound : nat) :=
  forall z w, nf_size z <= bound -> eqf z w = true -> nf_core_size z = nf_core_size w.

Ltac split_true :=
  repeat match goal with
  | h : (_ && _) = true |- _ => apply andb_and in h as [? ?]
  | h : is_true (_ && _) |- _ => apply andb_and in h as [? ?]
  end.

Lemma el_gen_core eqf phi bound x :
  nf_size x <= bound -> core_respecting eqf bound ->
  forall sx sy y, el_gen eqf phi sx x sy y = true -> nf_core_size x = nf_core_size y.
Proof.
  intros small hyp. induction x; intros sx sy y e.
  all: try (cbn [el_gen] in e; cbn [nf_core_size];
            eapply IHx; [cbn [nf_size] in small; lia|exact e]).
  all: cbn [el_gen] in e; induction y in sy, e |- *; cbn -[normal_sort_eqb] in e;
    try discriminate; split_true; unfold is_true in *.
  all: try (cbn [nf_core_size]; now eapply IHy).
  all: try (eapply hyp; [exact small|eassumption]).
  cbn [nf_size] in small. cbn [nf_core_size].
  match goal with
  | h1 : el_gen eqf phi _ x1 _ ?a = true, h2 : el_gen eqf phi _ x2 _ ?b = true |- _ =>
      rw (IHx1 ltac:(lia) _ _ _ h1) (IHx2 ltac:(lia) _ _ _ h2); reflexivity
  end.
Qed.

Lemma list_el_gen_core eqf phi bound x :
  nf_size x <= bound -> core_respecting eqf bound ->
  forall sx sy y, list_el_gen eqf phi sx x sy y = true -> nf_core_size x = nf_core_size y.
Proof.
  intros small hyp. induction x; intros sx sy y e; destruct y; cbn in e;
    try (eapply hyp; [exact small|exact e]).
  split_true. cbn [nf_size] in small. cbn [nf_core_size].
  match goal with
  | h1 : is_true (el_gen eqf phi _ x1 _ _), h2 : is_true (list_el_gen eqf phi _ x2 _ _) |- _ =>
      rw (el_gen_core _ _ bound x1 ltac:(lia) hyp _ _ _ h1) (IHx2 ltac:(lia) _ _ _ h2); reflexivity
  end.
Qed.

Lemma branches_el_gen_core eqf phi bound x :
  nf_size x <= bound -> core_respecting eqf bound ->
  forall sx sy y, branches_el_gen eqf phi sx x sy y = true -> nf_core_size x = nf_core_size y.
Proof.
  intros small hyp. induction x; intros sx sy y e; destruct y;
    try (cbn in e; eapply hyp; [exact small|exact e]).
  rw branches_el_gen_cons in e. split_true. cbn [nf_size] in small. cbn [nf_core_size].
  match goal with
  | h2 : is_true (branches_el_gen eqf phi _ x2 _ _) |- _ => rw (IHx2 ltac:(lia) _ _ _ h2)
  end.
  f_equal. f_equal.
  match goal with h : is_true (branch_el_gen _ _ _ _ _ _) |- _ => rename h into eh end.
  destruct x1, y1; cbn in eh; try (eapply hyp; [lia|exact eh]).
  split_true. cbn [nf_size] in small. cbn [nf_core_size].
  match goal with
  | h1 : is_true (eqf ?c _), h2 : is_true (el_gen eqf phi _ ?a _ _), h3 : is_true (eqf ?t _) |- _ =>
      rw (hyp c _ ltac:(lia) h1) (el_gen_core _ _ bound a ltac:(lia) hyp _ _ _ h2) (hyp t _ ltac:(lia) h3); reflexivity
  | |- ?g => idtac "GOAL" g; match goal with h : ?T |- _ => idtac h ":" T; fail end
  end.
Qed.

Lemma normal_form_eqb_core phi k : forall n m,
  nf_size n <= k -> normal_form_eqb phi n m = true -> nf_core_size n = nf_core_size m.
Proof.
  induction k as [|k ih]; intros n m small e; [destruct n; cbn in small; lia|].
  assert (hyp : core_respecting (normal_form_eqb phi) k) by (intros z w hz; now apply ih).
  destruct n, m; cbn [normal_form_eqb] in e; try discriminate; try reflexivity.
  all: split_true; unfold is_true in *; cbn [nf_size] in small; cbn [nf_core_size].
  all: repeat match goal with
    | h : is_true (normal_form_eqb ?p ?a ?b) |- _ =>
        let s := fresh "size" in
        assert (s : nf_core_size a = nf_core_size b) by (apply (ih a b); [lia|exact h]); clear h
    | h : normal_form_eqb ?p ?a ?b = true |- _ =>
        let s := fresh "size" in
        assert (s : nf_core_size a = nf_core_size b) by (apply (ih a b); [lia|exact h]); clear h
    | h : el_gen _ ?p _ ?a _ ?b = true |- _ =>
        let s := fresh "size" in
        assert (s : nf_core_size a = nf_core_size b)
          by (exact (el_gen_core _ p k a ltac:(lia) hyp _ _ _ h)); clear h
    | h : list_el_gen _ ?p _ ?a _ ?b = true |- _ =>
        let s := fresh "size" in
        assert (s : nf_core_size a = nf_core_size b)
          by (exact (list_el_gen_core _ p k a ltac:(lia) hyp _ _ _ h)); clear h
    | h : branches_el_gen _ ?p _ ?a _ ?b = true |- _ =>
        let s := fresh "size" in
        assert (s : nf_core_size a = nf_core_size b)
          by (exact (branches_el_gen_core _ p k a ltac:(lia) hyp _ _ _ h)); clear h
    end; lia.
Qed.

Lemma nested_nf_eqb_core_size phi n m :
  normal_form_eqb phi n m = true -> nf_core_size n = nf_core_size m.
Proof. apply (normal_form_eqb_core phi (nf_size n)); lia. Qed.


Module C:=TypingCertificates.
Local Open Scope type_scope.
(** Types related by a chain have normal forms equal up to lifts, so their
    lift free sizes agree. *)
Lemma nested_chain_core_size {cf:checker_flags} {gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:DeepTypeCtorInjStatement Σ)(hNorm:C.DeepNormalizationIn Σ)
 (hCompare:DeclarativeComparisonInjectivity Σ) Γ A B n m s s'
 (hA:C.deep_type Σ Γ A n s)(hB:C.deep_type Σ Γ B m s')(ch:Chain Σ Γ A B) :
 nf_core_size n = nf_core_size m.
Proof.
 destruct(joint_comparison_induction wfΣ hNorm hInj hCompare (S (nf_size n))) as [types _].
 pose proof(el_comparison_below_of_type wfΣ hNorm hInj _ types n ltac:(lia) Γ Γ A B m s s'
   (normal_ctx_bridge_refl (typing_wf_local (C.deep_type_has_type Σ _ _ _ _ hA))) hA hB ch) as e.
 exact(el_gen_core (normal_form_eqb Σ) Σ (nf_size n) n ltac:(lia)
   (fun z w small e => normal_form_eqb_core Σ (nf_size n) z w small e) s s' m e).
Qed.
Section Rank.
Context {cf:checker_flags} {gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)(hNorm:C.DeepNormalizationIn Σ).
Lemma nested_normal_reduct Γ t u n A nA s
 (cert:C.deep_normal Σ Γ t n A nA s)(step:positivity_step Σ Γ t u) :
 C.deep_normal Σ Γ u n A nA s.
Proof.
 unfold C.deep_normal in cert. depelim cert.
 - rename cert2 into reducing. unfold C.deep_red_term in reducing. depelim reducing.
   match goal with H:typing _ _ t _ |- _ => pose proof H as source_typed end.
   pose proof(positivity_step_certified wfΣ hInj hHeads hNorm _ _ _ step _ source_typed) as checked.
   destruct(positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ step _ source_typed) as [typed converted].
   unfold C.whred in reducing1. depelim reducing1.
   + exfalso. exact(PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj reducing2 checked).
   + pose proof(PCUICNormalComplete.weak_head_step_unique wfΣ _ _ _ _ reducing1_1 checked) as same.
     subst u0.
     assert(conversion:cumulSpec0 typing Σ Γ Conv u t' A').
     { eapply cumul_Trans; [exact(wf_local_closed_context(typing_wf_local source_typed))| |exact c].
       now apply cumul_Sym. }
     eapply C.dn_normal_red; [exact cert1| |exact cert3|exact e].
     eapply C.dn_red_term; eassumption.
 - match goal with H:typing _ _ t _ |- _ => pose proof H as source_typed end.
   apply C.dn_normal_proof; [|exact cert].
   exact(positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ step _ source_typed).1.
Qed.
Lemma nested_normal_args_smaller Γ args Δ nargs
 (cert:C.deep_args Σ Γ args Δ nargs) :
 All(fun arg=>∑ n A nA s, C.deep_normal Σ Γ arg n A nA s * (nf_core_size n<nf_core_size nargs)) args.
Proof.
 induction args as [|a args ih] in Δ,nargs,cert |- *; [constructor|].
 destruct(deep_args_cons_inv Σ Γ a args Δ nargs cert)
   as [na [nrest [A [nA [s [Ξ [shape [dom [head tail]]]]]]]]]. subst nargs.
 constructor.
 - exists na,A,nA,s. split; [exact head|cbn[nf_core_size];lia].
 - eapply All_impl; [exact(ih _ _ tail)|].
   intros arg [n [B [nB [sb [normal smaller]]]]].
   exists n,B,nB,sb. split; [exact normal|cbn[nf_core_size];lia].
Qed.

Lemma nested_type_as_normal_rank Γ t n s
 (cert:C.deep_type Σ Γ t n s) :
 ∑ m nS, C.deep_normal Σ Γ t m (tSort s) nS (Sort.super s) * (nf_core_size m=nf_core_size n).
Proof.
 pose proof(C.deep_type_has_type Σ _ _ _ _ cert) as typed.
 pose proof(type_Sort Σ Γ s (typing_wf_local typed) (typing_wf_sort wfΣ typed)) as sorted.
 destruct(@C.deep_type_normalization_in _ _ Σ hNorm _ _ _ _ typed sorted) as [nS [m normal]].
 exists m,nS. split; [exact normal|].
 apply(nested_nf_eqb_core_size Σ).
 exact(PCUICNormalComplete.deep_type_unique wfΣ hNorm hInj
   (PCUICNormalComplete.deep_normal_sort_type wfΣ normal) cert).1.
Qed.
Lemma nested_product_normal_children Γ na sa sb A B n s
 (cert:C.deep_type Σ Γ (tProd na sa sb A B) n s) :
 ∑ nA nB (dom:C.deep_type Σ Γ A nA sa)
 (cod:C.deep_type Σ (vass na sa A::Γ) B nB sb),
 (nf_core_size nA<nf_core_size n) * (nf_core_size nB<nf_core_size n).
Proof.
 unfold C.deep_type in cert. depelim cert.
 rename cert1 into reducing. rename cert2 into normal.
 unfold C.deep_red_type in reducing. depelim reducing.
 unfold C.whred in reducing1. depelim reducing1.
 - unfold C.deep_type_whnf in normal. depelim normal.
   + exists nA,nB,normal1,normal2. cbn[nf_core_size];split;lia.
   + exfalso. now eapply deep_whne_not_product.
 - exfalso. eapply(PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj).
   + apply C.dn_whnf_prod.
   + exact reducing1_1.
Qed.
Lemma nested_inductive_normal_children Γ ind u args n s
 (cert:C.deep_type Σ Γ (tInd ind u args) n s) :
 All(fun arg=>∑ na A nA sa, C.deep_normal Σ Γ arg na A nA sa * (nf_core_size na<nf_core_size n)) args.
Proof.
 unfold C.deep_type in cert. depelim cert.
 rename cert1 into reducing. rename cert2 into normal.
 unfold C.deep_red_type in reducing. depelim reducing.
 unfold C.whred in reducing1. depelim reducing1.
 - unfold C.deep_type_whnf in normal. depelim normal.
   + eapply All_impl; [eapply nested_normal_args_smaller; exact normal|].
     intros arg [na [A [nA [sa [cert smaller]]]]]. exists na,A,nA,sa.
     split; [exact cert|cbn[nf_core_size];lia].
   + exfalso. now eapply deep_whne_not_ind.
 - exfalso. eapply(PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj).
   + apply C.dn_whnf_ind.
   + exact reducing1_1.
Qed.
End Rank.

Derive Signature for nested_source_descent.

Lemma nested_source_accessibility_context {cf:checker_flags} Σ Γ t
 (access:Acc(nested_source_descent Σ)(Γ,t)) :
 forall Δ, Acc(nested_source_descent Σ)(Δ,t).
Proof.
 remember (Γ,t) as state eqn:state_eq. revert Γ t state_eq.
 induction access as [state access ih]. intros Γ t state_eq Δ. subst state.
 constructor. intros [Ξ child] edge. depelim edge.
 all: eapply(ih (_,child)); [|reflexivity].
 all: try (constructor; assumption).
 constructor. eapply positivity_step_context; eassumption.
Qed.

(** * PCUICNestedPositivitySourceNormalization *)

(** Structural source descent decreases normal-form size in both Prop and
    SProp modes. An SProp lambda uses the retained normal product type to bound
    its domain and proof body; a nonproof lambda uses eta contraction.
    Head reductions preserve the rank. Their accessibility is currently
    derived only in Prop mode, because proof certificates do not retain a
    head-reduction chain. Thus hereditary source accessibility below still
    requires Prop mode. Instantiated symbolic-field inspection is separate. *)
Import Equations.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICWfUniverses PCUICSigmaCalculus PCUICAnnotatedSpine PCUICLiftSubst PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping.
Import PCUICNormalSyntax PCUICNormalForms PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete PCUICNormalSound PCUICNormalRenaming PCUICNormalComparisonInduction PCUICComputationalNormalSound.
Import TemplateNestedPositivityReflection PCUICNestedPositivitySpec.
Import ssreflect ssrbool Lia.
Import PCUICWeakeningEnvTyp.
Import PCUICAnnotatedTypingUnique PCUICConversionChain.
Import PCUICChainCollapse.
Import PCUICSafeConversionElChains.
From MetaRocq.SafeChecker Require Import TemplateConversionSimulations PCUICNestedPositivitySyntax.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Normalization.
Context {cf:checker_flags} {gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)(hNorm:C.DeepNormalizationIn Σ)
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

(** * PCUICNestedPositivityConstructorPrefix *)

(** Recover the actual prefix in which a container was checked, including its
    fresh name and well-formed staged arities. Original constructor sources are
    typed there before completion. Selected source reductions preserve owner
    absence and yield residual abstraction witnesses whose outputs reduce from
    the previous outputs. The ResidualInstantiation companion composes this with
    declaration completion and actual parameters; normalization under binders
    remains separate. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv PCUICNestedPositivity PCUICGuardSpecification PCUICTelescopeWf.
Import PCUICNormalInjectivity.
Import PCUICNestedPositivitySpec PCUICNestedPositivityTransport.
Import ssreflect ssrbool.
Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Prefix.
Context {cf:checker_flags} {gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}.
Lemma nested_lookup_checking_prefix (Σ:global_env) name declaration
 (checked:wf Σ) (found:lookup_env Σ name=Some declaration) :
 ∑ prefix:global_env,
 wf_ext(prefix,universes_decl_of_decl declaration) *
 ((lookup_env prefix name=None) *
 (strictly_extends_decls prefix Σ *
 on_global_decl (lift_typing typing)
   (prefix,universes_decl_of_decl declaration) name declaration)).
Proof.
 destruct Σ as [univs declarations retro]. destruct checked as [universes checked]. cbn in universes,checked.
 revert found. induction checked as [|decls kn decl checked ih data]; cbn; intros found; [discriminate|].
 destruct(eqb_specT name kn) as [same|other].
 - subst name. injection found as same. subst declaration.
   exists(mk_global_env univs decls retro). split.
   + split; [exact(universes,checked)|exact (box (on_udecl_udecl _ _ _ _ _ _ data))].
   + split.
     * apply fresh_global_iff_lookup_global_None. exact (kn_fresh _ _ _ _ _ _ data).
     * split.
       -- split; cbn; auto. exists [(kn,decl)]. reflexivity.
       -- exact (on_global_decl_d _ _ _ _ _ _ data).
 - destruct(ih found) as [prefix [valid [fresh [extension formed]]]].
   exists prefix. split; [exact valid|]. split; [exact fresh|]. split; [|exact formed].
   destruct extension as [same_universes [suffix same_declarations] same_retro].
   split; cbn in *; auto. exists((kn,decl)::suffix). cbn. now rw same_declarations.
Qed.
End Prefix.

Section Sources.
Context {cf:checker_flags} {gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc:GuardCheckerCorrect}.
Lemma nested_checking_prefix_sources (prefix:global_env) name md body
 (valid:wf_ext(prefix,md.(ind_universes)))
 (fresh:lookup_env prefix name=None)
 (formed:on_inductive (lift_typing typing) (prefix,md.(ind_universes)) name md)
 (selected:nth_error md.(ind_bodies) 0=Some body) :
 wf(arities_env (prefix,md.(ind_universes)) name md) *
 All(fun cd=>∑ T, typing (arities_env (prefix,md.(ind_universes)) name md)
   (smash_context [] md.(ind_params)) (nested_constructor_source name md body cd) T)
 body.(ind_ctors).
Proof.
 assert(staged:wf(arities_env (prefix,md.(ind_universes)) name md)).
 { destruct prefix as [univs declarations retro]. destruct valid as [[[universes] declarations_valid] [legal]].
   eapply wf_arities_env; try eassumption.
   now apply fresh_global_iff_lookup_global_None. }
 split; [exact staged|].
 pose proof(Alli_nth_error _ _ _ _ _ _ formed.(onInductives) selected) as checked_body.
 eapply All2_All_left; [exact checked_body.(onConstructors)|].
 intros cd sorts checked. destruct checked.(on_ctype) as [_ [s [typed _]]].
 rw checked.(cstr_eq) in typed.
 destruct(it_mkProd_or_LetIn_body md.(ind_params) _ _ _ _ typed) as [T tail].
 exists(expand_lets md.(ind_params) T).
 pose proof(nested_expand_lets_typed (wfΣ:=staged) md.(ind_params) [] _ _ tail) as expanded.
 rw /app_context app_nil_r in expanded. exact expanded.
Qed.

Theorem nested_declared_constructor_sources_prefix (Σ:global_env) name md body
 (valid:wf Σ) (declared:declared_inductive Σ (mkInd name 0) md body) :
 ∑ prefix:global_env,
 wf_ext(prefix,md.(ind_universes)) *
 ((lookup_env prefix name=None) *
 (strictly_extends_decls prefix Σ *
 (wf(arities_env (prefix,md.(ind_universes)) name md) *
 All(fun cd=>∑ T, typing (arities_env (prefix,md.(ind_universes)) name md)
   (smash_context [] md.(ind_params)) (nested_constructor_source name md body cd) T)
 body.(ind_ctors)))).
Proof.
 destruct declared as [mind selected].
 assert(found:lookup_env Σ name=Some(InductiveDecl md)).
 { exact (declared_minductive_to_gen (wfΣ:=valid) mind). }
 destruct(nested_lookup_checking_prefix Σ name (InductiveDecl md) valid found)
   as [prefix [valid_prefix [fresh [extension formed]]]].
 exists prefix. split; [exact valid_prefix|]. split; [exact fresh|]. split; [exact extension|].
 exact(nested_checking_prefix_sources prefix name md body valid_prefix fresh formed selected).
Qed.
End Sources.

Section Absence.
Context {cf:checker_flags} {gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext} (valid:wf Σ) name md
 (fresh:lookup_env Σ name=None) (staged:wf(arities_env Σ name md)).
Lemma nested_original_owner_absent_step Γ source target T
 (typed:typing (arities_env Σ name md) Γ source T)
 (step:positivity_step (arities_env Σ name md) Γ source target)
 (absent:no_ind_occ name source) : no_ind_occ name target.
Proof.
 eapply nested_no_ind_occ_step; [exact valid|exact fresh| |exact absent].
 exact(positivity_step_prefix staged (arities_positivity_prefix Σ name md) Γ source target step T typed).
Qed.
Lemma nested_original_owner_absent_reduction (injectivity:DeepTypeCtorInjStatement(arities_env Σ name md)) (heads:DeclarativeNeutralInjectivity(arities_env Σ name md))
 (normalization:C.DeepNormalizationIn(arities_env Σ name md)) Γ source target T
 (typed:typing (arities_env Σ name md) Γ source T)
 (reduced:positivity_reduction (arities_env Σ name md) Γ source target)
 (absent:no_ind_occ name source) : no_ind_occ name target.
Proof.
 eapply nested_no_ind_occ_reduction; [exact valid|exact fresh| |exact absent].
 exact(positivity_reduction_prefix staged (arities_positivity_prefix Σ name md)
   injectivity heads normalization Γ source target reduced T typed).
Qed.
End Absence.

Section AbstractionReduction.
Context {cf:checker_flags} {gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext} (valid:wf Σ) name md
 (fresh:lookup_env Σ name=None) (staged:wf(arities_env Σ name md))
 (marker:inductive) (u:Instance.t) (nrec:nat).
Theorem nested_original_abstraction_step : forall parameters Γ source output,
 abstract_nested_constructor (arities_env Σ name md) (mkInd name 0) marker u nrec parameters Γ source output ->
 forall T, typing (arities_env Σ name md) Γ source T ->
 forall target, positivity_step (arities_env Σ name md) Γ source target ->
 ∑ result,
 positivity_reduction (arities_env Σ name md) Γ output result *
 abstract_nested_constructor (arities_env Σ name md) (mkInd name 0) marker u nrec parameters Γ target result.
Proof.
 fix preserve 5. intros parameters Γ source output abstraction T typed target step.
 destruct abstraction as [parameters Γ source absent
 |parameters Γ args uniform absent
 |parameters Γ ind inst args outputs foreign fields
 |parameters Γ na sA sB A B A' B' domain body
 |parameters Γ na sA sB A B b A' b' domain body
 |parameters Γ source middle output reduction rest
 |parameters Γ s s' A A' inner].
 - exists target. split.
   + eapply pos_red_step; [exact step|apply pos_red_refl].
   + apply anc_closed. exact(nested_original_owner_absent_step valid name md fresh staged Γ source target T typed step absent).
 - exfalso. exact(@step_shape _ Γ _ _ step).
 - exfalso. exact(@step_shape _ Γ _ _ step).
 - exfalso. exact(@step_shape _ Γ _ _ step).
 - exfalso. exact(@step_shape _ Γ _ _ step).
 - change(positivity_reduction (arities_env Σ name md) Γ source middle) in reduction.
   destruct reduction as [source|source middle terminal first rest_steps].
   + exact(preserve _ _ _ _ rest T typed target step).
   + assert(same:middle=target) by (eapply positivity_step_deterministic; eassumption).
     subst target. exists output. split; [apply pos_red_refl|].
     eapply anc_reduction; [exact rest_steps|exact rest].
 - exfalso. exact(@step_shape _ Γ _ _ step).
Qed.

Theorem nested_original_abstraction_reduction (injectivity:DeepTypeCtorInjStatement(arities_env Σ name md))
 (heads:DeclarativeNeutralInjectivity(arities_env Σ name md))
 (normalization:C.DeepNormalizationIn(arities_env Σ name md))
 Γ source target (steps:positivity_reduction (arities_env Σ name md) Γ source target) :
 forall parameters output,
 abstract_nested_constructor (arities_env Σ name md) (mkInd name 0) marker u nrec parameters Γ source output ->
 forall T, typing (arities_env Σ name md) Γ source T ->
 ∑ result,
 positivity_reduction (arities_env Σ name md) Γ output result *
 abstract_nested_constructor (arities_env Σ name md) (mkInd name 0) marker u nrec parameters Γ target result.
Proof.
 induction steps as [source|source middle target step steps ih]; intros parameters output abstraction T typed.
 - exists output. split; [apply pos_red_refl|exact abstraction].
 - destruct(nested_original_abstraction_step parameters Γ source output abstraction T typed middle step)
     as [next [output_steps residual]].
   pose proof(positivity_step_typing staged injectivity heads normalization Γ source middle step T typed).1 as next_typed.
   destruct(ih parameters next residual T next_typed) as [result [remaining final]].
   exists result. split; [|exact final].
   assert(compose:forall a b c, positivity_reduction (arities_env Σ name md) Γ a b ->
     positivity_reduction (arities_env Σ name md) Γ b c -> positivity_reduction (arities_env Σ name md) Γ a c).
   { intros a b c first. induction first; intro last; [exact last|].
     eapply pos_red_step; [exact p|now apply IHfirst]. }
   exact(compose _ _ _ output_steps remaining).
Qed.
End AbstractionReduction.

(** * PCUICNestedPositivityResidualInstantiation *)

(** Residual abstractions after original source reduction survive declaration
    completion and actual-parameter instantiation. Preserved computational
    metadata permits removal of staged arities without typing symbolic outputs;
    checked environment extension then restores the full declaration prefix.
    The final corollaries retain nested argument/container positivity. These
    results concern selected head reductions, not normalization under children. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv PCUICPositivityReduction PCUICGuardSpecification PCUICWeakeningEnvTyp.
Import PCUICNormalInjectivity.
Import PCUICNestedPositivitySpec PCUICNestedPositivityTransport.
Import ssreflect ssrbool Lia.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Lemma nested_metadata_case_eliminable Σ ci p md body
 (lookup:lookup_inductive Σ ci.(ci_ind)=Some(md,body))
 (metadata:nested_case_head_metadata Σ ci p) : body.(ind_kelim)<>None.
Proof.
 unfold nested_case_head_metadata in metadata. rw lookup in metadata.
 destruct body.(ind_kelim); [discriminate|discriminate metadata].
Qed.
Section Prefix.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 (Σ Σ':global_env_ext)(prefix:positivity_environment_prefix Σ Σ').
Theorem nested_metadata_step_prefix Γ t result :
 positivity_step Σ' Γ t result -> nested_reduction_metadata Σ'.1 t ->
 positivity_step Σ Γ t result.
Proof.
 induction 1 as [na sA sB A B na' sA' sB' A' B' b a
 |na sB b B t T
 |c decl body u lookup has_body bodyclosed
 |ci k u args p brs br md body cd lookup relevant ctor branch count params closed binders
 |p u pars s defs idx args narg fn unfolds
 |p u pars s args u' arg found
 |defs idx args narg fn fixrel unfolds constructor
 |defs idx pre a suffix a' narg fn fixrel unfolds count step ih
 |na sA sB A B s s' f a
 |ci p s s' c brs md body lookup relevant
 |p u pars s0 s s' c
 |defs idx pre a suffix s s' x narg fn fixrel unfolds count lifted
 |na sA sB A B head head' a notfix step ih
 |ci p c c' brs md body lookup relevant step ih
 |p u pars s c c' step ih]; intro metadata.
 - apply pos_beta.
 - apply pos_zeta.
 - eapply pos_delta; [eapply positivity_prefix_constant; eassumption|exact has_body|exact bodyclosed].
 - cbn[nested_reduction_metadata] in metadata. apply andb_and in metadata as [head_metadata children].
   eapply pos_iota; try eassumption. eapply positivity_prefix_eliminable; [exact prefix|exact lookup|].
   exact(nested_metadata_case_eliminable _ _ _ _ _ lookup head_metadata).
 - eapply pos_cofix_proj; eassumption.
 - eapply pos_proj; eassumption.
 - eapply pos_fix; eassumption.
 - assert(selected:nth_error(pre++a::suffix)narg=Some a).
   { rw -count (nth_error_app_ge pre(a::suffix)#|pre| ltac:(lia)) Nat.sub_diag. reflexivity. }
   rw nested_reduction_metadata_spine in metadata. apply andb_and in metadata as [head_metadata arguments].
   eapply pos_fix_arg; try eassumption. apply ih.
   exact(nth_error_all selected (forallb_All _ _ arguments)).
 - apply pos_up_app.
 - cbn[nested_reduction_metadata] in metadata. apply andb_and in metadata as [head_metadata children].
   eapply pos_up_case; [|exact relevant].
   eapply positivity_prefix_eliminable; [exact prefix|exact lookup|].
   exact(nested_metadata_case_eliminable _ _ _ _ _ lookup head_metadata).
 - apply pos_up_proj.
 - eapply pos_up_fix_arg; eassumption.
 - cbn[nested_reduction_metadata] in metadata. apply andb_and in metadata as [head_metadata argument].
   apply pos_step_app; [exact notfix|now apply ih].
 - cbn[nested_reduction_metadata] in metadata. apply andb_and in metadata as [head_metadata children].
   apply andb_and in children as [main branches]. apply andb_and in main as [predicate_valid child].
   eapply pos_step_case; [|exact relevant|exact(ih child)].
   eapply positivity_prefix_eliminable; [exact prefix|exact lookup|].
   exact(nested_metadata_case_eliminable _ _ _ _ _ lookup head_metadata).
 - apply pos_step_proj. now apply ih.
Qed.
Theorem nested_metadata_reduction_prefix (wfΣ':wf Σ') Γ t result :
 positivity_reduction Σ' Γ t result -> nested_reduction_metadata Σ'.1 t ->
 positivity_reduction Σ Γ t result.
Proof.
 induction 1; intro metadata; [constructor|]. eapply pos_red_step.
 - exact(nested_metadata_step_prefix _ _ _ p metadata).
 - apply IHX. exact(nested_reduction_metadata_step wfΣ' _ _ _ p metadata).
Qed.
End Prefix.

Section Completion.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 (Σ completed:global_env_ext) name md
 (staged:wf(arities_env Σ name md)) (wfCompleted:wf completed)
 (extension:extends Σ.1 completed.1).
Theorem nested_metadata_arities_reduction_completed Γ t result
 (steps:positivity_reduction(arities_env Σ name md) Γ t result)
 (metadata:nested_reduction_metadata(arities_env Σ name md).1 t) :
 positivity_reduction completed Γ t result.
Proof.
 pose proof(nested_metadata_reduction_prefix Σ (arities_env Σ name md)
   (arities_positivity_prefix Σ name md) staged Γ t result steps metadata) as reduced.
 destruct Σ as [prefix universes], completed as [global target_universes].
 pose proof(weakening_env_positivity_reduction prefix global universes Γ t result
   wfCompleted extension reduced) as weakened.
 exact(nested_positivity_reduction_universes global universes target_universes Γ t result weakened).
Qed.
End Completion.

Section ResidualInstantiation.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ) name md (fresh:lookup_env Σ name=None)
 (staged:wf(arities_env Σ name md)) (injectivity:DeepTypeCtorInjStatement(arities_env Σ name md))
 (neutral_heads:DeclarativeNeutralInjectivity(arities_env Σ name md))
 (staged_normalization:PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn(arities_env Σ name md))
 (completed:global_env_ext)(wfCompleted:wf completed)(extension:extends Σ.1 completed.1).
Theorem nested_original_instantiated_output_reduction marker u nrec parameters Γ source output T target
 (abstraction:abstract_nested_constructor(arities_env Σ name md)(mkInd name 0) marker u nrec parameters Γ source output)
 (typed:typing(arities_env Σ name md)Γ source T)
 (steps:positivity_reduction(arities_env Σ name md)Γ source target)
 instance actual Δ :
 ∑ result,
 abstract_nested_constructor(arities_env Σ name md)(mkInd name 0) marker u nrec parameters Γ target result *
 positivity_reduction completed Δ (nested_constructor_instance instance actual output)
   (nested_constructor_instance instance actual result).
Proof.
 destruct(nested_original_abstraction_reduction valid name md fresh staged marker u nrec
   injectivity neutral_heads staged_normalization Γ source target steps parameters output abstraction T typed) as [result [reduces residual]].
 exists result. split; [exact residual|].
 eapply positivity_reduction_context. apply nested_positivity_reduction_constructor_instance.
 eapply nested_metadata_arities_reduction_completed; [exact staged|exact wfCompleted|exact extension|exact reduces|].
 eapply nested_abstraction_reduction_metadata; [exact staged|exact abstraction|].
 exact(nested_typed_reduction_metadata staged typed).
Qed.
Theorem nested_original_instantiated_positive_residual marker u nrec parameters Γ source output T target
 (abstraction:abstract_nested_constructor(arities_env Σ name md)(mkInd name 0) marker u nrec parameters Γ source output)
 (typed:typing(arities_env Σ name md)Γ source T)
 (steps:positivity_reduction(arities_env Σ name md)Γ source target)
 instance actual Δ current block heads head head_instance
 (positive:nested_positive_container completed current block heads Δ head head_instance
   (nested_constructor_instance instance actual output)) :
 ∑ result,
 abstract_nested_constructor(arities_env Σ name md)(mkInd name 0) marker u nrec parameters Γ target result *
 nested_positive_container completed current block heads Δ head head_instance
   (nested_constructor_instance instance actual result).
Proof.
 destruct(nested_original_instantiated_output_reduction marker u nrec parameters Γ source output T target
   abstraction typed steps instance actual Δ) as [result [residual reduced]].
 exists result. split; [exact residual|]. eapply nested_positive_container_reduction; eassumption.
Qed.
Theorem nested_original_instantiated_argument_residual marker u nrec parameters Γ source output T target
 (abstraction:abstract_nested_constructor(arities_env Σ name md)(mkInd name 0) marker u nrec parameters Γ source output)
 (typed:typing(arities_env Σ name md)Γ source T)
 (steps:positivity_reduction(arities_env Σ name md)Γ source target)
 instance actual Δ current block heads
 (fresh_current:lookup_env completed current=None)
 (positive:nested_positive_argument completed current block heads Δ
   (nested_constructor_instance instance actual output)) :
 ∑ result,
 abstract_nested_constructor(arities_env Σ name md)(mkInd name 0) marker u nrec parameters Γ target result *
 nested_positive_argument completed current block heads Δ
   (nested_constructor_instance instance actual result).
Proof.
 destruct(nested_original_instantiated_output_reduction marker u nrec parameters Γ source output T target
   abstraction typed steps instance actual Δ) as [result [residual reduced]].
 exists result. split; [exact residual|].
 eapply(nested_positive_argument_reduction wfCompleted current block fresh_current); eassumption.
Qed.
End ResidualInstantiation.

(** * PCUICNestedPositivityParameterDescent *)

(** Direct parameter descent through constructor substitution. A constructor
    field that reduces to a formal parameter exposes an actual argument of the
    original container, with a strictly smaller normal-form rank. The rank is
    unchanged by lifting under the constructor's local binders. Higher-order
    applications of parameters require a separate argument. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICLiftSubst PCUICNestedPositivity PCUICSigmaCalculus PCUICAnnotatedTypingBoundary.
Import PCUICNormalForms PCUICNormalRenaming PCUICNormalCertificate PCUICNormalCertificateRename PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICNestedPositivityTransport PCUICNestedPositivitySpec TemplateDirectInductiveCorrectness.
Import ssreflect ssrbool Lia.
Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Lemma nested_nf_rename_sizes n : forall f,
 (nf_size(rename_nf f n)=nf_size n) *
 ((nf_size(rename_nf_ctx f n)=nf_size n) *
 (forall k,nf_size(rename_nf_mfix k f n)=nf_size n)).
Proof.
 induction n using(well_founded_induction_type(well_founded_ltof _ nf_size)).
 rename H into ih. intro f.
 assert(main:nf_size(rename_nf f n)=nf_size n).
 { destruct n;rw ?rename_nf_case ?rename_nf_branch ?rename_nf_fix ?rename_nf_cofix;
     cbn[rename_nf nf_size];try reflexivity.
   all:repeat match goal with
   | |- context[nf_size(rename_nf ?g ?x)] => rw (fst(ih x ltac:(unfold ltof;cbn[nf_size];lia) g))
   | |- context[nf_size(rename_nf_ctx ?g ?x)] => rw (fst(snd(ih x ltac:(unfold ltof;cbn[nf_size];lia) g)))
   | |- context[nf_size(rename_nf_mfix ?k ?g ?x)] => rw (snd(snd(ih x ltac:(unfold ltof;cbn[nf_size];lia) g))k)
   end.
   all:reflexivity. }
 split;[exact main|split].
 - destruct n;try exact main.
   rw rename_nf_ctx_cons. cbn[nf_size].
   rw (fst(snd(ih n2 ltac:(unfold ltof;cbn[nf_size];lia) f))). f_equal. f_equal.
   destruct n1;cbn[rename_nf_decl];
     try match goal with |- nf_size(rename_nf ?g ?x)=_ =>
       exact(fst(ih x ltac:(unfold ltof;cbn[nf_size];lia) g)) end.
   all:cbn[nf_size].
   all:repeat match goal with
   | |- context[nf_size(rename_nf ?g ?x)] => rw (fst(ih x ltac:(unfold ltof;cbn[nf_size];lia) g)) end.
   all:reflexivity.
 - intro k. destruct n;try exact main.
   rw rename_nf_mfix_cons. cbn[nf_size].
   rw (snd(snd(ih n2 ltac:(unfold ltof;cbn[nf_size];lia) f))k). f_equal. f_equal.
   destruct n1;cbn[rename_nf_def];
     try match goal with |- nf_size(rename_nf ?g ?x)=_ =>
       exact(fst(ih x ltac:(unfold ltof;cbn[nf_size];lia) g)) end.
   all:cbn[nf_size].
   all:repeat match goal with
   | |- context[nf_size(rename_nf ?g ?x)] => rw (fst(ih x ltac:(unfold ltof;cbn[nf_size];lia) g)) end.
   all:reflexivity.
Qed.
Lemma nested_nf_rename_core_sizes n : forall f,
 (nf_core_size(rename_nf f n)=nf_core_size n) *
 ((nf_core_size(rename_nf_ctx f n)=nf_core_size n) *
 (forall k,nf_core_size(rename_nf_mfix k f n)=nf_core_size n)).
Proof.
 induction n using(well_founded_induction_type(well_founded_ltof _ nf_size)).
 rename H into ih. intro f.
 assert(main:nf_core_size(rename_nf f n)=nf_core_size n).
 { destruct n;rw ?rename_nf_case ?rename_nf_branch ?rename_nf_fix ?rename_nf_cofix;
     cbn[rename_nf nf_core_size];try reflexivity.
   all:repeat match goal with
   | |- context[nf_core_size(rename_nf ?g ?x)] => rw (fst(ih x ltac:(unfold ltof;cbn[nf_size];lia) g))
   | |- context[nf_core_size(rename_nf_ctx ?g ?x)] => rw (fst(snd(ih x ltac:(unfold ltof;cbn[nf_size];lia) g)))
   | |- context[nf_core_size(rename_nf_mfix ?k ?g ?x)] => rw (snd(snd(ih x ltac:(unfold ltof;cbn[nf_size];lia) g))k)
   end.
   all:reflexivity. }
 split;[exact main|split].
 - destruct n;try exact main.
   rw rename_nf_ctx_cons. cbn[nf_core_size].
   rw (fst(snd(ih n2 ltac:(unfold ltof;cbn[nf_size];lia) f))). f_equal. f_equal.
   destruct n1;cbn[rename_nf_decl];
     try match goal with |- nf_core_size(rename_nf ?g ?x)=_ =>
       exact(fst(ih x ltac:(unfold ltof;cbn[nf_size];lia) g)) end.
   all:cbn[nf_core_size].
   all:repeat match goal with
   | |- context[nf_core_size(rename_nf ?g ?x)] => rw (fst(ih x ltac:(unfold ltof;cbn[nf_size];lia) g)) end.
   all:reflexivity.
 - intro k. destruct n;try exact main.
   rw rename_nf_mfix_cons. cbn[nf_core_size].
   rw (snd(snd(ih n2 ltac:(unfold ltof;cbn[nf_size];lia) f))k). f_equal. f_equal.
   destruct n1;cbn[rename_nf_def];
     try match goal with |- nf_core_size(rename_nf ?g ?x)=_ =>
       exact(fst(ih x ltac:(unfold ltof;cbn[nf_size];lia) g)) end.
   all:cbn[nf_core_size].
   all:repeat match goal with
   | |- context[nf_core_size(rename_nf ?g ?x)] => rw (fst(ih x ltac:(unfold ltof;cbn[nf_size];lia) g)) end.
   all:reflexivity.
Qed.
Lemma nested_nf_rename_core_size f n : nf_core_size(rename_nf f n)=nf_core_size n.
Proof. exact(fst(nested_nf_rename_core_sizes n f)). Qed.
Lemma nested_nf_rename_size f n : nf_size(rename_nf f n)=nf_size n.
Proof. exact(fst(nested_nf_rename_sizes n f)). Qed.

Section Rank.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ).
Lemma nested_normal_lift Γ Ξ t n A nA s
 (local:wf_local Σ(Γ,,,Ξ))(normal:C.deep_normal Σ Γ t n A nA s):
 C.deep_normal Σ(Γ,,,Ξ)(lift0 #|Ξ| t)(rename_nf(lift_renaming #|Ξ| 0)n)
   (lift0 #|Ξ| A)(rename_nf(lift_renaming #|Ξ| 0)nA)s.
Proof.
 unfold C.deep_normal. rw !lift_rename.
 exact(certified_derivation_rename(wfΣ:=valid)normal _ _ (nren_weaken local)).
Qed.
Lemma nested_term_below_lift Γ Ξ t bound
 (local:wf_local Σ(Γ,,,Ξ))(below:nested_term_below (Σ:=Σ) Γ t bound):
 nested_term_below (Σ:=Σ)(Γ,,,Ξ)(lift0 #|Ξ| t)bound.
Proof.
 destruct below as[n[A[nA[s[normal smaller]]]]].
 exists(rename_nf(lift_renaming #|Ξ| 0)n),(lift0 #|Ξ| A),
   (rename_nf(lift_renaming #|Ξ| 0)nA),s. split.
 - exact(nested_normal_lift _ _ _ _ _ _ _ local normal).
 - now rw nested_nf_rename_core_size.
Qed.
Context(injectivity:DeepTypeCtorInjStatement Σ)(neutral_heads:DeclarativeNeutralInjectivity Σ)(normalization:C.DeepNormalizationIn Σ)
 (comparison:DeclarativeComparisonInjectivity Σ).
Lemma nested_term_below_reduction Γ t result bound
 (steps:positivity_reduction Σ Γ t result):
 nested_term_below(Σ:=Σ)Γ t bound -> nested_term_below(Σ:=Σ)Γ result bound.
Proof.
 induction steps as[t|t middle result step steps ih];intro below;[exact below|].
 apply ih. destruct below as[n[A[nA[s[normal smaller]]]]].
 exists n,A,nA,s. split;[|exact smaller].
 exact(nested_normal_reduct valid injectivity neutral_heads normalization _ _ _ _ _ _ _ normal step).
Qed.

Theorem nested_actual_parameter_rank Γ Ξ ind u args n T nT s count index parameter
 (normal:C.deep_normal Σ Γ(tInd ind u args)n T nT s)
 (selected:nth_error(List.rev(firstn count args))index=Some parameter)
 (local:wf_local Σ(Γ,,,Ξ)):
 nested_term_below (Σ:=Σ)(Γ,,,Ξ)(lift0 #|Ξ| parameter)(nf_core_size n).
Proof.
 apply nested_term_below_lift;[exact local|].
 pose proof(nested_inductive_term_children valid injectivity neutral_heads normalization comparison
   _ _ _ _ _ _ _ _ normal)as children.
 exact(All_nth_error _ _ _ _ _ (All_rev _ _ _ (All_firstn children))selected).
Qed.
End Rank.

Lemma nested_substitution_parameter values offset index parameter
 (selected:nth_error values index=Some parameter):
 subst values offset(tRel(offset+index))=lift0 offset parameter.
Proof.
 cbn. assert(above:Nat.leb offset(offset+index)=true)by(apply Nat.leb_le;lia).
 rw above. replace(offset+index-offset)%nat with index by lia. now rw selected.
Qed.

Section VariableSource.
Context {cf:checker_flags}(Σ:global_env_ext)(owner marker:inductive)(u:Instance.t)(nrec:nat).
Lemma nested_abstraction_variable_inv : forall parameters Γ source output,
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 forall index, source=tRel index -> output=tRel index.
Proof.
 fix invert 5. intros parameters Γ source output abstraction index same.
 destruct abstraction as[parameters Γ t absent
 |parameters Γ args uniform absent
 |parameters Γ ind inst args outputs foreign fields
 |parameters Γ na sa sb A B Aout Bout domain body
 |parameters Γ na sa sb A B b Aout bout domain body
 |parameters Γ t middle output reduction rest
 |parameters Γ s s' A A' inner];try discriminate same.
 - exact same.
 - change(positivity_reduction Σ Γ t middle)in reduction.
   destruct reduction as[t|t next middle step steps].
   + exact(invert _ _ _ _ rest _ same).
   + rw same in step. exfalso. exact(@step_shape Σ Γ _ _ step).
Qed.
End VariableSource.

Section Residual.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)name md(fresh:lookup_env Σ name=None)
 (staged:wf(arities_env Σ name md))(injectivity:DeepTypeCtorInjStatement(arities_env Σ name md))
 (neutral_heads:DeclarativeNeutralInjectivity(arities_env Σ name md))
 (staged_normalization:PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn(arities_env Σ name md))
 (completed:global_env_ext)(wfCompleted:wf completed)(extension:extends Σ.1 completed.1).
Theorem nested_original_parameter_reduction marker u nrec parameters Γ source output T
 offset index instance actual parameter Δ
 (abstraction:abstract_nested_constructor(arities_env Σ name md)(mkInd name 0)marker u nrec
   parameters Γ source output)
 (typed:typing(arities_env Σ name md)Γ source T)
 (steps:positivity_reduction(arities_env Σ name md)Γ source(tRel(offset+index)))
 (selected:nth_error(List.rev actual)index=Some parameter):
 positivity_reduction completed Δ
   (subst(List.rev actual)offset(subst_instance instance output))(lift0 offset parameter).
Proof.
 destruct(nested_original_abstraction_reduction valid name md fresh staged marker u nrec
   injectivity neutral_heads staged_normalization Γ source(tRel(offset+index))steps parameters output abstraction T typed)
   as[result[reduces residual]].
 pose proof(nested_abstraction_variable_inv _ _ _ _ _ _ _ _ _ residual _ eq_refl)as same.
 subst result.
 pose proof(nested_typed_reduction_metadata staged typed)as metadata.
 assert(output_metadata:nested_reduction_metadata(arities_env Σ name md).1 output).
 { eapply nested_abstraction_reduction_metadata;[exact staged|exact abstraction|exact metadata]. }
 pose proof(nested_metadata_arities_reduction_completed _ _ _ _ staged wfCompleted extension
   _ _ _ reduces output_metadata)as completed_steps.
 pose proof(nested_positivity_reduction_instance completed instance _ _ _ completed_steps)as instantiated.
 pose proof(nested_positivity_reduction_substitution completed(List.rev actual)offset _ _ _ instantiated)as substituted.
 cbn[subst_instance subst_instance_constr]in substituted.
 rw (nested_substitution_parameter _ _ _ _ selected)in substituted.
 eapply positivity_reduction_context;exact substituted.
Qed.
End Residual.

(** Substitution alone cannot create a new inductive head anywhere else. This
    dichotomy deliberately excludes steps activated by substitution, such as a
    beta redex whose function was a parameter. *)
Lemma nested_substitution_inductive_origin values offset source ind u args
 (shape:subst values offset source=tInd ind u args):
 (∑ original, (source=tInd ind u original) *
   (args=map(subst values offset)original)) +
 (∑ index parameter, (source=tRel(offset+index)) *
   ((nth_error values index=Some parameter) *
   (lift0 offset parameter=tInd ind u args))).
Proof.
 destruct source;cbn[subst]in shape;try discriminate shape.
 - destruct(Nat.leb offset n)eqn:above;[|discriminate shape].
   destruct(nth_error values(n-offset))as[parameter|]eqn:selected;[|discriminate shape].
   right. exists(n-offset),parameter. split.
   + apply Nat.leb_le in above. f_equal;lia.
   + split;assumption.
 - injection shape as <- <- <-. left. eexists. split;reflexivity.
Qed.

Section ParameterRankResidual.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)name md(fresh:lookup_env Σ name=None)
 (staged:wf(arities_env Σ name md))(injectivity:DeepTypeCtorInjStatement(arities_env Σ name md))
 (neutral_heads:DeclarativeNeutralInjectivity(arities_env Σ name md))
 (staged_normalization:C.DeepNormalizationIn(arities_env Σ name md))
 (completed:global_env_ext)(wfCompleted:wf completed)(extension:extends Σ.1 completed.1)
 (completed_injectivity:DeepTypeCtorInjStatement completed)
 (normalization:C.DeepNormalizationIn completed)
 (comparison:DeclarativeComparisonInjectivity completed).
Theorem nested_original_parameter_descent marker u nrec parameters Γ source output T
 index instance rootΓ Ξ ind actual n A nA s count parameter
 (abstraction:abstract_nested_constructor(arities_env Σ name md)(mkInd name 0)marker u nrec
   parameters Γ source output)
 (typed:typing(arities_env Σ name md)Γ source T)
 (steps:positivity_reduction(arities_env Σ name md)Γ source(tRel(#|Ξ|+index)))
 (normal:C.deep_normal completed rootΓ(tInd ind instance actual)n A nA s)
 (selected:nth_error(List.rev(firstn count actual))index=Some parameter)
 (local:wf_local completed(rootΓ,,,Ξ)):
 positivity_reduction completed(rootΓ,,,Ξ)
   (subst(List.rev(firstn count actual))#|Ξ|(subst_instance instance output))
   (lift0 #|Ξ| parameter) *
 nested_term_below(Σ:=completed)(rootΓ,,,Ξ)(lift0 #|Ξ| parameter)(nf_core_size n).
Proof.
 split.
 - eapply(nested_original_parameter_reduction valid name md fresh staged injectivity neutral_heads
     staged_normalization completed wfCompleted extension);eassumption.
 - exact(nested_actual_parameter_rank wfCompleted completed_injectivity (comparison_neutral_injectivity comparison) normalization comparison
     _ _ _ _ _ _ _ _ _ _ _ _ normal selected local).
Qed.
End ParameterRankResidual.

(** This entry point obtains the normal certificates from the existing kernel
    contract. It adds no normalization or accessibility obligation to callers. *)
Theorem nested_typed_actual_parameter_rank
 {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)(assumptions:direct_kernel_assumptions)
 Γ Ξ ind u args T count index parameter
 (typed:typing Σ Γ(tInd ind u args)T)
 (selected:nth_error(List.rev(firstn count args))index=Some parameter)
 (local:wf_local Σ(Γ,,,Ξ)):
 ∥∑ n nT s, C.deep_normal Σ Γ(tInd ind u args)n T nT s *
   (forall target, positivity_reduction Σ(Γ,,,Ξ)(lift0 #|Ξ| parameter)target ->
    nested_term_below(Σ:=Σ)(Γ,,,Ξ)target(nf_core_size n))∥.
Proof.
 destruct(kernel_injectivity assumptions Σ valid)as[injectivity].
 destruct(kernel_normalization assumptions Σ valid)as[normalization].
 destruct(kernel_comparison assumptions Σ valid)as[comparison].
 destruct(annotated_typing_boundary(wfΣ:=valid)typed)as[s sorted].
 destruct(@C.deep_type_normalization_in _ _ Σ normalization _ _ _ _ typed sorted)
   as[nT[n normal]].
 apply sq. exists n,nT,s. split;[exact normal|]. intros target reduced.
 eapply nested_term_below_reduction;[exact valid|exact injectivity|exact(comparison_neutral_injectivity comparison)|exact normalization|exact reduced|].
 exact(nested_actual_parameter_rank valid injectivity (comparison_neutral_injectivity comparison) normalization comparison
   _ _ _ _ _ _ _ _ _ _ _ _ normal selected local).
Qed.

(** * PCUICNestedPositivityHigherOrderDescent *)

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
Import Equations.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICLiftSubst PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICTelescopeWf.
Import PCUICNormalForms PCUICNormalRenaming PCUICNormalCertificate PCUICNormalComplete PCUICNormalSound PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComparisonSteps PCUICComputationalNormalComparison PCUICComputationalNormalSound.
Import PCUICNestedPositivitySpec TemplateDirectInductiveCorrectness.
Import ssreflect ssrbool Lia.
Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section HigherOrder.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)(injectivity:DeepTypeCtorInjStatement Σ)
 (normalization:C.DeepNormalizationIn Σ)(comparison:DeclarativeComparisonInjectivity Σ).
Lemma nested_normal_rank_retype Γ f n T nT s U
 (normal:C.deep_normal Σ Γ f n T nT s)(typed:typing Σ Γ f U):
 ∑ m nU su, C.deep_normal Σ Γ f m U nU su * (nf_core_size m=nf_core_size n).
Proof.
 destruct(annotated_typing_boundary(wfΣ:=valid)typed)as[su sorted].
 destruct(@C.deep_type_normalization_in _ _ Σ normalization _ _ _ _ typed sorted)
   as[nU[m retyped]].
 exists m,nU,su. split;[exact retyped|].
 pose proof(C.deep_normal_soundness Σ _ _ _ _ _ _ normal)as original.
 pose proof(C.deep_type_has_type Σ _ _ _ _(C.deep_normal_boundary Σ _ _ _ _ _ _ normal))as original_sorted.
 destruct(joint_comparison_induction valid normalization injectivity comparison(S(nf_size n)))
   as[_[terms _]].
 symmetry. apply(nested_nf_eqb_core_size Σ).
 exact(terms n ltac:(lia) Γ Γ f f T U m nT nU s su T
   (normal_ctx_bridge_refl(typing_wf_local typed)) normal retyped ltac:(apply cumul_Refl; exact original)).
Qed.

(** Conversion changes syntax and cached annotations without changing the
    normal-form rank. This also covers supplied arguments that compute to
    the canonical fresh variables used by function certificates. *)
Lemma nested_normal_rank_conversion Γ f g T n A nA s
 (normal:C.deep_normal Σ Γ f n A nA s)
 (converted:cumulSpec0 typing Σ Γ Conv f g T):
 ∑ m nB, C.deep_normal Σ Γ g m A nB s * (nf_core_size m=nf_core_size n).
Proof.
 pose proof(C.deep_normal_soundness Σ _ _ _ _ _ _ normal)as typed.
 pose proof(C.deep_type_has_type Σ _ _ _ _(C.deep_normal_boundary Σ _ _ _ _ _ _ normal))as sorted.
 pose proof(conversion_retype valid converted typed)as retyped.
 pose proof(cumul_typing valid _ _ _ _ _ retyped).2 as target_typed.
 destruct(@C.deep_type_normalization_in _ _ Σ normalization _ _ _ _ target_typed sorted)
   as[nB[m target_normal]].
 exists m,nB. split;[exact target_normal|].
 symmetry. apply(nested_nf_eqb_core_size Σ).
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
   (tApp na sa sb(lift0 1 A)(lift 1 1 B)(lift0 1 f)(tRel 0))(nf_core_size n).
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
         * cbn[nf_core_size];lia.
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
   pose proof(nested_nf_eqb_core_size Σ _ _ equal)as size. cbn[nf_core_size];lia.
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
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}(Σ:global_env_ext).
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
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)(injectivity:DeepTypeCtorInjStatement Σ)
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
 - destruct(positivity_step_typing valid injectivity (comparison_neutral_injectivity comparison) normalization _ _ _ p _ typed)as[next converted].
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
 nested_term_below(Σ:=Σ)Δ target(nf_core_size n).
Proof.
 depelim frontier.
 assert(below:nested_term_below(Σ:=Σ)Γ f(S(nf_core_size n))).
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
 remember(nf_core_size n)as rank eqn:size.
 revert Γ f n T nT s normal size.
 induction rank using lt_wf_ind.
 intros Γ f n T nT s normal size. constructor. intros[Δ target][frontier].
 destruct(nested_parameter_application_frontier_rank _ _ _ _ _ _ _ _ normal frontier)
   as[m[U[nU[su[certificate smaller]]]]].
 eapply H;[rw size;exact smaller|exact certificate|reflexivity].
Qed.
End ResidualRank.

Theorem nested_typed_higher_order_parameter_rank
 {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)(assumptions:direct_kernel_assumptions)
 Γ ind u args T count index parameter
 (typed:typing Σ Γ(tInd ind u args)T)
 (selected:nth_error(List.rev(firstn count args))index=Some parameter):
 ∥∑ n nT s, C.deep_normal Σ Γ(tInd ind u args)n T nT s *
   (forall Δ target,nested_parameter_residual Σ Γ parameter Δ target ->
    nested_term_below(Σ:=Σ)Δ target(nf_core_size n))∥.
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
 {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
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

(** * PCUICNestedPositivityTypedSourceNormalization *)

Import PCUICWeakeningEnvTyp.
(** Source traversal for typed abstraction. Proof inhabitants are leaves;
    nonproof head steps consume their certified weak-head reduction, and
    structural visits decrease normal-form size in the actual child context. *)
Import Equations.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICAnnotatedTypingBoundary PCUICSigmaCalculus PCUICLiftSubst.
Import PCUICNormalCertificate PCUICNormalForms PCUICNormalRenaming PCUICNormalComplete PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICComputationalNormalSound.
Import PCUICNestedPositivityAbstraction TemplateNestedPositivityReflection.
Import ssreflect ssrbool Lia.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Definition nested_typed_source_descent {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}
 (Σ:global_env_ext)(child parent:context*term):Prop:=
 nested_source_descent Σ child parent /\ ∥nested_typed_nonproof Σ parent.1 parent.2∥.
Section Normalization.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)(injectivity:DeepTypeCtorInjStatement Σ)
 (normalization:C.DeepNormalizationIn Σ)(comparison:DeclarativeComparisonInjectivity Σ).
Lemma nested_lambda_body_context_rank Γ na sa sb A B b n T nT s
 (normal:C.deep_normal Σ Γ(tLambda na sa sb A B b)n T nT s):
 nested_term_below(Σ:=Σ)(Γ,,vass na sa A)b(nf_core_size n).
Proof.
 pose proof(C.deep_normal_soundness Σ _ _ _ _ _ _ normal)as typed.
 pose proof(ComputationalSoundness.annotated_lambda_principal_typing typed)as principal.
 destruct(nested_normal_rank_retype valid injectivity normalization comparison
   _ _ _ _ _ _ _ normal principal)as[m[nU[su[retyped size]]]].
 destruct(nested_fresh_application_rank valid injectivity normalization comparison
   _ _ _ _ _ _ _ _ _ _ retyped)as[k[U[nV[sv[applied smaller]]]]].
 assert(step:positivity_step Σ (Γ,,vass na sa A)
   (tApp na sa sb(lift0 1 A)(lift 1 1 B)(lift0 1(tLambda na sa sb A B b))(tRel 0)) b).
 { replace b with (subst0 [tRel 0](lift 1 1 b)) at 2.
   - constructor.
   - rw (subst_reli_lift_id 0 0 b (Nat.le_refl 0)) lift0_id. reflexivity. }
 exists k,U,nV,sv. split.
 - exact(nested_normal_reduct valid injectivity (comparison_neutral_injectivity comparison) normalization _ _ _ _ _ _ _ applied step).
 - lia.
Qed.
Lemma nested_source_exact_context_rank Γ t Δ child n T nT s
 (normal:C.deep_normal Σ Γ t n T nT s)
 (edge:nested_source_descent Σ (Δ,child)(Γ,t)):
 ∥ ((Δ=Γ)*positivity_step Σ Γ t child) + nested_term_below(Σ:=Σ)Δ child(nf_core_size n)
   + ((Δ = Γ) * (∑ s s', t = tUp s s' child) * ∑ m U nU su, C.deep_normal Σ Γ child m U nU su * (nf_core_size m = nf_core_size n)) ∥.
Proof.
 depelim edge.
 - apply sq;left;right. exact(nested_product_term_children valid injectivity (comparison_neutral_injectivity comparison) normalization comparison _ _ _ _ _ _ _ _ _ _ normal).1.
 - apply sq;left;right. exact(nested_product_term_children valid injectivity (comparison_neutral_injectivity comparison) normalization comparison _ _ _ _ _ _ _ _ _ _ normal).2.
 - apply sq;left;right. exact(nested_lambda_normal_children valid injectivity (comparison_neutral_injectivity comparison) normalization comparison _ _ _ _ _ _ _ _ _ _ _ normal).1.
 - apply sq;left;right. exact(nested_lambda_body_context_rank _ _ _ _ _ _ _ _ _ _ _ normal).
 - match goal with member:In _ _ |- _ =>
     destruct(All_In _ _ _ member(nested_inductive_term_children valid injectivity (comparison_neutral_injectivity comparison) normalization comparison _ _ _ _ _ _ _ _ normal))as[below]end.
   apply sq;left;right;exact below.
 - apply sq;left;left;split;[reflexivity|assumption].
 - apply sq;right. split; [split; [reflexivity|do 2 eexists; reflexivity]|].
   destruct(nested_up_child valid injectivity normalization comparison _ _ _ _ _ _ _ _ normal) as [m [nS [cert size]]].
   do 4 eexists. split; [exact cert|exact size].
Qed.
Lemma nested_nonproof_normal_sort Γ t n T nT s
 (normal:C.deep_normal Σ Γ t n T nT s)(nonproof:nested_typed_nonproof Σ Γ t):
 Sort.is_sprop s=false.
Proof.
 destruct s;try reflexivity. exfalso.
 eapply(nested_typed_nonproof_excludes_proof valid injectivity normalization Γ t T nonproof).
 - exact(C.deep_normal_soundness Σ _ _ _ _ _ _ normal).
 - exact(C.deep_type_has_type Σ _ _ _ _(C.deep_normal_boundary Σ _ _ _ _ _ _ normal)).
Qed.
Theorem nested_typed_source_normal_accessible Γ t n T nT s
 (normal:C.deep_normal Σ Γ t n T nT s):
 Acc(nested_typed_source_descent Σ)(Γ,t).
Proof.
 remember(nf_core_size n)as bound eqn:rank. revert Γ t n T nT s normal rank.
 induction bound using lt_wf_ind. intros Γ t n T nT s normal rank.
 destruct(Sort.is_sprop s)eqn:proof_sort.
 { constructor. intros child[edge[nonproof]].
   pose proof(nested_nonproof_normal_sort _ _ _ _ _ _ normal nonproof). congruence. }
 assert(head:Acc(nested_head_descent Σ Γ) t).
 { apply(nested_head_typed_accessible valid injectivity (comparison_neutral_injectivity comparison) normalization).
   exists T, s. split; [split|exact proof_sort].
   - exact(C.deep_normal_soundness Σ _ _ _ _ _ _ normal).
   - exact(C.deep_type_has_type Σ _ _ _ _(C.deep_normal_boundary Σ _ _ _ _ _ _ normal)). }
 enough(general:forall x, Acc(nested_head_descent Σ Γ) x -> forall t n T nT s,
   C.deep_normal Σ Γ t n T nT s -> Sort.is_sprop s = false -> bound = nf_core_size n ->
   source_surface_core t = source_surface_core x -> Acc(nested_typed_source_descent Σ)(Γ,t)).
 { exact(general t head t n T nT s normal proof_sort rank eq_refl). }
 clear t n T nT s normal rank head proof_sort.
 intros x head. induction head as [x below head_ih].
 intros t n T nT s normal proof_sort rank core_same.
 remember(nested_root_lifts t) as lifts eqn:depth.
 revert t n T nT s normal proof_sort rank core_same depth.
 induction lifts as [lifts lifts_ih] using lt_wf_ind. intros t n T nT s normal proof_sort rank core_same depth.
 constructor. intros [Δ child] [edge _].
 destruct(nested_source_exact_context_rank _ _ _ _ _ _ _ _ normal edge) as [choice].
 destruct choice as [[[same step] | [m [U [nU [su [next smaller]]]]]]|[[same [s0 [s1 shape]]] [m [U [nU [su [next size]]]]]]].
 - subst Δ. destruct(term_up_shape t) as [[a [b [t0 ->]]]|unlifted].
   + exfalso. exact(positivity_step_not_up _ _ _ _ _ step).
   + rewrite(surface_core_unlifted t unlifted) in core_same.
     refine(head_ih child _ child n T nT s
       (nested_normal_reduct valid injectivity (comparison_neutral_injectivity comparison) normalization _ _ _ _ _ _ _ normal step) proof_sort rank eq_refl).
     unfold nested_head_descent. rewrite -core_same. exact(sq step).
 - exact(H (nf_core_size m) (ltac:(lia)) Δ child m U nU su next eq_refl).
 - subst Δ t. cbn in depth, core_same.
   destruct(Sort.is_sprop su) eqn:child_sort.
   + constructor. intros grand [_ [nonproof]].
     pose proof(nested_nonproof_normal_sort _ _ _ _ _ _ next nonproof). congruence.
   + exact(lifts_ih (nested_root_lifts child) ltac:(lia) child m U nU su next child_sort ltac:(lia) core_same eq_refl).
Qed.
Theorem nested_typed_source_accessible Γ t T(typed:typing Σ Γ t T):
 Acc(nested_typed_source_descent Σ)(Γ,t).
Proof.
 destruct(annotated_typing_boundary(wfΣ:=valid)typed)as[s sorted].
 destruct(@C.deep_type_normalization_in _ _ Σ normalization _ _ _ _ typed sorted)as[nT[n normal]].
 exact(nested_typed_source_normal_accessible _ _ _ _ _ _ normal).
Qed.
End Normalization.

(** * PCUICNestedPositivityTypeNormalization *)

(** Local inspection of types descends through products and selected head
    reductions only. Deep type certificates retain those head reductions even
    in SProp mode. Thus this relation is accessible without proof-body
    normalization. It excludes recursive visits into inductive arguments and
    lambda bodies, and does not include container openings. *)
Import Equations.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICWfUniverses PCUICWeakeningEnvTyp.
Import PCUICNormalForms PCUICNormalRenaming PCUICNormalCertificate PCUICNormalComplete PCUICNormalInjectivity.
Import TemplateNestedPositivityReflection PCUICNestedPositivitySpec.
Import ssreflect ssrbool Lia Wellfounded.Inclusion.
Import PCUICNestedPositivityAbstraction.
Local Open Scope type_scope.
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
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)(injectivity:DeepTypeCtorInjStatement Σ)(neutral_heads:DeclarativeNeutralInjectivity Σ)(normalization:C.DeepNormalizationIn Σ).
Lemma nested_type_head_accessible Γ t n s (normal:C.deep_type Σ Γ t n s):
 Acc(fun next source=>∥positivity_step Σ Γ source next∥)t.
Proof.
 unfold C.deep_type in normal. depelim normal.
 unfold C.deep_red_type in normal1. depelim normal1.
 eapply positivity_head_chain_accessible; eassumption.
Qed.
Lemma nested_type_reduct_rank Γ t n s result
 (normal:C.deep_type Σ Γ t n s)(step:positivity_step Σ Γ t result):
 ∑ m,C.deep_type Σ Γ result m s * (nf_core_size m=nf_core_size n).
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
 pose proof(nested_typed_source_accessible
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
Lemma nested_type_descent_extension {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}
 (prefix full:global_env_ext)(valid:wf full)(extends_prefix:extends prefix.1 full.1)
 child parent:nested_type_descent prefix child parent -> nested_type_descent full child parent.
Proof.
 destruct prefix as[small u],full as[large v]. intro edge. destruct edge;
 try solve[constructor;assumption].
 apply ntd_reduction. eapply nested_positivity_step_universes.
 eapply weakening_env_positivity_step;eassumption.
Qed.
Theorem nested_type_accessibility_prefix {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}
 (prefix full:global_env_ext)(valid:wf full)(extends_prefix:extends prefix.1 full.1)state:
 Acc(nested_type_descent full)state -> Acc(nested_type_descent prefix)state.
Proof.
 apply Acc_incl. intros child parent edge.
 eapply nested_type_descent_extension;eassumption.
Qed.

(** * PCUICNestedPositivityConstructorNormalization *)

(** Checked constructor telescopes have finite local inspection in both sort
    modes. Leading lets decrease structurally; products use deep type
    normalization. Arbitrary cached let annotations need not themselves be
    syntactic sorts. This does not normalize constructor arguments as terms. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification.
Import PCUICNormalCertificate PCUICNormalInjectivity.
Import PCUICNestedPositivitySpec.
Import Equations.
Import ssreflect ssrbool Lia.
Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Fixpoint nested_constructor_leading_lets t:nat:=
 match t with tLetIn _ _ _ _ body _=>S(nested_constructor_leading_lets body)|_=>0 end.
Lemma nested_constructor_leading_lets_subst ind t values k:
 nested_constructor_telescope ind t ->
 nested_constructor_leading_lets(subst values k t)=nested_constructor_leading_lets t.
Proof. intro shape. induction shape in k|-*;cbn;try reflexivity. now rw IHshape. Qed.
Section Accessibility.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)(injectivity:DeepTypeCtorInjStatement Σ)(neutral_heads:DeclarativeNeutralInjectivity Σ)
 (normalization:TypingCertificates.DeepNormalizationIn Σ)
 (comparison:PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ).
Theorem nested_constructor_type_accessible ind Γ t T
 (shape:nested_constructor_telescope ind t)(typed:typing Σ Γ t T):
 Acc(nested_type_descent Σ)(Γ,t).
Proof.
 remember(nested_constructor_leading_lets t)as bound eqn:rank.
 revert Γ t T shape typed rank.
 induction bound using lt_wf_ind. intros Γ t T shape typed rank.
 destruct shape.
 - constructor. intros[Δ child]edge. depelim edge.
   exfalso. exact(step_shape Σ Γ _ _ X).
 - eapply nested_sorted_type_accessible;
     try eassumption.
   clear -typed. depind typed;try solve[apply type_Prod;assumption|first[eapply IHtyped|eapply IHtyped1|eapply IHtyped2|eapply IHtyped3];try reflexivity;eassumption|eauto].
 - constructor. intros[Δ child]edge. depelim edge.
   pose proof(let_step_inv _ _ _ _ _ _ _ _ _ X)as next.
   subst child.
   destruct(positivity_step_typing valid injectivity neutral_heads normalization _ _ _ X _ typed)as[child_typed _].
   eapply H;[|eapply nested_constructor_telescope_subst;exact shape|exact child_typed|reflexivity].
   rw(nested_constructor_leading_lets_subst ind B [b] 0 shape). cbn in rank;lia.
Qed.
End Accessibility.

(** * PCUICNestedPositivitySourceAnnotations *)

(** Hereditary source accessibility depends only on computational syntax.
    Cached annotations and the local context do not alter visited children or
    selected reduction. This theorem concerns PCUIC sources, not exact Template
    erasure, which retains some inversion metadata. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICWeakeningEnvTyp.
Import PCUICNestedPositivitySpec TemplateNestedPositivityReflection.
Import Equations.
Import ssreflect ssrbool Program.Equality Wellfounded.Inclusion.
Import PCUICSize PCUICPositivityReduction.
Import PCUICNestedPositivitySyntax.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Transport.
Context {cf:checker_flags}(Σ:global_env_ext).
Local Ltac spine' := first [reflexivity|apply lift_erasure_fix_spine; [eassumption|]];
  first [reflexivity|unfold decompose_app; rw decompose_app_rec_mkApps; reflexivity].
(** The simulation [lift_erasure_step_simulation], also recording that a
    step matched by no step (a lift drop) shrinks the side with more lifts. *)
Theorem nested_erasure_step_simulation_size Γ Γ' t u t' (st:positivity_step Σ Γ t u) :
  lift_erasure t t' ->
  (positivity_drop st = true × (lift_erasure u t' × size u < size t)) +
  ∑ u', (positivity_step Σ Γ' t' u' × lift_erasure u u') × (fix_spine t' = fix_spine t).
Proof.
  induction st in t' |- *; intros hle.
  - destruct (lift_erasure_app_inv _ _ _ _ _ _ _ _ hle) as [na1 [sA1 [sB1 [A1 [B1 [f1 [a1 [-> [hf ha]]]]]]]]].
    destruct (lift_erasure_lambda_inv _ _ _ _ _ _ _ hf) as [sA2 [sB2 [A2 [B2 [b2 [-> hb]]]]]].
    right. eexists. split; [|spine']. split; [apply pos_beta|]. apply lift_erasure_subst; [|exact hb]. now repeat constructor.
  - destruct (lift_erasure_letin_inv _ _ _ _ _ _ _ hle) as [s1 [b1 [A1 [t1 [T1 [-> [hb ht]]]]]]].
    right. eexists. split; [|spine']. split; [apply pos_zeta|]. apply lift_erasure_subst; [|exact ht]. now repeat constructor.
  - rw (lift_erasure_const_inv _ _ _ hle). right. eexists. split; [|spine']. split; [eapply pos_delta; eassumption|].
    apply lift_erasure_refl.
  - destruct (lift_erasure_case_inv _ _ _ _ _ hle) as [p1 [c1 [brs1 [-> [hu [hpars [_ [_ [hc hbrs]]]]]]]]]. pose proof (lift_erasure_case_inv_indices _ _ _ _ _ _ _ _ hle) as hinds_le.
    destruct (lift_erasure_construct_inv _ _ _ _ _ hc) as [args1 [-> hargs]].
    destruct (All2_nth_error_Some _ _ hbrs ltac:(eassumption)) as [br1 [hbr1 [hctx hbody]]].
    right. eexists. split; [|spine']. split.
    + eapply pos_iota; try eassumption.
      * rw -(All2_length hargs). assumption.
      * rw -(All2_length hpars). assumption.
      * rw -(erased_context_length _ _ hctx). assumption.
    + apply lift_erasure_iota; assumption.
  - destruct (lift_erasure_proj_inv _ _ _ _ _ _ hle) as [u1 [pars1 [s1 [c1 [-> hc]]]]].
    destruct (lift_erasure_mkApps_inv _ _ _ hc) as [f1 [args1 [-> [hf hargs]]]].
    destruct (lift_erasure_cofix_inv _ _ _ hf) as [mfix1 [-> hmfix]].
    destruct (lift_erasure_unfold_cofix _ _ _ _ _ hmfix ltac:(eassumption)) as [fn1 [hfn1 hfn]].
    right. eexists. split; [|spine']. split; [eapply pos_cofix_proj; exact hfn1|].
    apply le_proj. now apply lift_erasure_mkApps.
  - destruct (lift_erasure_proj_inv _ _ _ _ _ _ hle) as [u1 [pars1 [s1 [c1 [-> hc]]]]].
    destruct (lift_erasure_construct_inv _ _ _ _ _ hc) as [args1 [-> hargs]].
    destruct (All2_nth_error_Some _ _ hargs ltac:(eassumption)) as [arg1 [harg1 harg]].
    right. eexists. split; [|spine']. split; [eapply pos_proj; exact harg1|exact harg].
  - destruct (lift_erasure_mkApps_inv _ _ _ hle) as [f1 [args1 [-> [hf hargs]]]].
    destruct (lift_erasure_fix_inv _ _ _ hf) as [mfix1 [-> hmfix]].
    destruct (lift_erasure_unfold_fix _ _ _ _ _ hmfix ltac:(eassumption)) as [fn1 [hfn1 hfn]].
    right. eexists. split; [|spine']. split.
    + eapply pos_fix.
      * exact (lift_erasure_fix_relevance _ _ _ _ hmfix ltac:(eassumption)).
      * exact hfn1.
      * exact (lift_erasure_is_constructor _ _ _ hargs ltac:(eassumption)).
    + now apply lift_erasure_mkApps.
  - destruct (lift_erasure_mkApps_inv _ _ _ hle) as [f1 [args1 [-> [hf hargs]]]].
    destruct (lift_erasure_fix_inv _ _ _ hf) as [mfix1 [-> hmfix]].
    destruct (lift_erasure_unfold_fix _ _ _ _ _ hmfix ltac:(eassumption)) as [fn1 [hfn1 hfn]].
    destruct (All2_split_cons _ _ _ _ _ hargs) as [pre1 [a1 [suffix1 [-> [hpre [ha hsuffix]]]]]].
    destruct (IHst _ ha) as [[dropped [ha2 sz]]|[a2 [[sta ha2] _]]].
    + left. split;[first[reflexivity|exact dropped]|]. split.
      * apply lift_erasure_mkApps; [now constructor|].
        apply All2_app; [exact hpre|]. constructor; [exact ha2|exact hsuffix].
      * rw !size_mkApps !list_size_app. cbn. unfold annot_size in *. cbn. lia.
    + right. eexists. split; [|spine']. split.
      * eapply pos_fix_arg.
        -- exact (lift_erasure_fix_relevance _ _ _ _ hmfix ltac:(eassumption)).
        -- exact hfn1.
        -- rw -(All2_length hpre). assumption.
        -- exact sta.
      * apply lift_erasure_mkApps; [now constructor|].
        apply All2_app; [exact hpre|]. constructor; [exact ha2|exact hsuffix].
  - destruct (lift_erasure_app_inv _ _ _ _ _ _ _ _ hle) as [na1 [sA1 [sB1 [A1 [B1 [f1 [a1 [-> [hf ha]]]]]]]]].
    destruct (lift_erasure_up_inv _ _ _ _ hf) as [hf'|[r [r' [f2 [-> hf']]]]].
    + left. split;[first[reflexivity|exact dropped]|]. split; [now constructor|cbn; lia].
    + right. eexists. split; [split; [apply pos_up_app|now constructor]|reflexivity].
  - destruct (lift_erasure_case_inv _ _ _ _ _ hle) as [p1 [c1 [brs1 [-> [hu [hpars [hctx [hret [hc hbrs]]]]]]]]]. pose proof (lift_erasure_case_inv_indices _ _ _ _ _ _ _ _ hle) as hinds_le.
    destruct (lift_erasure_up_inv _ _ _ _ hc) as [hc'|[r [r' [c2 [-> hc']]]]].
    + left. split;[first[reflexivity|exact dropped]|]. split; [now constructor|cbn; lia].
    + right. eexists. split; [split; [eapply pos_up_case; eassumption|now constructor]|reflexivity].
  - destruct (lift_erasure_proj_inv _ _ _ _ _ _ hle) as [u1 [pars1 [s1 [c1 [-> hc]]]]].
    destruct (lift_erasure_up_inv _ _ _ _ hc) as [hc'|[r [r' [c2 [-> hc']]]]].
    + left. split;[first[reflexivity|exact dropped]|]. split; [now constructor|cbn; lia].
    + right. eexists. split; [split; [apply pos_up_proj|now constructor]|reflexivity].
  - destruct (lift_erasure_mkApps_inv _ _ _ hle) as [f1 [args1 [-> [hf hargs]]]].
    destruct (lift_erasure_fix_inv _ _ _ hf) as [mfix1 [-> hmfix]].
    destruct (lift_erasure_unfold_fix _ _ _ _ _ hmfix ltac:(eassumption)) as [fn1 [hfn1 hfn]].
    destruct (All2_split_cons _ _ _ _ _ hargs) as [pre1 [a1 [suffix1 [-> [hpre [ha hsuffix]]]]]].
    unfold annot_erasure in ha.
    match goal with H : aa_arg a = tUp _ _ _ |- _ => rw H in ha end.
    destruct (lift_erasure_up_inv _ _ _ _ ha) as [ha'|[r [r' [x1 [harg1 hx]]]]].
    + left. split;[first[reflexivity|exact dropped]|]. split.
      * apply lift_erasure_mkApps; [now constructor|].
        apply All2_app; [exact hpre|]. constructor; [exact ha'|exact hsuffix].
      * match goal with H : aa_arg a = tUp _ _ _ |- _ => rename H into lifted end.
        rw !size_mkApps !list_size_app. cbn. unfold annot_size. cbn. rw lifted. cbn. lia.
    + right. eexists. split; [|spine']. split.
      * eapply pos_up_fix_arg.
        -- exact (lift_erasure_fix_relevance _ _ _ _ hmfix ltac:(eassumption)).
        -- exact hfn1.
        -- rw -(All2_length hpre). assumption.
        -- exact harg1.
      * apply lift_erasure_mkApps; [now constructor|].
        apply All2_app; [exact hpre|]. constructor; [exact hx|exact hsuffix].
  - destruct (lift_erasure_app_inv _ _ _ _ _ _ _ _ hle) as [na1 [sA1 [sB1 [A1 [B1 [f1 [a1 [-> [hf ha]]]]]]]]].
    destruct (IHst _ hf) as [[dropped [hf2 sz]]|[f2 [[stf hf2] spine_eq]]].
    + left. split;[first[reflexivity|exact dropped]|]. split; [now constructor|cbn; lia].
    + right. eexists. split; [split|].
      * apply pos_step_app; [|exact stf]. rw spine_eq. assumption.
      * now constructor.
      * rw !fix_spine_app. exact spine_eq.
  - destruct (lift_erasure_case_inv _ _ _ _ _ hle) as [p1 [c1 [brs1 [-> [hu [hpars [hctx [hret [hc hbrs]]]]]]]]]. pose proof (lift_erasure_case_inv_indices _ _ _ _ _ _ _ _ hle) as hinds_le.
    destruct (IHst _ hc) as [[dropped [hc2 sz]]|[c2 [[stc hc2] _]]].
    + left. split;[first[reflexivity|exact dropped]|]. split; [now constructor|cbn; lia].
    + right. eexists. split; [split; [eapply pos_step_case; eassumption|now constructor]|reflexivity].
  - destruct (lift_erasure_proj_inv _ _ _ _ _ _ hle) as [u1 [pars1 [s1 [c1 [-> hc]]]]].
    destruct (IHst _ hc) as [[dropped [hc2 sz]]|[c2 [[stc hc2] _]]].
    + left. split;[first[reflexivity|exact dropped]|]. split; [now constructor|cbn; lia].
    + right. eexists. split; [split; [apply pos_step_proj; exact stc|now constructor]|reflexivity].
Qed.

Lemma nested_drop_step_size Γ t u (st:positivity_step Σ Γ t u):
 positivity_drop st = true -> size u < size t.
Proof.
 induction st;cbn[positivity_drop];intros dropped;try discriminate;
 try (specialize(IHst dropped));
 try (rw ?size_mkApps ?list_size_app;cbn;unfold annot_size;cbn;
  try match goal with h:aa_arg _=tUp _ _ _ |- _=>rw h;cbn end;lia).
Qed.
Lemma nested_All2_In_member {A B} (P:A->B->Type) l l' x:In x l->All2 P l l'->∥∑ x',In x' l' × P x x'∥.
Proof. intros member related. induction related;cbn in member;[contradiction|].
 destruct member as[->|member];[exact(sq(_;(or_introl eq_refl,r)))|].
 destruct(IHrelated member)as[[x'[m h]]]. exact(sq(x';(or_intror m,h))). Qed.

(** Hereditary accessibility passes from a term to any term erasing to it:
    lifts are peeled by [nsd_up] or dropped by a step, both shrinking the
    side with more lifts, and every other edge is matched (note 73). *)
Theorem nested_source_accessibility_erasure Γ' t'
 (accessible:Acc(nested_source_descent Σ)(Γ',t')):
 forall Γ t,lift_erasure t t' -> Acc(nested_source_descent Σ)(Γ,t).
Proof.
 remember(Γ',t')as state eqn:erased in accessible. revert Γ' t' erased.
 induction accessible as[state _ ih]. intros Γ' t' erased. subst state.
 intros Γ t. remember(size t)as n eqn:sized. revert Γ t sized.
 induction n as[n inner]using Wf_nat.lt_wf_ind. intros Γ t sized related. subst n.
 constructor. intros[Δ child]edge. dependent destruction edge.
 - destruct(lift_erasure_prod_inv _ _ _ _ _ _ related)as[sA'[sB'[A'[B'[->[hA hB]]]]]].
   exact(ih _ (nsd_product_domain _ _ _ _ _ _ _) _ _ eq_refl _ _ hA).
 - destruct(lift_erasure_prod_inv _ _ _ _ _ _ related)as[sA'[sB'[A'[B'[->[hA hB]]]]]].
   exact(ih _ (nsd_product_body _ _ _ _ _ _ _) _ _ eq_refl _ _ hB).
 - 
   dependent destruction related. exact(ih _ (nsd_lambda_domain _ _ _ _ _ _ _ _) _ _ eq_refl _ _ related1).
 - destruct(lift_erasure_lambda_inv _ _ _ _ _ _ _ related)as[sA'[sB'[A'[B'[b'[->hb]]]]]].
   exact(ih _ (nsd_lambda_body _ _ _ _ _ _ _ _) _ _ eq_refl _ _ hb).
 - destruct(lift_erasure_ind_inv _ _ _ _ related)as[args'[->hargs]].
   destruct(nested_All2_In_member _ _ _ _ H hargs)as[[a' [member ha]]].
   exact(ih _ (nsd_argument _ _ _ _ _ _ member) _ _ eq_refl _ _ ha).
 - destruct(nested_erasure_step_simulation_size Γ Γ' _ _ _ ltac:(eassumption) related)as[[_ [same smaller]]|[next[[step ha] _]]].
   + exact(inner _ smaller _ _ eq_refl same).
   + exact(ih _ (nsd_reduction _ _ _ _ step) _ _ eq_refl _ _ ha).
 - destruct(lift_erasure_up_inv _ _ _ _ related)as[same|[r[r'[A'[->hA]]]]].
   + exact(inner (size child) ltac:(cbn;lia) _ _ eq_refl same).
   + exact(ih _ (nsd_up _ _ _ _ _) _ _ eq_refl _ _ hA).
Qed.
Lemma nested_source_accessibility_reduction Γ t u
 (normal:Acc(nested_source_descent Σ)(Γ,t))(reduced:positivity_reduction Σ Γ t u):
 Acc(nested_source_descent Σ)(Γ,u).
Proof.
 induction reduced in normal|-*;[exact normal|].
 apply IHreduced. eapply Acc_inv;[exact normal|]. now apply nsd_reduction.
Qed.
End Transport.

(** Restrict normalization from a checked extension, such as staged arities,
    to the completed prefix used by raw reduction. *)
Lemma nested_source_descent_extension {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}
 (prefix full:global_env_ext)(valid:wf full)(extends_prefix:extends prefix.1 full.1)
 child parent : nested_source_descent prefix child parent -> nested_source_descent full child parent.
Proof.
 destruct prefix as[small u],full as[large v]. intro edge. destruct edge;
 try solve[constructor;assumption].
 apply nsd_reduction. eapply nested_positivity_step_universes.
 eapply weakening_env_positivity_step;eassumption.
Qed.
Theorem nested_source_accessibility_prefix {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}
 (prefix full:global_env_ext)(valid:wf full)(extends_prefix:extends prefix.1 full.1) state:
 Acc(nested_source_descent full)state -> Acc(nested_source_descent prefix)state.
Proof.
 apply Acc_incl. intros child parent edge.
 eapply nested_source_descent_extension;eassumption.
Qed.

(** * PCUICNestedPositivityRestorationAccessibility *)

(** A normalized restoration supplies hereditary source accessibility for its
    symbolic input. Each computational child is reflected into the restored
    source, with lifted omitted parameters under binders; every selected step
    is simulated up to its computational skeleton. This is a PCUIC source
    theorem and does not establish accessibility of repeated container openings. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification.
Import PCUICNestedPositivityAbstraction PCUICNestedPositivitySpec TemplateNestedPositivityReflection.
Import Equations.
Import ssreflect ssrbool Program.Equality.
Import PCUICSize.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Reflection.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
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
Theorem nested_restorations_accessibility {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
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

(** * PCUICNestedPositivityRestorationStack *)

(** Restoration respects computational skeletons. For a source excluding the
    older markers, restoring an instantiated term is computationally the same
    as instantiating it with restored actual parameters. Marker-containing
    actuals are allowed, including through a finite stack of restorations. *)
Import utils.
Import BasicAst Universes config.
Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICUnivSubst PCUICGuardSpecification PCUICTyping.
Import PCUICNestedPositivityAbstraction PCUICNestedPositivitySpec.
Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Lemma nested_restored_skeleton_parameters n parameters:
 map annotation_skeleton(map(lift n 0)parameters)=map(lift n 0)(map annotation_skeleton parameters).
Proof. rw !map_map. apply map_ext. intro t. apply annotation_skeleton_lift. Qed.
Lemma nested_restored_skeleton_parameters_comp n parameters:
 map(fun t=>annotation_skeleton(lift n 0 t))parameters=
 map(lift n 0)(map annotation_skeleton parameters).
Proof. rw -(map_map (lift n 0) annotation_skeleton). apply nested_restored_skeleton_parameters. Qed.
Ltac restored_skeleton_child :=
 match goal with
 | ih:forall parameters,_ |- annotation_skeleton(nested_restore_marker _ _ (map(lift ?n 0)?parameters)_) = _ =>
   let same:=fresh "same" in pose proof(ih (map(lift n 0)parameters))as same;
   rw nested_restored_skeleton_parameters ?map_map in same;exact same
 end.
Lemma nested_restore_marker_skeleton marker owner t:
 forall parameters,
 annotation_skeleton(nested_restore_marker marker owner parameters t)=
 nested_restore_marker marker owner(map annotation_skeleton parameters)(annotation_skeleton t).
Proof.
 induction t using term_forall_list_ind;intro parameters;cbn;
 unfold map_def,map_def_su in *;cbn in *;rw ?map_map ?length_map;
 try solve[solve_all;repeat progress(f_equal;solve_all);
  rw ?nested_restored_skeleton_parameters ?nested_restored_skeleton_parameters_comp;try solve[eauto];restored_skeleton_child].
 - assert(mapped:map(fun t=>annotation_skeleton(nested_restore_marker marker owner parameters t))args=
    map(fun t=>nested_restore_marker marker owner(map annotation_skeleton parameters)(annotation_skeleton t))args).
   { apply map_ext_in. intros t member. destruct(All_In _ _ _ member X)as[ih]. apply ih. }
   destruct(eqb_spec i marker);cbn;rw ?map_app ?map_map mapped;reflexivity.
 - unfold test_predicate_k,test_branch_k in *. destruct p;cbn in *.
   unfold erased_context;rw ?map_map ?length_map.
   f_equal;solve_all;f_equal;solve_all;cbn in *;
   rw ?length_map ?nested_restored_skeleton_parameters ?nested_restored_skeleton_parameters_comp;try solve[eauto].
 all: restored_skeleton_child.
Qed.
Lemma nested_restore_marker_same_skeleton marker owner parameters parameters' t t'
 (prefix:map annotation_skeleton parameters=map annotation_skeleton parameters')
 (same:annotation_skeleton t=annotation_skeleton t'):
 annotation_skeleton(nested_restore_marker marker owner parameters t)=
 annotation_skeleton(nested_restore_marker marker owner parameters' t').
Proof. now rw !nested_restore_marker_skeleton prefix same. Qed.
Lemma nested_restore_markers_same_skeleton entries t t'
 (same:annotation_skeleton t=annotation_skeleton t'):
 annotation_skeleton(nested_restore_markers entries t)=
 annotation_skeleton(nested_restore_markers entries t').
Proof.
 induction entries;[exact same|]. cbn[nested_restore_markers].
 apply nested_restore_marker_same_skeleton;[reflexivity|exact IHentries].
Qed.
Lemma nested_restore_marker_fresh_instance marker owner parameters u actual t
 (free:no_ind_occ marker.(inductive_mind)t):
 annotation_skeleton(nested_restore_marker marker owner parameters(nested_constructor_instance u actual t))=
 annotation_skeleton(nested_constructor_instance u(map(nested_restore_marker marker owner parameters)actual)t).
Proof.
 unfold nested_constructor_instance.
 pose proof(nested_restore_marker_computational_substitution marker owner(subst_instance u t)
   (List.rev actual)0 parameters)as same.
 rw map_lift0 in same. cbn in same.
 rw (nested_restore_marker_absent marker owner(subst_instance u t))in same;
 [now rw no_ind_occ_subst_instance|].
 rw same annotation_skeleton_subst !map_rev !map_map. reflexivity.
Qed.
Theorem nested_restore_markers_fresh_instance entries u actual t
 (free:All(fun entry=>no_ind_occ entry.(restoration_marker_head).(inductive_mind)t)entries):
 annotation_skeleton(nested_restore_markers entries(nested_constructor_instance u actual t))=
 annotation_skeleton(nested_constructor_instance u(map(nested_restore_markers entries)actual)t).
Proof.
 induction free.
 - cbn[nested_restore_markers]. rw map_id. reflexivity.
 - cbn[nested_restore_markers].
   etransitivity;[eapply nested_restore_marker_same_skeleton;[reflexivity|exact IHfree]|].
   rw nested_restore_marker_fresh_instance;[exact p|].
   unfold nested_constructor_instance. now rw map_map.
Qed.
Lemma nested_restore_markers_inductive entries ind u args
 (different:All(fun entry=>ind<>entry.(restoration_marker_head))entries):
 nested_restore_markers entries(tInd ind u args)=
 tInd ind u(map(nested_restore_markers entries)args).
Proof.
 induction different.
 - cbn[nested_restore_markers]. now rw map_id.
 - change(nested_restore_marker x.(restoration_marker_head) x.(restoration_owner_head)
     x.(restoration_omitted_parameters)(nested_restore_markers l(tInd ind u args)) =
     tInd ind u(map(fun t=>nested_restore_marker x.(restoration_marker_head) x.(restoration_owner_head)
       x.(restoration_omitted_parameters)(nested_restore_markers l t))args)).
   rw IHdifferent. cbn[nested_restore_marker].
   destruct(eqb_spec ind x.(restoration_marker_head));[contradiction|]. now rw map_map.
Qed.

Lemma nested_restore_markers_app entries next source:
 nested_restore_markers(entries++next)source=
 nested_restore_markers entries(nested_restore_markers next source).
Proof. unfold nested_restore_markers. apply fold_right_app. Qed.

Theorem nested_restorations_reduction {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)entries Γ source target
 (fresh:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (reduced:positivity_reduction Σ Γ source target):
 ∑ actual,positivity_reduction Σ Γ(nested_restore_markers entries source)actual *
  (annotation_skeleton actual=annotation_skeleton(nested_restore_markers entries target)).
Proof.
 induction fresh.
 - exists target. split;[exact reduced|reflexivity].
 - destruct IHfresh as[intermediate[steps same]].
   destruct(nested_restoration_reduction wfΣ x.(restoration_marker_head)x.(restoration_owner_head)
     x.(restoration_omitted_parameters)p _ _ _ steps)as[actual[restored_steps alignment]].
   exists actual. split;[exact restored_steps|].
   etransitivity;[exact alignment|]. apply nested_restore_marker_same_skeleton;[reflexivity|exact same].
Qed.
(** Restoration is monotone for lift erasure: the omitted prefix is inserted
    identically on both sides. *)
Lemma nested_restore_marker_erasure marker owner t t' (e:lift_erasure t t'):
 forall parameters,lift_erasure(nested_restore_marker marker owner parameters t)
  (nested_restore_marker marker owner parameters t').
Proof.
 induction e using lift_erasure_rect';intros parameters;cbn[nested_restore_marker].
 all:try solve[constructor;auto].
 - constructor. apply All2_map. eapply All2_impl;[exact X0|]. auto.
 - destruct(eqb ind marker);constructor;[apply All2_app;[apply All2_refl;intros;apply lift_erasure_refl|]|];
   apply All2_map;eapply All2_impl;try exact X0;auto.
 - constructor. apply All2_map. eapply All2_impl;[exact X0|]. auto.
 - constructor;cbn;auto.
   + apply All2_map. eapply All2_impl;[exact X0|]. auto.
   + apply All2_map. eapply All2_impl;[exact X2|]. auto.
   + rw(erased_context_length _ _ H0). auto.
   + apply All2_map. eapply All2_impl;[exact X4|]. intros b b'[hctx hb]. cbn. split;[exact hctx|].
     rw(erased_context_length _ _ hctx). auto.
 - constructor. apply All2_map. rw(All2_length X). eapply All2_impl;[exact X0|].
   intros d d'[n'[ty[body ra]]]. cbn. repeat split;auto.
 - constructor. apply All2_map. rw(All2_length X). eapply All2_impl;[exact X0|].
   intros d d'[n'[ty[body ra]]]. cbn. repeat split;auto.
 - apply le_prim.
   change(tPrim(map_prim(nested_restore_marker marker owner parameters)p))
     with(nested_restore_marker marker owner parameters(tPrim p)).
   change(tPrim(map_prim(nested_restore_marker marker owner parameters)p'))
     with(nested_restore_marker marker owner parameters(tPrim p')).
   apply nested_restore_marker_same_skeleton;[reflexivity|exact H].
Qed.
Lemma nested_restore_markers_erasure entries t t' (e:lift_erasure t t'):
 lift_erasure(nested_restore_markers entries t)(nested_restore_markers entries t').
Proof.
 induction entries;[exact e|]. cbn[nested_restore_markers fold_right].
 apply nested_restore_marker_erasure,IHentries.
Qed.

(** * PCUICNestedPositivityTypeRestoration *)

(** Product/head inspection transports along lift erasure and marker
    restoration. Unlike hereditary source traversal, it never visits arbitrary
    proof arguments or lambda bodies. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification.
Import PCUICNestedPositivityAbstraction PCUICNestedPositivitySpec.
Import Equations.
Import ssreflect ssrbool Program.Equality.
Import PCUICSize.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Transport.
Context {cf:checker_flags}(Σ:global_env_ext).
(** Type accessibility passes from a term to any term erasing to it, as for
    source accessibility (note 73). *)
Theorem nested_type_accessibility_erasure Γ' t'
 (accessible:Acc(nested_type_descent Σ)(Γ',t')):
 forall Γ t,lift_erasure t t' -> Acc(nested_type_descent Σ)(Γ,t).
Proof.
 remember(Γ',t')as state eqn:erased in accessible. revert Γ' t' erased.
 induction accessible as[state _ ih]. intros Γ' t' erased. subst state.
 intros Γ t. remember(size t)as n eqn:sized. revert Γ t sized.
 induction n as[n inner]using Wf_nat.lt_wf_ind. intros Γ t sized related. subst n.
 constructor. intros[Δ child]edge. dependent destruction edge.
 - destruct(lift_erasure_prod_inv _ _ _ _ _ _ related)as[sA'[sB'[A'[B'[->[hA hB]]]]]].
   exact(ih _ (ntd_product_domain _ _ _ _ _ _ _) _ _ eq_refl _ _ hA).
 - destruct(lift_erasure_prod_inv _ _ _ _ _ _ related)as[sA'[sB'[A'[B'[->[hA hB]]]]]].
   exact(ih _ (ntd_product_body _ _ _ _ _ _ _) _ _ eq_refl _ _ hB).
 - destruct(nested_erasure_step_simulation_size Σ Γ Γ' _ _ _ ltac:(eassumption) related)as[[_ [same smaller]]|[next[[step ha] _]]].
   + exact(inner _ smaller _ _ eq_refl same).
   + exact(ih _ (ntd_reduction _ _ _ _ step) _ _ eq_refl _ _ ha).
 - destruct(lift_erasure_up_inv _ _ _ _ related)as[same|[r[r'[A'[->hA]]]]].
   + exact(inner (size child) ltac:(cbn;lia) _ _ eq_refl same).
   + exact(ih _ (ntd_up _ _ _ _ _) _ _ eq_refl _ _ hA).
Qed.
End Transport.
Section Reflection.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(marker owner:inductive)
 (fresh:lookup_env Σ marker.(inductive_mind)=None).
Theorem nested_restoration_type_accessibility_erasure Γ' original
 (accessible:Acc(nested_type_descent Σ)(Γ',original)):
 forall parameters Γ source,
 lift_erasure(nested_restore_marker marker owner parameters source)original ->
 Acc(nested_type_descent Σ)(Γ,source).
Proof.
 remember(Γ',original)as state eqn:erased in accessible. revert Γ' original erased.
 induction accessible as[state _ ih]. intros Γ' original erased. subst state.
 intros parameters Γ source. remember(size source)as n eqn:sized.
 revert parameters Γ source sized.
 induction n as[n inner]using Wf_nat.lt_wf_ind. intros parameters Γ source sized related. subst n.
 constructor. intros[Δ child]edge. dependent destruction edge;cbn[nested_restore_marker]in related.
 - destruct(lift_erasure_prod_inv _ _ _ _ _ _ related)as[sA'[sB'[A'[B'[->[hA hB]]]]]].
   exact(ih _ (ntd_product_domain _ _ _ _ _ _ _) _ _ eq_refl _ _ _ hA).
 - destruct(lift_erasure_prod_inv _ _ _ _ _ _ related)as[sA'[sB'[A'[B'[->[hA hB]]]]]].
   exact(ih _ (ntd_product_body _ _ _ _ _ _ _) _ _ eq_refl _ _ _ hB).
 - match goal with st:positivity_step _ _ _ _ |- _=>rename st into reduced end.
   destruct(nested_restoration_step_drop wfΣ marker owner parameters fresh _ _ _ reduced)
     as[actual[restored[dropped same]]].
   destruct(nested_erasure_step_simulation_size Σ Γ Γ' _ _ _ restored related)
     as[[drop_restored[aligned smaller]]|[next[[step ha] _]]].
   + apply(inner(size child))with(parameters:=parameters).
     * apply nested_drop_step_size with(st:=reduced). congruence.
     * reflexivity.
     * exact(lift_erasure_trans _ _ _ same aligned).
   + exact(ih _ (ntd_reduction _ _ _ _ step) _ _ eq_refl _ _ _ (lift_erasure_trans _ _ _ same ha)).
 - destruct(lift_erasure_up_inv _ _ _ _ related)as[aligned|[r[r'[A'[->hA]]]]].
   + exact(inner(size child) ltac:(cbn;lia) _ _ _ eq_refl aligned).
   + exact(ih _ (ntd_up _ _ _ _ _) _ _ eq_refl _ _ _ hA).
Qed.
Theorem nested_restoration_type_accessibility Γ source parameters
 (normal:Acc(nested_type_descent Σ)(Γ,nested_restore_marker marker owner parameters source)):
 Acc(nested_type_descent Σ)(Γ,source).
Proof.
 exact(nested_restoration_type_accessibility_erasure _ _ normal parameters Γ source(lift_erasure_refl _)).
Qed.
End Reflection.

Theorem nested_restorations_type_accessibility {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)entries Γ source
 (fresh:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (normal:Acc(nested_type_descent Σ)(Γ,nested_restore_markers entries source)):
 Acc(nested_type_descent Σ)(Γ,source).
Proof.
 induction fresh;[exact normal|]. apply IHfresh.
 eapply nested_restoration_type_accessibility with
  (marker:=x.(restoration_marker_head))(owner:=x.(restoration_owner_head))
  (parameters:=x.(restoration_omitted_parameters));eassumption.
Qed.

(** * PCUICNestedPositivityRepresentativeDescent *)

(** Structural calls preserve a typed representative, related to the restored
    source by lift erasure, and its context depth. Restorations adjust their
    omitted prefixes under binders; symbolic children themselves need no
    typing judgment. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICAnnotatedSpine PCUICTelescopeWf.
Import PCUICNormalInjectivity.
Import TemplateNestedPositivityReflection PCUICNestedPositivitySpec.
Import Equations.
Import ssreflect ssrbool Program.Equality.
Import PCUICWeakeningEnvTyp.
Import PCUICNormalCertificate.
Import PCUICNestedPositivitySyntax PCUICNestedPositivityAbstraction.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Descent.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ).
(** A source call is matched by a call of the restored source, whose child
    erases to the restored child (note 73). *)
Lemma nested_restored_source_descent_erasure marker owner
 (fresh:lookup_env Σ marker.(inductive_mind)=None) parameters Γ t Δ u
 (edge:nested_source_descent Σ(Δ,u)(Γ,t)) Γ':
 ∥∑ parameters' Δ' u',
 nested_source_descent Σ(Δ',u')(Γ',nested_restore_marker marker owner parameters t) *
 (lift_erasure(nested_restore_marker marker owner parameters' u)u' *
  (Nat.add #|Δ'| #|Γ|=Nat.add #|Δ| #|Γ'|))∥.
Proof.
 dependent destruction edge;cbn[nested_restore_marker];apply sq.
 - exists parameters,Γ',(nested_restore_marker marker owner parameters u). split;[apply nsd_product_domain|split;[apply lift_erasure_refl|lia]].
 - exists(map(lift 1 0)parameters),(vass na sa(nested_restore_marker marker owner parameters A)::Γ'),(nested_restore_marker marker owner(map(lift 1 0)parameters)u). split;[apply nsd_product_body|split;[apply lift_erasure_refl|cbn;lia]].
 - exists parameters,Γ',(nested_restore_marker marker owner parameters u). split;[apply nsd_lambda_domain|split;[apply lift_erasure_refl|lia]].
 - exists(map(lift 1 0)parameters),(vass na sa(nested_restore_marker marker owner parameters A)::Γ'),(nested_restore_marker marker owner(map(lift 1 0)parameters)u). split;[apply nsd_lambda_body|split;[apply lift_erasure_refl|cbn;lia]].
 - exists parameters,Γ',(nested_restore_marker marker owner parameters u).
   split;[|split;[apply lift_erasure_refl|lia]].
   destruct(eqb ind marker);apply nsd_argument;[apply in_or_app;right|];now apply in_map.
 - match goal with st:positivity_step _ _ _ _ |- _=>rename st into reduced end.
   destruct(nested_restoration_step_drop wfΣ marker owner parameters fresh Γ' _ _
     (positivity_step_context Σ _ Γ' _ _ reduced))as[actual[restored[_ same]]].
   exists parameters,Γ',actual. split;[exact(nsd_reduction _ _ _ _ restored)|split;[exact same|lia]].
 - exists parameters,Γ',(nested_restore_marker marker owner parameters u). split;[apply nsd_up|split;[apply lift_erasure_refl|lia]].
Qed.
Theorem nested_restorations_source_descent entries Γ source Δ child
 (edge:nested_source_descent Σ(Δ,child)(Γ,source))
 (fresh:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries):
 ∥∑ entries' Δ' child',
 All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries' *
 (nested_source_descent Σ(Δ',child')(Γ,nested_restore_markers entries source) *
  (lift_erasure(nested_restore_markers entries' child)child' * (#|Δ'|=#|Δ|)))∥.
Proof.
 induction fresh.
 - apply sq. exists [],Δ,child. split;[constructor|]. split;[exact edge|split;[apply lift_erasure_refl|reflexivity]].
 - destruct IHfresh as[[entries'[Δ'[child'[names[actual[aligned depth]]]]]]].
   destruct(nested_restored_source_descent_erasure x.(restoration_marker_head)x.(restoration_owner_head)p
      x.(restoration_omitted_parameters)_ _ _ _ actual Γ)
     as[[parameters'[Δ''[child''[restored[matched depths]]]]]].
   apply sq. exists({|restoration_marker_head:=x.(restoration_marker_head);
     restoration_owner_head:=x.(restoration_owner_head);restoration_omitted_parameters:=parameters'|}::entries'),Δ'',child''.
   split;[now constructor|]. split;[exact restored|]. split;[|lia].
   cbn[nested_restore_markers fold_right]. eapply lift_erasure_trans;[|exact matched].
   now apply nested_restore_marker_erasure.
Qed.
(** A call of a term is a call of any term it erases to, or a lift drop whose
    child still erases to that term. *)
Lemma nested_source_descent_erasure Γ t Δ u t'
 (edge:nested_source_descent Σ(Δ,u)(Γ,t))(related:lift_erasure t t') Γ':
 ∥(lift_erasure u t' * (Δ=Γ)) +
  ∑ Δ' u',nested_source_descent Σ(Δ',u')(Γ',t') * (lift_erasure u u' *
   (Nat.add #|Δ'| #|Γ|=Nat.add #|Δ| #|Γ'|))∥.
Proof.
 dependent destruction edge.
 - destruct(lift_erasure_prod_inv _ _ _ _ _ _ related)as[sA'[sB'[A'[B'[->[hA hB]]]]]].
   apply sq. right. exists Γ',A'. split;[apply nsd_product_domain|split;[exact hA|lia]].
 - destruct(lift_erasure_prod_inv _ _ _ _ _ _ related)as[sA'[sB'[A'[B'[->[hA hB]]]]]].
   apply sq. right. exists(vass na sA' A'::Γ'),B'. split;[apply nsd_product_body|split;[exact hB|cbn;lia]].
 - dependent destruction related. apply sq. right. exists Γ',A'.
   split;[apply nsd_lambda_domain|split;[exact related1|lia]].
 - destruct(lift_erasure_lambda_inv _ _ _ _ _ _ _ related)as[sA'[sB'[A'[B'[b'[->hb]]]]]].
   apply sq. right. exists(vass na sA' A'::Γ'),b'. split;[apply nsd_lambda_body|split;[exact hb|cbn;lia]].
 - destruct(lift_erasure_ind_inv _ _ _ _ related)as[args'[->hargs]].
   destruct(nested_All2_In_member _ _ _ _ H hargs)as[[a'[member' ha]]].
   apply sq. right. exists Γ',a'. split;[exact(nsd_argument _ _ _ _ _ _ member')|split;[exact ha|lia]].
 - match goal with st:positivity_step _ _ _ _ |- _=>rename st into reduced end.
   destruct(nested_erasure_step_simulation_size Σ Γ Γ' _ _ _ reduced related)
     as[[_[same _]]|[next[[step ha] _]]].
   + apply sq. left. split;[exact same|reflexivity].
   + apply sq. right. exists Γ',next. split;[exact(nsd_reduction _ _ _ _ step)|split;[exact ha|lia]].
 - destruct(lift_erasure_up_inv _ _ _ _ related)as[aligned|[r[r'[A'[->hA]]]]].
   + apply sq. left. split;[exact aligned|reflexivity].
   + apply sq. right. exists Γ',A'. split;[apply nsd_up|split;[exact hA|lia]].
Qed.
Context(injectivity:DeepTypeCtorInjStatement Σ)(heads:DeclarativeNeutralInjectivity Σ)
 (hNorm:PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ).
Lemma nested_source_descent_typing Γ source Δ child T
 (edge:nested_source_descent Σ(Δ,child)(Γ,source))
 (typed:typing Σ Γ source T):∥∑ U,typing Σ Δ child U∥.
Proof.
 dependent destruction edge.
 - apply sq. eexists. exact(unlift_TypUniv(annotated_prod_decl typed)).
 - apply sq. eexists. exact(inversion_Prod_codom typed).
 - destruct(nested_lambda_inputs typed)as[domain body]. apply sq. eexists. exact(unlift_TypUniv domain).
 - destruct(nested_lambda_inputs typed)as[domain body]. apply sq. eexists. exact body.
 - exact(All_In _ _ _ H(nested_inductive_arguments typed)).
 - apply sq. exists T. match goal with step:positivity_step _ _ _ _ |- _ =>
    exact(positivity_step_typing wfΣ injectivity heads hNorm _ _ _ step _ typed).1 end.
 - apply sq. eexists. exact(PCUICConversionBoundary.inversion_tUp typed).1.
Qed.
(** The representative is a typed term to which the restored source erases;
    a lift drop of the restored source keeps the representative. *)
Theorem nested_representative_source_descent entries Γ source Δ child represented_context representative T
 (edge:nested_source_descent Σ(Δ,child)(Γ,source))
 (fresh:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (typed:typing Σ represented_context representative T)
 (same:lift_erasure(nested_restore_markers entries source)representative)
 (depth:#|represented_context|=#|Γ|):
 ∥∑ entries' Δ' child' U,
 All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries' *
 (typing Σ Δ' child' U *
  (lift_erasure(nested_restore_markers entries' child)child' * (#|Δ'|=#|Δ|)))∥.
Proof.
 destruct(nested_restorations_source_descent entries Γ source Δ child edge fresh)
   as[[entries'[restored_context[restored_child[names[smaller[aligned count]]]]]]].
 destruct(nested_source_descent_erasure _ _ _ _ _ smaller same represented_context)
   as[[[matched ->]|[Δ'[child'[actual[matched counts]]]]]].
 - apply sq. exists entries',represented_context,representative,T. split;[exact names|]. split;[exact typed|].
   split;[exact(lift_erasure_trans _ _ _ aligned matched)|lia].
 - destruct(nested_source_descent_typing _ _ _ _ _ actual typed)as[[U child_typed]].
   apply sq. exists entries',Δ',child',U. split;[exact names|]. split;[exact child_typed|].
   split;[exact(lift_erasure_trans _ _ _ aligned matched)|lia].
Qed.
End Descent.
