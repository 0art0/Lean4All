(* Distributed under the terms of the MIT license. *)
(** Normal-form ranks for hereditary constructor-source traversal. Selected
    reductions preserve the form; binder/type and inductive-argument children
    have smaller forms. PCUICNestedPositivitySourceNormalization combines these
    ranks with lambda-domain comparison and head-reduction accessibility. *)
From Equations Require Import Equations.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICCumulativitySpec PCUICWfUniverses.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.SafeChecker Require Import PCUICPositivityTypedReduction PCUICCertifiedComparisonOrder TemplateNestedPositivityNormalization PCUICPositivityReduce.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormalRenaming PCUICNormalCertificate PCUICNormalComplete PCUICNormalInjectivity PCUICNormalSound.
From MetaRocq.PCUIC Require Import PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonSteps PCUICNormalComparisonInduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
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
Lemma nested_chain_core_size {cf:checker_flags} {gc:GuardChecker} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:Property1 Σ)(hNorm:C.DeepNormalizationIn Σ)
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
Context {cf:checker_flags} {gc:GuardChecker} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)(hNorm:C.DeepNormalizationIn Σ).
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
