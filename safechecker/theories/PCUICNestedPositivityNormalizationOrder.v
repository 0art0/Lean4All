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
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Lemma nested_nf_eqb_size phi n m : normal_form_eqb phi n m=true -> nf_size n=nf_size m.
Proof.
 induction n in m |- *; destruct m; cbn[normal_form_eqb nf_size];
   intro equal; try discriminate; try reflexivity.
 all: repeat match goal with
 | h:(_ && _ = true) |- _ => apply andb_and in h as [? ?]
 | h:is_true(_ && _) |- _ => apply andb_and in h as [? ?]
 end.
 all: unfold is_true in *.
 all: repeat match goal with
   | ih:forall m, normal_form_eqb _ ?n m=true -> _,
     same:normal_form_eqb _ ?n ?m=true |- _ =>
     let sizes:=fresh "sizes" in pose proof(ih _ same) as sizes; clear same
   end; lia.
Qed.

Module C:=TypingCertificates.
Local Open Scope type_scope.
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
   pose proof(positivity_step_certified wfΣ hInj hHeads _ _ _ step _ source_typed) as checked.
   destruct(positivity_step_typing wfΣ hInj hHeads _ _ _ step _ source_typed) as [typed converted].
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
   exact(positivity_step_typing wfΣ hInj hHeads _ _ _ step _ source_typed).1.
Qed.
Lemma nested_normal_args_smaller Γ args Δ nargs
 (cert:C.deep_args Σ Γ args Δ nargs) :
 All(fun arg=>∑ n A nA s, C.deep_normal Σ Γ arg n A nA s * (nf_size n<nf_size nargs)) args.
Proof.
 induction args as [|a args ih] in Δ,nargs,cert |- *; [constructor|].
 destruct(deep_args_cons_inv Σ Γ a args Δ nargs cert)
   as [na [nrest [A [nA [s [Ξ [shape [dom [head tail]]]]]]]]]. subst nargs.
 constructor.
 - exists na,A,nA,s. split; [exact head|cbn[nf_size];lia].
 - eapply All_impl; [exact(ih _ _ tail)|].
   intros arg [n [B [nB [sb [normal smaller]]]]].
   exists n,B,nB,sb. split; [exact normal|cbn[nf_size];lia].
Qed.

Lemma nested_type_as_normal_rank Γ t n s
 (cert:C.deep_type Σ Γ t n s) :
 ∑ m nS, C.deep_normal Σ Γ t m (tSort s) nS (Sort.super s) * (nf_size m=nf_size n).
Proof.
 pose proof(C.deep_type_has_type Σ _ _ _ _ cert) as typed.
 pose proof(type_Sort Σ Γ s (typing_wf_local typed) (typing_wf_sort wfΣ typed)) as sorted.
 destruct(@C.deep_type_normalization_in _ _ Σ hNorm _ _ _ _ typed sorted) as [nS [m normal]].
 exists m,nS. split; [exact normal|].
 apply(nested_nf_eqb_size Σ).
 exact(PCUICNormalComplete.deep_type_unique wfΣ hNorm hInj
   (PCUICNormalComplete.deep_normal_sort_type wfΣ normal) cert).1.
Qed.
Lemma nested_product_normal_children Γ na sa sb A B n s
 (cert:C.deep_type Σ Γ (tProd na sa sb A B) n s) :
 ∑ nA nB (dom:C.deep_type Σ Γ A nA sa)
 (cod:C.deep_type Σ (vass na sa A::Γ) B nB sb),
 (nf_size nA<nf_size n) * (nf_size nB<nf_size n).
Proof.
 unfold C.deep_type in cert. depelim cert.
 rename cert1 into reducing. rename cert2 into normal.
 unfold C.deep_red_type in reducing. depelim reducing.
 unfold C.whred in reducing1. depelim reducing1.
 - unfold C.deep_type_whnf in normal. depelim normal.
   + exists nA,nB,normal1,normal2. cbn[nf_size];split;lia.
   + exfalso. now eapply deep_whne_not_product.
 - exfalso. eapply(PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj).
   + apply C.dn_whnf_prod.
   + exact reducing1_1.
Qed.
Lemma nested_inductive_normal_children Γ ind u args n s
 (cert:C.deep_type Σ Γ (tInd ind u args) n s) :
 All(fun arg=>∑ na A nA sa, C.deep_normal Σ Γ arg na A nA sa * (nf_size na<nf_size n)) args.
Proof.
 unfold C.deep_type in cert. depelim cert.
 rename cert1 into reducing. rename cert2 into normal.
 unfold C.deep_red_type in reducing. depelim reducing.
 unfold C.whred in reducing1. depelim reducing1.
 - unfold C.deep_type_whnf in normal. depelim normal.
   + eapply All_impl; [eapply nested_normal_args_smaller; exact normal|].
     intros arg [na [A [nA [sa [cert smaller]]]]]. exists na,A,nA,sa.
     split; [exact cert|cbn[nf_size];lia].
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
