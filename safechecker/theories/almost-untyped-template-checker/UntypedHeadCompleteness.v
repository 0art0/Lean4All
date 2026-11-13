From MetaRocq.SafeChecker Require Import TemplateConversionEnvironmentModel.
From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts.
(* Distributed under the terms of the MIT license. *)
(** Completeness of the head step: two weak head normal forms with their
    certificates are compared by [Untyped.head_step]. Sorts are proved here;
    products, functions (eta), the mismatches answered [false] and the
    default branch (records and neutrals) are the fields of
    [untyped_head_case_obligations], and [head_step_complete] dispatches
    on the shape of the two Template heads. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICGuardSpecification
  PCUICAnnotatedTypingBoundary PCUICWfUniverses PCUICAlphaAdmissible PCUICAnnotatedCumulTyping
  PCUICConversionBoundary.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC Require Import PCUICAstUtils PCUICGlobalEnv.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.PCUIC.Syntax Require Import PCUICOnFreeVars.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalRenaming
  PCUICNormalComplete PCUICNormalReductionComplete PCUICNormalComparisonSteps
  PCUICNormalComparisonInduction PCUICNormalSound PCUICNormalForms PCUICComputationalNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICConversionCongruence PCUICNormalizationCompleteness TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionAgreements TemplateConversionHeadRanks TemplateConversionSimulations.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import PCUICCertifiedComparisonOrder.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph UntypedRecordSoundness
  UntypedConversionSoundness UntypedConversionStepSoundness UntypedCompleteness UntypedCompletenessSteps.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionAgreements.TemplateConversionRecordTelescope.
Import TemplateConversionSyntactic.
From MetaRocq.PCUIC Require PCUICConversionChain PCUICAnnotatedTypingUnique.
From MetaRocq.PCUIC.Conversion Require PCUICChainCollapse PCUICErasureNormalDeterminism PCUICRaiseJoin PCUICArityRaise.
From MetaRocq.SafeChecker Require PCUICSafeConversionElChains  TemplateConversionVerdicts TemplateConversionSplitTypes.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCoreSize.
Import PCUICAnnotatedTypingUnique.
Set Default Goal Selector "!".
Module C := TypingCertificates.

(** Primitive values never inhabit a product or an inductive type: the type
    stored in their certificate is a constant or an application of one. *)
Ltac refute_prim_type_node :=
  exfalso;
  match goal with
  | H : _ = prim_type _ _ |- _ =>
    first [rewrite prim_type_equation_1 in H | rewrite prim_type_equation_2 in H
          | rewrite prim_type_equation_3 in H | rewrite prim_type_equation_4 in H | idtac];
    cbn zeta in H; discriminate H
  | H : prim_type _ _ = _ |- _ =>
    first [rewrite prim_type_equation_1 in H | rewrite prim_type_equation_2 in H
          | rewrite prim_type_equation_3 in H | rewrite prim_type_equation_4 in H | idtac];
    cbn zeta in H; discriminate H
  end.

Section Heads.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
  .
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context (translated : untyped_source_contract Σ declarations backend).
Context {engine : untyped_execution declarations universes}
 {engine_correct : untyped_execution_correct (Σ := Σ) (declarations := declarations)}.
Local Abbreviation body := (@execution_step declarations universes backend engine).
Local Abbreviation exec := (orec_returns body).
Local Abbreviation not_up := PCUICErasureNormalDeterminism.not_up.
Local Abbreviation is_prod := PCUICChainCollapse.is_prod.
Local Abbreviation nf_core_size := PCUICNormalCoreSize.nf_core_size.

(** The data of a head comparison: the two heads, their certificates, the
    induction hypothesis on the left certificate, and the typings. *)
Lemma comparable_sym Γ X Y : lazy_delta_base_types Σ Γ X Y -> lazy_delta_base_types Σ Γ Y X.
Proof.
 intros [ch|(s0 & s0' & [-> ->])].
 - left. exact (PCUICConversionChain.chain_sym ch).
 - right. exists s0', s0. split; reflexivity.
Qed.

Record head_input := {
 hi_Γ : context; hi_t : term; hi_u : term; hi_A : term; hi_A2 : term; hi_s : sort; hi_s' : sort;
 hi_n : normal_form; hi_n' : normal_form; hi_A' : term; hi_A'' : term;
 hi_nA : normal_form; hi_nA' : normal_form;
 hi_certT : C.certified_derivation Σ (C.nj_normal_whnf hi_Γ hi_t hi_n hi_A' hi_nA hi_s);
 hi_certU : C.certified_derivation Σ (C.nj_normal_whnf hi_Γ hi_u hi_n' hi_A'' hi_nA' hi_s');
 (* The left operand before its weak head reduction, with its certificate:
    a head case may normalise the reduced operand afresh at the product it
    descends with, and relate the forms through this one. *)
 hi_t0 : term;
 hi_cert0 : C.deep_normal Σ hi_Γ hi_t0 hi_n hi_A hi_nA hi_s;
 hi_red : convSpec0 typing Σ hi_Γ  hi_t0 hi_t hi_A;
 hi_whnf : C.whnf Σ hi_Γ hi_t;
 hi_whnf' : C.whnf Σ hi_Γ hi_u;
 hi_ih : forall child, task_size child < nf_core_size hi_n -> @task_progress cf gc pc pst Σ declarations backend engine child;
 hi_left : typing Σ hi_Γ hi_t hi_A; hi_right : typing Σ hi_Γ hi_u hi_A2;
 hi_sorted : typing Σ hi_Γ hi_A (tSort hi_s); hi_sorted' : typing Σ hi_Γ hi_A2 (tSort hi_s');
 hi_comparable : lazy_delta_base_types Σ hi_Γ hi_A hi_A2;
 hi_sprop : Sort.is_sprop hi_s = false;
 hi_nu : unlifted hi_t; hi_nu' : unlifted hi_u }.

Definition head_answer (i : head_input) (tree : Untyped.action bool) : Prop :=
 exists answer, exec tree (Some answer) /\
   (∥ convSpec0 typing Σ i.(hi_Γ)  i.(hi_t) i.(hi_u) i.(hi_A) ∥ -> answer = true).

(** The head pairs [head_step] answers [false] without comparing. *)
Definition head_mismatch (x y : Ast.term) : bool :=
 match x, y with
 | Ast.tSort _, Ast.tSort _ | Ast.tProd _ _ _, Ast.tProd _ _ _ => false
 | Ast.tLambda _ _ _, _ | _, Ast.tLambda _ _ _ => false
 | Ast.tSort _, _ | _, Ast.tSort _ | Ast.tProd _ _ _, _ | _, Ast.tProd _ _ _ => true
 | _, _ => false
 end.

(** The head pairs that reach the default branch. *)
Definition head_plain (x y : Ast.term) : bool :=
 match x, y with
 | Ast.tSort _, _ | _, Ast.tSort _ | Ast.tProd _ _ _, _ | _, Ast.tProd _ _ _
 | Ast.tLambda _ _ _, _ | _, Ast.tLambda _ _ _ => false
 | _, _ => true
 end.

Record untyped_head_case_obligations := {
 (* The left operand's type reduces to an applied eta record: the operands
    are compared through their projections. *)
 case_record : forall i ind inst args mdecl idecl rmd rid count npars instance,
   convSpec0 typing Σ i.(hi_Γ)  i.(hi_A) (tInd ind inst args) (tSort i.(hi_s)) ->
   typing Σ i.(hi_Γ) (tInd ind inst args) (tSort i.(hi_s)) ->
   declared_inductive Σ ind mdecl idecl -> eta_record idecl = true ->
   trans_minductive_body ind.(inductive_mind) mdecl = Some rmd ->
   trans_one_ind_body ind.(inductive_mind) count npars instance idecl = Some rid ->
   head_answer i (Untyped.all_conv (trans_local i.(hi_Γ))
     (template_record_projections ind rmd.(Ast.Env.ind_npars) rid.(Ast.Env.ind_projs) (trans i.(hi_t)))
     (template_record_projections ind rmd.(Ast.Env.ind_npars) rid.(Ast.Env.ind_projs) (trans i.(hi_u))));
 (* The left operand's type reduces to anything else: the operands are
    compared as neutrals. *)
 case_neutral : forall i H,
   head_plain (trans i.(hi_t)) (trans i.(hi_u)) = true ->
   convSpec0 typing Σ i.(hi_Γ)  i.(hi_A) H (tSort i.(hi_s)) ->
   typing Σ i.(hi_Γ) H (tSort i.(hi_s)) -> C.whnf Σ i.(hi_Γ) H ->
   (forall na sA sB A B, H <> tProd na sA sB A B) ->
   (forall ind inst args mdecl idecl, PCUICChainCollapse.lift_core H = tInd ind inst args ->
     declared_inductive Σ ind mdecl idecl -> eta_record idecl = false) ->
   head_answer i (Untyped.neutral (trans_local i.(hi_Γ)) (trans i.(hi_t)) (trans i.(hi_u)));
 (* A movable node may agree through its mask without conversion at the
    assigned sort. Its dedicated walk supplies the accepting execution. *)
 case_movable : forall i,
   movable_head_related (Σ := Σ) i.(hi_Γ) i.(hi_t) i.(hi_u) ->
   exec (Untyped.head_step declarations universes (trans_local i.(hi_Γ))
     (trans i.(hi_t)) (trans i.(hi_u))) (Some true) }.

(** Two sorts are compared by the universe comparison. *)
(** A neutral certificate is never on a product: every neutral rule has a
    rigid non-product head, and the retyping rule keeps the term. *)
Lemma neutral_not_product j (cert : C.certified_derivation Σ j) :
 forall Γ na sA sB A B n T s, j = C.nj_neutral Γ (tProd na sA sB A B) n T s -> False.
Proof.
 induction cert; intros Γ0 na0 sA0 sB0 A0 B0 n0 T0 s0 shape; try discriminate shape;
 injection shape; intros; subst;
 first
 [ match goal with spine : mkApps _ _ = tProd _ _ _ _ _ |- _ =>
     destruct (mkApps_nisApp spine eq_refl) as [head _]; discriminate head end
 | match goal with IH : forall (_ : context) (_ : aname), _ |- _ => solve [eapply IH; reflexivity] end ].
Qed.

(** The product case: both domains, then both codomains in the left binder's
    context, where the right codomain is retyped by context conversion and
    its certificate re-obtained. *)
Lemma exec_conv Γ' x y answer :
 graph body (untyped_conv Γ' x y) (Some answer) -> exec (Untyped.conv Γ' x y) (Some answer).
Proof. intro g. econstructor; [exact g|constructor]. Qed.

(** A term typed at a sort is typed at neither a product nor an inductive. *)
Lemma sorted_not_at_product Γ t r na sA sB A B S :
 typing Σ Γ t (tSort r) -> typing Σ Γ t (tProd na sA sB A B) -> typing Σ Γ (tProd na sA sB A B) (tSort S) -> False.
Proof.
 intros hr hP hS.
 pose proof (la := PCUICChainCollapse.chain_lagree wfΣ hNorm hInj hS
   ltac:(apply C.dn_whnf_prod) ltac:(apply C.dn_whnf_sort) (typing_unique wfΣ _ _ _ _ hP hr)).
 depelim la; cbn in *; discriminate.
Qed.

Lemma ind_agreement_not_up Γ ind inst args Y :
 not_up Y ->
 (ind_agreement_eq Σ Γ ind inst args Y + ind_agreement_irr Σ Γ ind inst args Y) ->
 ∑ inst' args', Y = tInd ind inst' args'.
Proof.
 intros nu [(inst' & args' & md & id & shape & _) |
   (inst' & args' & md & id & v & declared & variance & c0 & c1 & instances & arguments & shape)].
 - exists inst', args'. exact shape.
 - destruct shape as [shape|(lo & hi & shape)].
   + exists inst', args'. exact shape.
   + subst Y. contradiction.
Qed.

Lemma sorted_not_at_ind Γ t r i u args :
 typing Σ Γ t (tSort r) -> typing Σ Γ t (tInd i u args) -> False.
Proof.
 intros hr hI.
 destruct (annotated_typing_boundary (wfΣ := wfΣ) hI) as [rI hrI].
 pose proof (k := PCUICChainCollapse.chain_core_collapse wfΣ hNorm hInj hrI
   ltac:(apply C.dn_whnf_ind) ltac:(apply C.dn_whnf_sort) eq_refl eq_refl eq_refl
   (typing_unique wfΣ _ _ _ _ hI hr)).
 destruct k as [k|(j & u0 & u1 & xs & ys & md & id & v & shapeL & shapeR & _)].
 2:{ discriminate shapeR. }
 destruct (ind_agreement_not_up Γ i u args (tSort r) I
   (type_ctor_inj_ind_left hInj Γ _ _ _ _ _ _ _
     ltac:(apply C.dn_whnf_ind) ltac:(apply C.dn_whnf_sort) hrI
     (conv_typing wfΣ _ _ _ _ k).2 k)) as (inst' & args' & absurd).
 discriminate absurd.
Qed.

(** The certificate of a product in weak head normal form is a product
    certificate: a product is typed at a sort, so it is neither a function
    nor a record (its type would be a product or an inductive, against
    [DeepTypeCtorInjStatement]), nor a cofixpoint application, nor neutral. *)
Ltac refute_product_shapes prodL :=
 match goal with
 | h : C.certified_derivation _ (C.nj_neutral _ (tProd _ _ _ _ _) _ _ _) |- _ =>
     exfalso; exact (neutral_not_product _ h _ _ _ _ _ _ _ _ _ eq_refl)
 | e' : tProd _ _ _ _ _ = mkApps (tCoFix _ _) _ |- _ =>
     exfalso; destruct (mkApps_nisApp (eq_sym e') eq_refl) as [head _]; discriminate head
 | ht : typing _ _ (tProd _ _ _ _ _) (tProd _ _ _ _ _), hs : typing _ _ (tProd _ _ _ _ _) (tSort _) |- _ =>
     exfalso;
     let la := fresh "la" in
     pose proof (la := PCUICChainCollapse.chain_lagree wfΣ hNorm hInj hs
       ltac:(apply C.dn_whnf_prod) ltac:(apply C.dn_whnf_sort) (typing_unique wfΣ _ _ _ _ ht prodL));
     depelim la; cbn in *; discriminate
 | ht : typing _ _ (tProd _ _ _ _ _) (tInd _ _ _) |- _ =>
     exfalso; exact (sorted_not_at_ind _ _ _ _ _ _ prodL ht)
 end.

(** The normal form of a product is a product of its components' normal
    forms, also when the product is normalized at a lifted sort. *)
Lemma product_normal_parts j (cert : C.certified_derivation Σ j) :
 forall Γ na sa sb C D n A nA s Sp,
 j = C.nj_normal_whnf Γ (tProd na sa sb C D) n A nA s ->
 typing Σ Γ (tProd na sa sb C D) (tSort Sp) ->
 { nC & { nD & (n = nfProd na.(binder_relevance) sa sb nC nD) *
   C.certified_derivation Σ (C.nj_type Γ C nC sa) *
   C.certified_derivation Σ (C.nj_type (Γ ,, vass na sa C) D nD sb) } }.
Proof.
 induction cert; intros Γ0 na0 sa0 sb0 C0 D0 n0 A0 nA0 s0 Sp shape hP; try discriminate shape;
 injection shape; intros; subst;
 try (match goal with e' : mkApps _ _ = tProd _ _ _ _ _ |- _ =>
   exfalso; destruct (mkApps_nisApp e' eq_refl) as [head _]; discriminate head end);
 try refute_product_shapes hP;
 first
 [ solve [eexists; eexists; split; [split; [reflexivity|eassumption]|eassumption]]
 | match goal with IH : forall (_ : context) (_ : aname), _ |- _ => solve [eapply IH; [reflexivity|exact hP]] end ].
Qed.


(** The full answer of a head comparison: complete for conversion at the
    left type, and for two products related as types by a chain. *)
Definition head_answer_full (i : head_input) (tree : Untyped.action bool) : Prop :=
 exists answer, exec tree (Some answer) /\
   (head_comparison (Σ := Σ) i.(hi_Γ) i.(hi_t) i.(hi_u) i.(hi_A) -> answer = true).

Definition shape_sort (t : term) : bool := match t with tSort _ => true | _ => false end.
Definition shape_prod (t : term) : bool := match t with tProd _ _ _ _ _ => true | _ => false end.
Definition form_sort (n : normal_form) : bool := match n with nfSort _ => true | _ => false end.
Definition form_prod (n : normal_form) : bool := match n with nfProd _ _ _ _ _ => true | _ => false end.
Definition ast_shape_sort (t : Ast.term) : bool := match t with Ast.tSort _ => true | _ => false end.
Definition ast_shape_prod (t : Ast.term) : bool := match t with Ast.tProd _ _ _ => true | _ => false end.

Lemma shape_mkApps f args :
 shape_sort f = false -> shape_prod f = false ->
 shape_sort (mkApps f args) = false /\ shape_prod (mkApps f args) = false.
Proof.
 induction args as [|a args ih] in f |- *; cbn [mkApps]; intros hs hp.
 - split; assumption.
 - apply ih; reflexivity.
Qed.

Lemma trans_shape t : not_up t ->
 ast_shape_sort (trans t) = shape_sort t /\ ast_shape_prod (trans t) = shape_prod t.
Proof.
 intro nu. destruct t; try contradiction; cbn [trans shape_sort shape_prod ast_shape_sort ast_shape_prod]; try (split; reflexivity).
 all: try (destruct args; split; reflexivity).
 all: try (match goal with prim : P.prim_val |- _ => destruct prim as [tag value]; destruct value; split; reflexivity end).
 all: try (match goal with |- context [trans ?x] => destruct (trans x); split; reflexivity end).
Qed.

Lemma is_prod_trans t : not_up t -> is_prod t = ast_shape_prod (trans t).
Proof. intro nu. rewrite (proj2 (trans_shape t nu)). destruct t; reflexivity. Qed.

Lemma inversion_tSort {Γ s T} : typing Σ Γ (tSort s) T -> wf_local Σ Γ × wf_sort Σ s.
Proof using Type. intro h. clear - h. depind h; first [split; assumption|eauto]. Qed.

(** A function is neither a sort nor a product, and neither is its erasure,
    through any number of arity lifts. *)
Lemma function_trans_shape g : forall Γ na sA sB A B, typing Σ Γ g (tProd na sA sB A B) ->
 ast_shape_sort (trans g) = false /\ ast_shape_prod (trans g) = false.
Proof.
 induction g; intros Γ0 na0 sA0 sB0 A0 B0 typed.
 all: try solve [match goal with |- context [trans ?x] =>
   destruct (trans_shape x I) as [e1 e2]; rewrite e1, e2; split; reflexivity end].
 all: try (exfalso; exact (UntypedSpineNormal.up_not_prod wfΣ hNorm hInj typed)).
 all: destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sP product].
 all: try (destruct (inversion_tSort typed) as [wfΓ ws]; exfalso;
   exact (sorted_not_at_product _ _ _ _ _ _ _ _ _ (type_Sort _ _ _ wfΓ ws) typed product)).
 all: try (destruct (inversion_tProd typed) as [domain codomain]; exfalso;
   exact (sorted_not_at_product _ _ _ _ _ _ _ _ _ (type_Prod _ _ _ _ _ _ _ domain codomain) typed product)).
 destruct (ComputationalSoundness.inversion_tUpA_parts typed)
   as (na1 & sA1 & sB1 & A1 & B1 & s1 & sT & sU & eP & hg & _).
 match type of eP with ?T = _ => subst T end. cbn [trans]. eauto.
Qed.

(** The erasure of a typed weak head normal form shows its shape, also
    under an arity lift, which is a function. *)
Lemma typed_trans_shape Γ t A : typing Σ Γ t A -> unlifted t ->
 ast_shape_sort (trans t) = shape_sort t /\ ast_shape_prod (trans t) = shape_prod t.
Proof.
 intros typed nu. destruct (not_up_dec t) as [full|lifted]; [exact (trans_shape t full)|].
 destruct t; try (exfalso; exact (lifted I)); try (exfalso; exact nu).
 destruct (ComputationalSoundness.inversion_tUpA_parts typed)
   as (na1 & sA1 & sB1 & A1 & B1 & s1 & sT & sU & eP & hg & _).
 match type of eP with ?T = _ => subst T end. cbn [trans shape_sort shape_prod].
 exact (function_trans_shape _ _ _ _ _ _ _ hg).
Qed.

Lemma typed_is_prod_trans Γ t A : typing Σ Γ t A -> unlifted t -> is_prod t = ast_shape_prod (trans t).
Proof. intros typed nu. rewrite (proj2 (typed_trans_shape _ _ _ typed nu)). destruct t; reflexivity. Qed.

(** A typed term whose erasure is a sort or a product is no lift at all. *)
Lemma typed_shape_not_up Γ t A : typing Σ Γ t A -> unlifted t ->
 ast_shape_sort (trans t) || ast_shape_prod (trans t) = true -> not_up t.
Proof.
 intros typed nu shape. destruct (typed_trans_shape _ _ _ typed nu) as [e1 e2]. rewrite e1, e2 in shape.
 destruct t; first [exact I|exact nu|discriminate shape].
Qed.

Lemma core_not_up t : not_up t ->
 TemplateConversionSimulations.TemplateConversionReduction.source_surface_core t = t.
Proof. destruct t; intro nu; try reflexivity; contradiction. Qed.

Lemma prods_complete i na A B nb A' B'
 (et : trans i.(hi_t) = Ast.tProd na A B) (eu : trans i.(hi_u) = Ast.tProd nb A' B') :
 head_answer_full i (if eqb na.(binder_relevance) nb.(binder_relevance) then
   Untyped.and_then (Untyped.conv (trans_local i.(hi_Γ)) A A')
     (fun _ => Untyped.conv (Ast.Env.vass na A :: trans_local i.(hi_Γ)) B B')
   else Untyped.pure (Some false)).
Proof.
 destruct i as [Γ t u A0 A2 s s' n n' AT AU nA nA' certT certU t0 cert0 red stop stop' ih left right sorted sorted' comparable sprop nu nu'];
   unfold head_answer_full; cbn [hi_Γ hi_t hi_u hi_A] in *.
 destruct (template_trans_product_inv _ _ _ _ et) as (sa & sb & C & D & [[e1 e2] e3]).
 rewrite (core_not_up _ (typed_shape_not_up _ _ _ left nu ltac:(rewrite et; reflexivity))) in e1. subst t A B.
 destruct (template_trans_product_inv _ _ _ _ eu) as (sa' & sb' & C' & D' & [[e1 e2] e3]).
 rewrite (core_not_up _ (typed_shape_not_up _ _ _ right nu' ltac:(rewrite eu; reflexivity))) in e1. subst u A' B'.
 destruct (inversion_tProd left) as [domain codomain].
 destruct (inversion_tProd right) as [domain' codomain'].
 pose proof (typedC := conv_boundary_vass_typ domain).
 pose proof (typedC' := conv_boundary_vass_typ domain').
 pose proof (prodL := type_Prod _ _ _ _ _ _ _ domain codomain).
 pose proof (prodR := type_Prod _ _ _ _ _ _ _ domain' codomain').
 (* Related products are chained. *)
 assert (chained : head_comparison (Σ := Σ) Γ
     (tProd na sa sb C D) (tProd nb sa' sb' C' D') A0 ->
   ∥ PCUICConversionChain.Chain Σ Γ (tProd na sa sb C D) (tProd nb sa' sb' C' D') ∥).
 { intros [[[converted]|(_ & _ & ch)]|[(ind & u0 & u1 & xs & ys & md & id & v & shape & _) _]];
     [|exact ch|discriminate shape].
   constructor. exact (PCUICConversionChain.chain_cons (_; conversion_retype wfΣ converted prodL)
     (PCUICConversionChain.chain_nil _ _ _)). }
 (* The products' certificates expose the components' certificates. *)
 unfold C.deep_normal_whnf in *.
 destruct (product_normal_parts _ certT _ _ _ _ _ _ _ _ _ _ _ eq_refl prodL)
   as [nC0 [nD0 [[-> certT2] certT3]]].
 (* The relevances. *)
 destruct (eqb na.(binder_relevance) nb.(binder_relevance)) eqn:relevances.
 2:{ exists false. split; [constructor|]. intros full. exfalso.
     destruct (chained full) as [ch].
     destruct (PCUICSafeConversionElChains.chain_products_domains wfΣ hNorm hInj prodL prodR ch) as [names _].
     rewrite names in relevances. rewrite eqb_refl in relevances. discriminate relevances. }
 (* The domains. *)
 pose proof (sortC := type_Sort _ _ _ (typing_wf_local typedC) (typing_wf_sort wfΣ typedC)).
 pose proof (sortC' := type_Sort _ _ _ (typing_wf_local typedC') (typing_wf_sort wfΣ typedC')).
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm Γ C _ _ typedC sortC) as [nSa [mC certC]].
 destruct (deep_normal_typed_at_sort wfΣ hNorm hInj certC typedC) as [rC certC'].
 match type of certT2 with C.certified_derivation _ (C.nj_type _ _ ?nC _) =>
   destruct (joint_comparison_induction wfΣ hNorm hInj hComparison (S (nf_size nC))) as [typesBelow _];
   pose proof (sizeC := normal_form_eqb_size _ _ _ (typesBelow nC ltac:(lia) _ _ _ _ _ _ _ _
     (normal_ctx_bridge_refl (typing_wf_local typedC)) certT2 certC' (conv_Refl _ _ _  _ _ typedC))) end.
 match type of ih with forall child, task_size child < ?bound -> _ =>
   assert (smallerC : task_size (utask_values Γ C C' (tSort sa) (tSort sa') (Sort.super sa) (Sort.super sa') _ _ certC) < bound) end.
 { cbn [task_size PCUICNormalCoreSize.nf_core_size] in *. lia. }
 destruct (ih _ smallerC typedC typedC' sortC sortC' (inr (sa; sa'; (eq_refl, eq_refl))))
   as [answerC [graphC [soundC completeC]]].
 destruct answerC.
 2:{ exists false. split.
     - eapply graph_bind; [exact (exec_conv _ _ _ _ graphC)|constructor].
     - intros full. exfalso. destruct (chained full) as [ch].
       destruct (PCUICSafeConversionElChains.chain_products_domains wfΣ hNorm hInj prodL prodR ch) as (_ & _ & chC).
       discriminate (completeC (inr (sa; sa'; (typedC, (typedC', sq chC))))). }
 (* The right codomain in the left binder's context. *)
 destruct (soundC eq_refl (tSort sa) (tSort sa') typedC typedC'
   (inl (inr (sa; sa'; (eq_refl, eq_refl))))) as [chC].
 destruct (normal_ctx_transport_vass_chain wfΣ (na' := nb) (s' := sa') (typing_wf_local codomain) chC)
   as [_ [toL _]].
 pose proof (codomain'C := toL [] _ _ codomain').
 pose proof (sortD := type_Sort _ _ _ (typing_wf_local codomain) (typing_wf_sort wfΣ codomain)).
 pose proof (sortD' := type_Sort _ _ _ (typing_wf_local codomain'C) (typing_wf_sort wfΣ codomain'C)).
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm (Γ ,, vass na sa C) D _ _ codomain sortD) as [nSb [mD certD]].
 destruct (deep_normal_typed_at_sort wfΣ hNorm hInj certD codomain) as [rD certD'].
 match type of certT3 with C.certified_derivation _ (C.nj_type _ _ ?nD _) =>
   destruct (joint_comparison_induction wfΣ hNorm hInj hComparison (S (nf_size nD))) as [typesBelowD _];
   pose proof (sizeD := normal_form_eqb_size _ _ _ (typesBelowD nD ltac:(lia) _ _ _ _ _ _ _ _
     (normal_ctx_bridge_refl (typing_wf_local codomain)) certT3 certD' (conv_Refl _ _ _  _ _ codomain))) end.
 match type of ih with forall child, task_size child < ?bound -> _ =>
   assert (smallerD : task_size (utask_values (Γ ,, vass na sa C) D D' (tSort sb) (tSort sb') (Sort.super sb) (Sort.super sb') _ _ certD) < bound) end.
 { cbn [task_size PCUICNormalCoreSize.nf_core_size] in *. lia. }
 destruct (ih _ smallerD codomain codomain'C sortD sortD' (inr (sb; sb'; (eq_refl, eq_refl))))
   as [answerD [graphD [_ completeD]]].
 exists answerD. split.
 - eapply graph_bind; [exact (exec_conv _ _ _ _ graphC)|]. cbn [Untyped.pure].
   exact (exec_conv _ _ _ _ graphD).
 - intros full. destruct (chained full) as [ch].
   pose proof (chD := PCUICSafeConversionElChains.chain_products_codomains wfΣ hNorm hInj prodL ch).
   exact (completeD (inr (sb; sb'; (codomain, (codomain'C, sq chD))))).
Qed.

Lemma sorts_complete i a b (et : trans i.(hi_t) = Ast.tSort a) (eu : trans i.(hi_u) = Ast.tSort b) :
 head_answer i (Untyped.pure (universes.(template_sort_compare) a b)).
Proof.
 destruct i as [Γ t u A A2 s s' n n' A' A'' nA nA' certT certU t0 cert0 red stop stop' ih left right sorted sorted' comparable sprop nu nu'];
   cbn [hi_Γ hi_t hi_u hi_A] in *.
 pose proof (full := typed_shape_not_up _ _ _ left nu ltac:(rewrite et; reflexivity)).
 pose proof (full' := typed_shape_not_up _ _ _ right nu' ltac:(rewrite eu; reflexivity)).
 apply template_trans_sort_inv in et, eu. rewrite (core_not_up _ full) in et. rewrite (core_not_up _ full') in eu. subst t u.
 eexists. split; [constructor|]. intros [converted]. cbn. f_equal.
 apply normal_sort_eqb_spec.
 refine (type_ctor_inj_sort hInj Γ  a b _ _ _ (C.dn_whnf_sort _ _ _) (C.dn_whnf_sort _ _ _)
   (type_Sort _ _ _ (typing_wf_local left) (typing_sort_wf wfΣ left))
   (type_Sort _ _ _ (typing_wf_local right) (typing_sort_wf wfΣ right)) _).
 exact (conversion_retype wfΣ converted (type_Sort _ _ _ (typing_wf_local left) (typing_sort_wf wfΣ left))).
Qed.


(** ** The eta case *)

(** Both operands are typed at the product the algorithm descends with (a
    lambda's own type); the child compares the eta bodies under its domain.
    The reduced left operand is normalised afresh at that product: its form
    is the parent's (the certificates agree), a lambda form whose body
    sub-form is that of the eta application; the child's own certificate
    agrees with it in turn, so the child is smaller. *)
Lemma eta_complete_at i na sa sb C D sp na0 sa0 C0
 (wf0 : wf_local Σ (i.(hi_Γ) ,, vass na0 sa0 C0))
 (ch0 : PCUICConversionChain.Chain Σ i.(hi_Γ) C C0)
 (product : typing Σ i.(hi_Γ) (tProd na sa sb C D) (tSort sp))
 (leftP : typing Σ i.(hi_Γ) i.(hi_t) (tProd na sa sb C D))
 (rightP : typing Σ i.(hi_Γ) i.(hi_u) (tProd na sa sb C D)) :
 exists answer,
   exec (Untyped.conv (trans_local (i.(hi_Γ) ,, vass na0 sa0 C0))
     (trans (eta_body na sa sb C D i.(hi_t))) (trans (eta_body na sa sb C D i.(hi_u)))) (Some answer) /\
   (∥ convSpec0 typing Σ i.(hi_Γ)  i.(hi_t) i.(hi_u) i.(hi_A) ∥ -> answer = true).
Proof.
 destruct i as [Γ t u A A2 s s' n n' AT AU nA nA' certT certU t0 cert0 red stop stop' ih left right sorted sorted' comparable sprop nu nu'];
   cbn [hi_Γ hi_t hi_u hi_A] in *.
 destruct (inversion_tProd product) as [domain codomain].
 (* The children are typed at the codomain. *)
 pose proof (etaL := eta_body_conversion wfΣ hInj hNorm Γ na sa sb C D sp t product leftP).
 pose proof (etaR := eta_body_conversion wfΣ hInj hNorm Γ na sa sb C D sp u product rightP).
 destruct (conv_typing wfΣ _  _ _ _ etaL) as [appL bodyL].
 destruct (conv_typing wfΣ _  _ _ _ etaR) as [appR bodyR].
 pose proof (wfΔ := typing_wf_local bodyL).
 pose proof (mv0 := normal_ctx_move_vass_chain wfΣ (normal_ctx_move_refl (typing_wf_local left)) wf0 wfΔ
   (PCUICConversionChain.chain_sym ch0)).
 pose proof (bodyL0 := normal_ctx_move_typing wfΣ mv0 bodyL).
 pose proof (bodyR0 := normal_ctx_move_typing wfΣ mv0 bodyR).
 pose proof (codomain0 := normal_ctx_move_typing wfΣ mv0 codomain).
 pose proof (bridge0 := (Γ ,, vass na0 sa0 C0; (PCUICErasureNormalDeterminism.normal_ctx_move_sym wfΔ mv0,
   (normal_ctx_data_eq_refl, wf0))) : normal_ctx_bridge Σ (Γ ,, vass na sa C) (Γ ,, vass na0 sa0 C0)).
 (* The reduced left operand, normalised at the product. *)
 pose proof (chP := typing_unique wfΣ _ _ _ _ left leftP).
 pose proof (relP := PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj chP sorted product).
 assert (spropP : Sort.is_sprop sp = false).
 { destruct s, sp; cbn in *; try discriminate; reflexivity. }
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm Γ t _ sp leftP product) as [nP [n2 certF]].
 destruct (joint_comparison_induction wfΣ hNorm hInj hComparison (S (nf_size n))) as [_ [terms0 _]].
 pose proof (sizes := normal_form_eqb_size _ _ _
   (terms0 _ (Nat.lt_succ_diag_r _) _ _ _ _ _ _ _ _ _ _ _ _
     (normal_ctx_bridge_refl (typing_wf_local left)) cert0 certF red)).
 unfold C.deep_normal in certF. depelim certF.
 all: try (exfalso; match goal with h : C.certified_derivation _ (C.nj_type _ _ _ _) |- _ =>
   rewrite (sort_sprop_agree wfΣ hInj hNorm Γ _ sp _ product (C.deep_type_has_type Σ _ _ _ _ h)) in spropP;
   discriminate spropP end).
 all: try (exfalso; cbn in spropP; discriminate spropP).
 (* The product and the operand are already in weak head normal form. *)
 match goal with h : C.certified_derivation _ (C.nj_red_type _ _ _ _) |- _ => depelim h end.
 match goal with h : C.certified_derivation _ (C.nj_red _ (tProd _ _ _ _ _) _) |- _ =>
   pose proof (eP := whnf_whred_identity wfΣ hNorm hInj ltac:(apply C.dn_whnf_prod) h) end.
 subst.
 match goal with h : C.certified_derivation _ (C.nj_red_term _ _ _ _ _) |- _ => depelim h end.
 match goal with h : C.certified_derivation _ (C.nj_red _ t _) |- _ =>
   pose proof (eT := whnf_whred_identity wfΣ hNorm hInj stop h) end.
 subst.
 match goal with h : C.certified_derivation _ (C.nj_normal_whnf _ t _ _ _ _) |- _ => depelim h end.
 all: try refute_prim_type_node.
 (* A neutral operand would have a non-product type. *)
 all: try (exfalso; match goal with h : C.certified_derivation _ (C.nj_neutral _ _ _ _ _) |- _ => idtac end;
   cbn in *; match goal with h : False |- _ => exact h end).
 match goal with h : C.certified_derivation _ (C.nj_normal (_ ,, vass _ _ _) (tApp _ _ _ _ _ _ (tRel 0)) _ _ _ _) |- _ =>
   rename h into certApp end.
 (* The child's certificate, agreeing with the body sub-form. *)
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm (Γ ,, vass na0 sa0 C0) _ D sb bodyL0 codomain0) as [mD [m certB]].
 match type of certApp with C.certified_derivation _ (C.nj_normal _ _ ?nf _ _ _) =>
   destruct (joint_comparison_induction wfΣ hNorm hInj hComparison (S (nf_size nf))) as [_ [terms _]] end.
 pose proof (sizeB := normal_form_eqb_size _ _ _
   (terms _ (Nat.lt_succ_diag_r _) _ _ _ _ _ _ _ _ _ _ _ _ bridge0 certApp certB etaL)).
 match type of ih with forall child, task_size child < ?bound -> _ =>
   assert (smaller : task_size (utask_values (Γ ,, vass na0 sa0 C0) _ (eta_body na sa sb C D u) D D sb sb m mD certB) < bound) end.
 { cbn [task_size]. rewrite sizes. cbn [PCUICNormalCoreSize.nf_core_size] in *. lia. }
 destruct (ih _ smaller bodyL0 bodyR0 codomain0 codomain0 (inl (PCUICConversionChain.chain_nil _ _ _))) as [answer [graph [_ complete]]].
 exists answer. split; [exact (exec_conv _ _ _ _ graph)|].
 intros [converted]. apply complete. left.
 destruct (eta_fun_conversion_inverse (sq wfΣ) (sq product) (sq leftP) (sq rightP)
   (sq (conversion_retype wfΣ converted leftP))) as [apps].
 pose proof (closed := wf_local_closed_context (wfΣ := wfΣ) wfΔ).
 apply (conversion_join wfΣ (A := D)). apply (normal_ctx_move_conv wfΣ mv0). eapply conv_Trans; [exact closed|exact (conv_Sym _ _ _  _ _ _ etaL)|].
 eapply conv_Trans; [exact closed|exact apps|exact etaR].
Qed.

Lemma eta_complete i na sa sb C D sp
 (product : typing Σ i.(hi_Γ) (tProd na sa sb C D) (tSort sp))
 (leftP : typing Σ i.(hi_Γ) i.(hi_t) (tProd na sa sb C D))
 (rightP : typing Σ i.(hi_Γ) i.(hi_u) (tProd na sa sb C D)) :
 exists answer,
   exec (Untyped.conv (trans_local (i.(hi_Γ) ,, vass na sa C))
     (trans (eta_body na sa sb C D i.(hi_t))) (trans (eta_body na sa sb C D i.(hi_u)))) (Some answer) /\
   (∥ convSpec0 typing Σ i.(hi_Γ)  i.(hi_t) i.(hi_u) i.(hi_A) ∥ -> answer = true).
Proof.
 destruct (inversion_tProd product) as [_ codomain].
 exact (eta_complete_at i na sa sb C D sp na sa C (typing_wf_local codomain)
   (PCUICConversionChain.chain_nil _ _ _) product leftP rightP).
Qed.

(** The three lambda branches of the head step: the binder is the left
    lambda's when there is one, else the right lambda's. *)
Lemma comparable_product_base Γ na sa sb C B X Y s x y
 (product : typing Σ Γ (tProd na sa sb C B) (tSort s))
 (atProduct : typing Σ Γ x (tProd na sa sb C B)) (left : typing Σ Γ x X)
 (right : typing Σ Γ y Y) (comparable : lazy_delta_base_types Σ Γ X Y) :
 typing Σ Γ y (tProd na sa sb C B).
Proof.
 destruct comparable as [ch|(s0 & s0' & [-> ->])].
 - pose proof (toP := typing_unique wfΣ _ _ _ _ left atProduct).
   exact (PCUICChainCollapse.chain_retype wfΣ
     (PCUICConversionChain.chain_trans (PCUICConversionChain.chain_sym ch) toP) right).
 - exfalso.
   pose proof (toP := typing_unique wfΣ _ _ _ _ left atProduct).
   destruct (annotated_typing_boundary (wfΣ := wfΣ) left) as [ss sortS].
   pose proof (la := PCUICChainCollapse.chain_lagree wfΣ hNorm hInj sortS
     ltac:(apply C.dn_whnf_sort) ltac:(apply C.dn_whnf_prod) toP).
   inversion la; cbn in *; discriminate.
Qed.

Lemma lambda_complete i (lambda : Ast.isLambda (trans i.(hi_t)) || Ast.isLambda (trans i.(hi_u)) = true) :
 head_answer i (Untyped.head_step declarations universes (trans_local i.(hi_Γ)) (trans i.(hi_t)) (trans i.(hi_u))).
Proof.
 destruct (Ast.isLambda (trans i.(hi_t))) eqn:leftLambda.
 - destruct (ast_lambda_inv _ leftLambda) as (nb & A' & b' & et).
   destruct (lambda_source wfΣ hInj hNorm _ _ _ _ _ _ i.(hi_left) et)
     as (sa & C & na1 & s1 & s2 & C1 & B1 & eC & hw & ch & atProduct). subst A'.
   destruct (annotated_typing_boundary (wfΣ := wfΣ) atProduct) as [sp product].
   pose proof (rightP := comparable_product_base _ na1 s1 s2 C1 B1 _ _ sp _ _ product atProduct i.(hi_left) i.(hi_right)
     i.(hi_comparable)).
   destruct (eta_complete_at i na1 s1 s2 C1 B1 sp nb sa C hw (PCUICConversionChain.chain_sym ch) product atProduct rightP)
     as [answer [graph correct]].
   exists answer. split; [|exact correct].
   rewrite (eta_body_trans wfΣ hInj hNorm _ _ _ _ _ _ _ _ i.(hi_left)), (eta_body_trans wfΣ hInj hNorm _ _ _ _ _ _ _ _ i.(hi_right)) in graph. rewrite et in graph |- *.
   unfold Untyped.head_step. revert graph. destruct (trans i.(hi_u)); intro graph; exact graph.
 - cbn [orb] in lambda. destruct (ast_lambda_inv _ lambda) as (nb & A' & b' & eu).
   destruct (lambda_source wfΣ hInj hNorm _ _ _ _ _ _ i.(hi_right) eu)
     as (sa & C & na1 & s1 & s2 & C1 & B1 & eC & hw & ch & atProduct). subst A'.
   destruct (annotated_typing_boundary (wfΣ := wfΣ) atProduct) as [sp product].
   pose proof (leftP := comparable_product_base _ na1 s1 s2 C1 B1 _ _ sp _ _ product atProduct i.(hi_right) i.(hi_left)
     (comparable_sym _ _ _ i.(hi_comparable))).
   destruct (eta_complete_at i na1 s1 s2 C1 B1 sp nb sa C hw (PCUICConversionChain.chain_sym ch) product leftP atProduct)
     as [answer [graph correct]].
   exists answer. split; [|exact correct].
   rewrite (eta_body_trans wfΣ hInj hNorm _ _ _ _ _ _ _ _ i.(hi_left)), (eta_body_trans wfΣ hInj hNorm _ _ _ _ _ _ _ _ i.(hi_right)) in graph. rewrite eu in graph |- *.
   unfold Untyped.head_step. revert graph leftLambda. destruct (trans i.(hi_t)); intros graph leftLambda;
     try discriminate leftLambda; exact graph.
Qed.


(** ** The mismatched heads *)

(** A sort or a product against a weak head normal form of another shape:
    the two normal forms would agree, and a certificate's form is a sort or
    a product exactly when its term is. *)

Lemma head_answer_full_of i tree :
 ast_shape_prod (trans i.(hi_t)) && ast_shape_prod (trans i.(hi_u)) = false ->
 (movable_head_related (Σ := Σ) i.(hi_Γ) i.(hi_t) i.(hi_u) -> exec tree (Some true)) ->
 head_answer i tree -> head_answer_full i tree.
Proof.
 intros shapes movable [answer [g complete]]. exists answer. split; [exact g|].
 intros [[converted|(pt & pu & _)]|nodes].
 - exact (complete converted).
 - rewrite (typed_is_prod_trans _ _ _ i.(hi_left) i.(hi_nu)) in pt.
   rewrite (typed_is_prod_trans _ _ _ i.(hi_right) i.(hi_nu')) in pu.
   rewrite pt, pu in shapes. discriminate shapes.
 - pose proof (yes := movable nodes).
   pose proof (@orec_graph_functional untyped_request untyped_response body
     (untyped_conv (trans_local i.(hi_Γ)) (trans i.(hi_t)) (trans i.(hi_u))) tree
     (Some answer) (Some true)
     (orec_returns_graph body
       (untyped_conv (trans_local i.(hi_Γ)) (trans i.(hi_t)) (trans i.(hi_u))) tree (Some answer) g)
     (orec_returns_graph body
       (untyped_conv (trans_local i.(hi_Γ)) (trans i.(hi_t)) (trans i.(hi_u))) tree (Some true) yes)) as same.
   now injection same.
Qed.


Lemma forms_agree_shape n m : normal_form_eqb Σ n m = true ->
 form_sort n = form_sort m /\ form_prod n = form_prod m.
Proof. destruct n; destruct m; cbn [normal_form_eqb]; intro e; try discriminate e; split; reflexivity. Qed.

Lemma mismatch_shapes x y : head_mismatch x y = true ->
 ast_shape_sort x = ast_shape_sort y -> ast_shape_prod x = ast_shape_prod y -> False.
Proof. destruct x; destruct y; cbn; intros; discriminate. Qed.

Lemma neutral_not_sort j (cert : C.certified_derivation Σ j) :
 forall Γ s0 n T s, j = C.nj_neutral Γ (tSort s0) n T s -> False.
Proof.
 induction cert; intros Γx sx nx Tx sy shape; try discriminate shape;
 injection shape; intros; subst;
 first
 [ match goal with spine : mkApps _ _ = tSort _ |- _ =>
     destruct (mkApps_nisApp spine eq_refl) as [head _]; discriminate head end
 | match goal with IH : forall (_ : context) (_ : sort), _ |- _ => solve [eapply IH; reflexivity] end ].
Qed.

Lemma neutral_form_plain j (cert : C.certified_derivation Σ j) :
 forall Γ t n A s, j = C.nj_neutral Γ t n A s -> form_sort n = false /\ form_prod n = false.
Proof.
 induction cert; intros Γx tx nx Ax sx shape; try discriminate shape;
   injection shape as q1 q2 q3 q4 q5; subst; try (split; reflexivity).
 all: match goal with IH : forall (_ : context) (_ : term), _ |- _ => solve [eapply IH; reflexivity] end.
Qed.

Lemma whnf_form_shape j (cert : C.certified_derivation Σ j) :
 forall Γ t n A nA s, j = C.nj_normal_whnf Γ t n A nA s ->
 form_sort n = shape_sort t /\ form_prod n = shape_prod t.
Proof.
 induction cert; intros Γx tx nx Ax nAx sx shape; try discriminate shape;
   injection shape as q1 q2 q3 q4 q5 q6; subst; try (split; reflexivity).
 all: try (match goal with IH : forall (_ : context) (_ : term) (_ : normal_form) (_ : term), _ |- _ =>
   solve [eapply IH; reflexivity] end).
 - (* a function: a sort or a product would be typed at a sort too *)
   destruct tx; try (split; reflexivity); exfalso.
   + match goal with hP : typing _ _ (tSort _) (tProd _ _ _ _ _), hS : typing _ _ (tProd _ _ _ _ _) (tSort _) |- _ =>
       exact (sorted_not_at_product _ _ _ _ _ _ _ _ _
         (type_Sort Σ _ _ (typing_wf_local hP) (typing_sort_wf wfΣ hP)) hP hS) end.
   + match goal with hP : typing _ _ (tProd _ _ _ _ _) (tProd _ _ _ _ _), hS : typing _ _ (tProd _ _ _ _ _) (tSort _) |- _ =>
       destruct (inversion_tProd hP) as [dom cod];
       exact (sorted_not_at_product _ _ _ _ _ _ _ _ _ (type_Prod Σ _ _ _ _ _ _ dom cod) hP hS) end.
 - (* a record value *)
   destruct tx; try (split; reflexivity); exfalso.
   + match goal with hI : typing _ _ (tSort _) (tInd _ _ _) |- _ =>
       exact (sorted_not_at_ind _ _ _ _ _ _ (type_Sort Σ _ _ (typing_wf_local hI) (typing_sort_wf wfΣ hI)) hI) end.
   + match goal with hI : typing _ _ (tProd _ _ _ _ _) (tInd _ _ _) |- _ =>
       destruct (inversion_tProd hI) as [dom cod];
       exact (sorted_not_at_ind _ _ _ _ _ _ (type_Prod Σ _ _ _ _ _ _ dom cod) hI) end.
 - match goal with |- _ = shape_sort (mkApps ?f ?args) /\ _ =>
     destruct (shape_mkApps f args eq_refl eq_refl) as [hs hp]; rewrite hs, hp; split; reflexivity end.
 - (* a neutral *)
   match goal with h : C.certified_derivation _ (C.nj_neutral _ _ _ _ _) |- _ =>
     destruct (neutral_form_plain _ h _ _ _ _ _ eq_refl) as [-> ->];
     destruct tx; try (split; reflexivity); exfalso;
     [exact (neutral_not_sort _ h _ _ _ _ _ eq_refl)|exact (neutral_not_product _ h _ _ _ _ _ _ _ _ _ eq_refl)] end.
 - (* A lifted movable node keeps its node form in the smart lift. *)
   destruct nA; split; reflexivity.
Qed.

(** The default head case infers and reduces the left operand's type and
    dispatches on its weak head normal form: a product eta expands both
    operands, an applied eta record compares their projections, anything else
    compares them as neutrals. *)
(** A weak head normal term, normalised afresh at a relevant type. *)
Lemma fresh_whnf_at Γ X T r : C.whnf Σ Γ X -> typing Σ Γ X T -> typing Σ Γ T (tSort r) ->
 Sort.is_sprop r = false ->
 {n & {nA & {A' & C.deep_normal Σ Γ X n T nA r *
   C.certified_derivation Σ (C.nj_normal_whnf Γ X n A' nA r)}}}.
Proof.
 intros w h hT relevant.
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm Γ X T r h hT) as [nA [n cert]].
 pose proof (cert0 := cert).
 unfold C.deep_normal in cert. depelim cert.
 2:{ exfalso. subst. cbn in relevant. discriminate relevant. }
 depelim cert2.
 match goal with red : C.certified_derivation _ (C.nj_red _ _ _) |- _ =>
   pose proof (same := PCUICNormalReductionComplete.whnf_whred_identity wfΣ hNorm hInj w red) end.
 subst. exists n, nA, A'. split; [exact cert0|exact cert3].
Qed.

(** A head without lift raised into a type chained to an inductive is that
    inductive. *)
Lemma raise_into_ind Γ Hc A s0 sA sK ind inst args :
 typing Σ Γ Hc (tSort s0) -> C.whnf Σ Γ Hc -> not_up Hc ->
 PCUICArityRaise.Raise Σ Γ Hc A ->
 PCUICConversionChain.Chain Σ Γ A (tInd ind inst args) ->
 typing Σ Γ A (tSort sA) -> typing Σ Γ (tInd ind inst args) (tSort sK) ->
 ∑ inst' args', Hc = tInd ind inst' args'.
Proof.
 intros h w nu r ch hA hI.
 pose proof (rI := PCUICArityRaise.raise_chain_right Σ r ch).
 assert (wI : C.whnf Σ Γ (tInd ind inst args)) by apply C.dn_whnf_ind.
 pose proof (cls := PCUICRaiseJoin.raise_heads_class wfΣ hNorm hInj h w nu hI wI I hI rI
   (PCUICArityRaise.raise_refl Σ _ _)).
 cbn in cls.
 pose proof (chI := PCUICRaiseJoin.raise_core_chain wfΣ hNorm hInj h w nu cls rI).
 pose proof (la := PCUICChainCollapse.chain_lagree wfΣ hNorm hInj h w wI chI).
 assert (eC : PCUICChainCollapse.lift_core Hc = Hc)
   by (destruct Hc; cbn in *; first [reflexivity|contradiction]).
 depelim la; try (destruct Hc; cbn in *; discriminate).
 - cbn [PCUICChainCollapse.lift_core] in c. rewrite eC in c.
   exact (ind_agreement_not_up _ _ _ _ _ nu
     (PCUICNormalInjectivity.type_ctor_inj_ind_left hInj _ _ _ _ _ _ _ _ wI w hI h
       (conv_Sym _ _ _ _ _ _ c))).
 - cbn [PCUICChainCollapse.lift_core] in *.
   match goal with
   | e : tInd _ _ _ = tInd _ _ _ |- _ => injection e; intros; subst
   end.
   eexists _, _. rewrite <- eC. eassumption.
Qed.

Lemma default_complete (ho : untyped_head_case_obligations) i x y
 (et : trans i.(hi_t) = x) (eu : trans i.(hi_u) = y) (plain : head_plain x y = true) :
 head_answer i (Untyped.head_default declarations (trans_local i.(hi_Γ)) x y).
Proof.
 subst x y.
 pose proof (left := i.(hi_left)). pose proof (sorted := i.(hi_sorted)).
 pose proof (right := i.(hi_right)). pose proof (comparable := i.(hi_comparable)).
 set (Γ := i.(hi_Γ)) in *. set (t := i.(hi_t)) in *. set (u := i.(hi_u)) in *.
 set (A := i.(hi_A)) in *. set (s := i.(hi_s)) in *.
 destruct (infer_total translated Γ t A left)
   as [t1 [X [[[_ typedX] raisedX] inferG]]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typedX) as [sX sortedX].
 destruct (type_head_total translated Γ X sX sortedX) as [H [[convXH whnfH] whnfG]].
 destruct (conv_typing wfΣ _  _ _ _ convXH) as [_ sortedH].
 (* The inferred head, without its lift, raises into the left type. *)
 set (Hc := PCUICChainCollapse.lift_core H).
 destruct (lift_core_whnf Γ H whnfH (sorted_not_upA wfΣ hInj hNorm _ _ _ sortedH)) as [whnfHc nuHc].
 fold Hc in whnfHc, nuHc.
 destruct (PCUICRaiseJoin.lift_core_typing sortedH) as [sHc sortedHc].
 fold Hc in sortedHc.
 assert (eHc : trans Hc = trans H) by (unfold Hc; destruct H; reflexivity).
 pose proof (raisedHc := PCUICArityRaise.raise_chain_left Σ
   (PCUICConversionChain.chain_sym (PCUICRaiseJoin.lift_core_chain sortedH))
   (PCUICArityRaise.raise_chain_left Σ
     (PCUICConversionChain.chain_cons (sX; conv_Sym _ _ _  _ _ _ convXH) (PCUICConversionChain.chain_nil _ _ _))
     raisedX)).
 fold Hc in raisedHc.
 (* The runtime probe. *)
 assert (probe : forall answer,
   exec (match trans H with
         | Ast.tProd na A0 B =>
           Untyped.conv (Ast.Env.vass na A0 :: trans_local Γ)
             (Ast.mkApps (Ast.lift 1 0 (trans t)) [Ast.tRel 0]) (Ast.mkApps (Ast.lift 1 0 (trans u)) [Ast.tRel 0])
         | _ =>
           match Untyped.record_projections_of declarations (trans H) with
           | Some projections => Untyped.all_conv (trans_local Γ) (projections [] (trans t)) (projections [] (trans u))
           | None => Untyped.neutral (trans_local Γ) (trans t) (trans u)
           end
         end) (Some answer) ->
   exec (Untyped.head_default declarations (trans_local Γ) (trans t) (trans u)) (Some answer)).
 { intros answer rest. unfold Untyped.head_default.
   eapply graph_bind; [exact (graph_infer _ _ _ inferG)|]. cbn beta.
   eapply graph_bind; [exact (graph_whnf _ _ _ whnfG)|]. cbn beta. exact rest. }
 rewrite <- eHc in probe. clearbody Hc. clear whnfG.
 (* Neither operand is a lambda. *)
 assert (lamT : Ast.isLambda (trans t) = false)
   by (destruct (trans t); destruct (trans u); try reflexivity; discriminate plain).
 assert (lamU : Ast.isLambda (trans u) = false)
   by (destruct (trans t); destruct (trans u); try reflexivity; discriminate plain).
 destruct (template_product_cases (trans Hc)) as [(na & A0 & B0 & eProd)|notProd].
 { (* A product: both operands are eta expanded, under the inferred domain. *)
   destruct (trans_prod_inv wfΣ hInj hNorm _ _ _ _ sortedHc eProd) as (sa & sb & C & D & eH & eC & eD).
   rewrite (PCUICRaiseJoin.strip_up_not_up nuHc) in eH. subst Hc A0 B0.
   destruct (raise_prod_split wfΣ hInj hNorm sortedHc raisedHc) as (na' & sa' & sb' & D' & B & chA & chCD).
   pose proof (leftP := PCUICChainCollapse.chain_retype wfΣ chA left).
   destruct (PCUICArityRaise.chain_target_sorted_any wfΣ chA _ sorted) as [sP product].
   pose proof (rightP := comparable_product_base Γ na' sa' sb' D' B A _ sP t u product leftP left right comparable).
   destruct (inversion_tProd sortedHc) as [_ codomainH].
   destruct (eta_complete_at i na' sa' sb' D' B sP na sa C (typing_wf_local codomainH)
     (PCUICConversionChain.chain_sym chCD) product leftP rightP) as [answer [graph correct]].
   exists answer. split; [|exact correct].
   apply probe. cbn [trans].
   assert (eL : trans (eta_body na' sa' sb' D' B t) = Ast.mkApps (Ast.lift 1 0 (trans t)) [Ast.tRel 0]).
   { rewrite (eta_body_trans wfΣ hInj hNorm _ _ _ _ _ _ _ _ left). destruct (trans t); try reflexivity. discriminate lamT. }
   assert (eU : trans (eta_body na' sa' sb' D' B u) = Ast.mkApps (Ast.lift 1 0 (trans u)) [Ast.tRel 0]).
   { rewrite (eta_body_trans wfΣ hInj hNorm _ _ _ _ _ _ _ _ right). destruct (trans u); try reflexivity. discriminate lamU. }
   change (trans (eta_body na' sa' sb' D' B i.(hi_t))) with (trans (eta_body na' sa' sb' D' B t)) in graph.
   change (trans (eta_body na' sa' sb' D' B i.(hi_u))) with (trans (eta_body na' sa' sb' D' B u)) in graph.
   rewrite eL, eU in graph. exact graph. }
 assert (probe' : forall tree answer,
   (match Untyped.record_projections_of declarations (trans Hc) with
    | Some projections => Untyped.all_conv (trans_local Γ) (projections [] (trans t)) (projections [] (trans u))
    | None => Untyped.neutral (trans_local Γ) (trans t) (trans u)
    end) = tree ->
   exec tree (Some answer) ->
   exec (Untyped.head_default declarations (trans_local Γ) (trans t) (trans u)) (Some answer)).
 { intros tree answer <- rest. apply probe. revert rest notProd. generalize (trans Hc).
   intros T' rest notProd. destruct T'; try exact rest. exfalso. eapply notProd. reflexivity. }
 clear probe.
 (* The left type's own head, for the neutral comparison. *)
 destruct (type_head_total translated Γ A s sorted) as [H' [[convAH' whnfH'] _]].
 destruct (conv_typing wfΣ _  _ _ _ convAH') as [_ sortedH'].
 pose proof (chAH' := PCUICConversionChain.chain_cons (s; convAH') (PCUICConversionChain.chain_nil _ _ _)).
 assert (notProdH' : forall na sA sB A B, H' <> tProd na sA sB A B).
 { intros na0 sA0 sB0 A0 B0 e. subst H'.
   destruct (PCUICArityRaise.raise_prod_target wfΣ hNorm hInj sortedHc whnfHc
     (PCUICArityRaise.raise_chain_right Σ raisedHc chAH')) as (? & ? & ? & ? & ? & e).
   subst Hc. eapply notProd. reflexivity. }
 assert (headInd : forall ind inst args, PCUICChainCollapse.lift_core H' = tInd ind inst args -> ∑ inst' args', Hc = tInd ind inst' args').
 { intros ind0 inst0 args0 e.
   pose proof (chAI := PCUICConversionChain.chain_trans chAH' (PCUICRaiseJoin.lift_core_chain sortedH')).
   destruct (PCUICRaiseJoin.lift_core_typing sortedH') as [sI typedI].
   rewrite e in chAI, typedI.
   exact (raise_into_ind Γ Hc A sHc s sI ind0 inst0 args0 sortedHc whnfHc nuHc raisedHc chAI sorted typedI). }
 destruct (AstUtils.decompose_app (trans Hc)) as [head rawargs] eqn:dec.
 assert (notIndHead : (forall ind inst, head <> Ast.tInd ind inst) ->
   forall ind inst args mdecl idecl, PCUICChainCollapse.lift_core H' = tInd ind inst args ->
     declared_inductive Σ ind mdecl idecl -> eta_record idecl = false).
 { intros notInd ind0 inst0 args0 mdecl0 idecl0 e _. exfalso.
   destruct (headInd _ _ _ e) as (inst' & args' & ->).
   cbn [trans] in dec. rewrite AstUtils.decompose_app_mkApps in dec; [|reflexivity].
   injection dec as e' _. exact (notInd _ _ (eq_sym e')). }
 destruct head.
 all: try (destruct (ho.(case_neutral) i H' plain convAH' sortedH' whnfH' notProdH'
          (notIndHead ltac:(intros ? ? ?; discriminate))) as [answer [neutralG complete]];
        exists answer; split; [|exact complete];
        eapply probe'; [|exact neutralG]; unfold Untyped.record_projections_of; rewrite dec; reflexivity).
 match goal with d : AstUtils.decompose_app _ = (Ast.tInd _ ?x, _) |- _ => rename x into inst end.
 destruct (template_trans_inductive_inv wfΣ hInj hNorm sortedHc dec) as [args [eH eargs]].
 rewrite (core_not_up _ nuHc) in eH. subst Hc.
 destruct (inversion_tInd sortedHc) as [mdecl [idecl [_ [declared _]]]].
 pose proof (lookup := declared_minductive_to_gen (wfΣ := wfΣ) (proj1 declared)).
 destruct (eta_record idecl) eqn:heta.
 - (* An eta record has a constructor, hence completed metadata. *)
   destruct (eta_record_inv heta) as [cd [ctors _]].
   assert (hd : declared_constructor Σ (ind, 0) mdecl idecl cd).
   { split; [exact declared|cbn; rewrite ctors; reflexivity]. }
   destruct (template_view_constructor _ _ (source_environment _ _ _ translated) ind 0 mdecl idecl cd hd)
     as [rmd [rid [[block one] found]]].
   pose proof (eta := template_translated_eta_record _ _ _ _ _ _ one).
   pose proof (chAK := PCUICConversionChain.chain_sym
     (PCUICRaiseJoin.raise_core_chain wfΣ hNorm hInj sortedHc whnfHc nuHc eq_refl raisedHc)).
   pose proof (leftK := PCUICChainCollapse.chain_retype wfΣ chAK left).
   pose proof (relK := PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj chAK sorted sortedHc).
   assert (spropK : Sort.is_sprop sHc = false).
   { pose proof (i.(hi_sprop)) as sp. fold s in sp. destruct s, sHc; cbn in *; try discriminate; reflexivity. }
   destruct (fresh_whnf_at Γ t _ sHc i.(hi_whnf) leftK sortedHc spropK) as [nK [nAK [AK [certK certTK]]]].
   destruct (joint_comparison_induction wfΣ hNorm hInj hComparison (S (nf_size i.(hi_n)))) as [_ [terms _]].
   pose proof (sizeK := normal_form_eqb_size _ _ _
     (terms _ (Nat.lt_succ_diag_r _) _ _ _ _ _ _ _ _ _ _ _ _
       (normal_ctx_bridge_refl (typing_wf_local left)) i.(hi_cert0) certK i.(hi_red))).
   assert (compK : lazy_delta_base_types Σ Γ (tInd ind inst args) i.(hi_A2)).
   { destruct comparable as [ch|(a & a' & eA & _)].
     - left. exact (PCUICConversionChain.chain_trans (PCUICConversionChain.chain_sym chAK) ch).
     - exfalso. rewrite eA in chAK.
       pose proof (PCUICRaiseJoin.chain_to_sort_head wfΣ hNorm hInj sortedHc whnfHc nuHc
         (PCUICConversionChain.chain_sym chAK)) as e. discriminate e. }
   set (i' := {| hi_Γ := Γ; hi_t := t; hi_u := u; hi_A := tInd ind inst args; hi_A2 := i.(hi_A2);
     hi_s := sHc; hi_s' := i.(hi_s'); hi_n := nK; hi_n' := i.(hi_n'); hi_A' := AK; hi_A'' := i.(hi_A'');
     hi_nA := nAK; hi_nA' := i.(hi_nA'); hi_certT := certTK; hi_certU := i.(hi_certU);
     hi_t0 := t; hi_cert0 := certK; hi_red := conv_Refl _ _ _  _ _ leftK;
     hi_whnf := i.(hi_whnf); hi_whnf' := i.(hi_whnf');
     hi_ih := fun child lt => i.(hi_ih) child ltac:(rewrite sizeK; exact lt);
     hi_left := leftK; hi_right := right; hi_sorted := sortedHc; hi_sorted' := i.(hi_sorted');
     hi_comparable := compK; hi_sprop := spropK; hi_nu := i.(hi_nu); hi_nu' := i.(hi_nu') |}).
   destruct (ho.(case_record) i' ind inst args mdecl idecl rmd rid _ _ _
     (conv_Refl _ _ _  _ _ sortedHc) sortedHc declared heta block one)
     as [answer [projG complete]].
   exists answer. split.
   + eapply probe'; [|exact projG]. unfold Untyped.record_projections_of. rewrite dec, found, eta, heta. reflexivity.
   + intros [converted]. apply complete. constructor. exact (conversion_retype wfΣ converted leftK).
 - (* Not an eta record: a neutral. *)
   destruct (ho.(case_neutral) i H' plain convAH' sortedH' whnfH' notProdH') as [answer [neutralG complete]].
   { intros ind' inst' args' mdecl' idecl' shape declared'.
     destruct (headInd _ _ _ shape) as (inst'' & args'' & e). injection e as <- _ _.
     destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) declared')
       (declared_inductive_to_gen (wfΣ := wfΣ) declared)) as [<- <-]. exact heta. }
   exists answer. split; [|exact complete].
   eapply probe'; [|exact neutralG]. unfold Untyped.record_projections_of. rewrite dec.
   pose proof (template_view_nonrecord _ _ (source_environment _ _ _ translated) _ _ _ declared heta) as no.
   destruct (template_inductive declarations ind) as [[rmd rid]|]; [cbn in no; rewrite no|]; reflexivity.
Qed.

Lemma mismatch_complete i x y (et : trans i.(hi_t) = x) (eu : trans i.(hi_u) = y)
 (mismatch : head_mismatch x y = true) :
 ∥ convSpec0 typing Σ i.(hi_Γ)  i.(hi_t) i.(hi_u) i.(hi_A) ∥ -> False.
Proof.
 destruct i as [Γ t u A A2 s s' n n' AT AU nA nA' certT certU t0 cert0 red stop stop' ih left right sorted sorted' comparable sprop nu nu'];
   cbn [hi_Γ hi_t hi_u hi_A] in *. intros [converted]. subst x y.
 (* The right operand's certificate agrees with the left one's. *)
 pose proof (happ := joint_steps_certified_neutral_app wfΣ hNorm hInj hComparison).
 pose proof (closed := wf_local_closed_context (wfΣ := wfΣ) (typing_wf_local left)).
 destruct (conv_typing wfΣ _  _ _ _ converted) as [_ rightA].
 destruct (fresh_whnf_at Γ u A s stop' rightA sorted sprop) as [n2 [nA2 [A3 [certG certU2]]]].
 pose proof (agree := comparison_complete_observe wfΣ hNorm hInj happ (conv_Refl _ _ _  _ _ sorted)
   (conv_Trans _ _ _  _ _ _ _ closed red converted) cert0 certG).
 destruct (whnf_form_shape _ certT _ _ _ _ _ _ eq_refl) as [sortT prodT].
 destruct (whnf_form_shape _ certU2 _ _ _ _ _ _ eq_refl) as [sortU prodU].
 destruct (forms_agree_shape _ _ agree) as [eqS eqP].
 destruct (typed_trans_shape _ _ _ left nu) as [tS tP]. destruct (typed_trans_shape _ _ _ rightA nu') as [uS uP].
 apply (mismatch_shapes _ _ mismatch); congruence.
Qed.

Theorem head_step_complete (ho : untyped_head_case_obligations) :
 untyped_head_obligations (Σ := Σ) (declarations := declarations).
Proof.
 constructor. intros Γ t0 t u A A2 s s' n n' A' A'' nA nA' cert0 certT certU red stop stop' nu nu' ih left right sorted sorted' comparable sprop.
 pose (i := {| hi_Γ := Γ; hi_t := t; hi_u := u; hi_A := A; hi_A2 := A2; hi_s := s; hi_s' := s'; hi_n := n; hi_n' := n';
   hi_A' := A'; hi_A'' := A''; hi_nA := nA; hi_nA' := nA';
   hi_certT := certT; hi_certU := certU; hi_t0 := t0; hi_cert0 := cert0; hi_red := red; hi_whnf := stop; hi_whnf' := stop'; hi_ih := ih;
   hi_left := left; hi_right := right; hi_sorted := sorted; hi_sorted' := sorted'; hi_comparable := comparable;
   hi_sprop := sprop; hi_nu := nu; hi_nu' := nu' |}).
 change (head_answer_full i (Untyped.head_step declarations universes (trans_local Γ) (trans t) (trans u))).
 destruct (ast_shape_prod (trans t) && ast_shape_prod (trans u)) eqn:shape.
 { (* Two products: the only branch where the operands may merely be chained types. *)
   destruct (trans t) eqn:et; try discriminate shape; destruct (trans u) eqn:eu; try discriminate shape.
   exact (prods_complete i _ _ _ _ _ _ et eu). }
 apply (head_answer_full_of i _ shape (ho.(case_movable) i)).
 change (head_answer i (Untyped.head_step declarations universes (trans_local i.(hi_Γ)) (trans i.(hi_t)) (trans i.(hi_u)))).
 destruct (Ast.isLambda (trans t) || Ast.isLambda (trans u)) eqn:lambda;
   [exact (lambda_complete i lambda)|].
 destruct (head_mismatch (trans t) (trans u)) eqn:mismatch.
 { exists false. split; [|intro converted; exfalso; exact (mismatch_complete i _ _ eq_refl eq_refl mismatch converted)].
   unfold Untyped.head_step. cbn [hi_t hi_u hi_Γ i]. destruct (trans t); destruct (trans u);
     try discriminate lambda; try discriminate mismatch; constructor. }
 unfold Untyped.head_step. cbn [hi_t hi_u hi_Γ i].
 destruct (trans t) eqn:et; destruct (trans u) eqn:eu; try discriminate lambda; try discriminate mismatch;
   try discriminate shape.
 all: try exact (default_complete ho i _ _ et eu eq_refl).
 all: exact (sorts_complete i _ _ et eu).
Qed.
End Heads.
