(* Distributed under the terms of the MIT license. *)
(** * Certified case comparison

    Empty SProp eliminations compare independently of their proof scrutinees.
    Relevant cases compare supported neutral scrutinees and structural or
    erased proof branch bodies. Shared predicate annotations use normalization
    uniqueness; differing returns in empty cases use type comparison.
    No certified comparison contract is used. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICGlobalEnv PCUICAnnotatedCumulTyping PCUICRenameTyp PCUICWeakeningEnvTyp PCUICEquality
  PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete
  PCUICNormalFormEquality PCUICNormalStructuralComplete PCUICNormalAppInjectivity
  PCUICNormalContextComplete PCUICChainCollapse.
From Stdlib Require Import ssreflect ssrbool.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Change only the predicate return term; its telescope and universe data
    are kept, so the two returns are checked in the same context. *)
Definition predicate_with_return (p : predicate term) (r : term) : predicate term :=
  {| pparams := p.(pparams); pindices := p.(pindices); psort := p.(psort);
     puinst := p.(puinst); pcontext := p.(pcontext); preturn := r |}.

Lemma typing_case_scrutinee {cf : checker_flags} {gc : GuardChecker} {Σ Γ ci p c brs T} :
  typing Σ Γ (tCase ci p c brs) T ->
  typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))).
Proof.
  intro typed. depind typed; [|eauto..].
  match goal with
  | side : case_side_conditions _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct side
  end.
  subst indices. assumption.
Qed.

(** Branch bodies in the structural type fragment, or erased proofs. Their
    context and type forms are unrestricted. *)
Inductive structural_branch_forms : normal_form -> Type :=
| sbf_nil : structural_branch_forms nfNil
| sbf_cons nctx nty nb nbs :
    structural_neutral_argument_form nb -> structural_branch_forms nbs ->
    structural_branch_forms (nfCons (nfBranch nctx nty nb) nbs).
Derive Signature for structural_branch_forms.

Section CaseComparison.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

Theorem neutral_case_empty_proof_scrutinees_comparison
    {Γ ci p c c' n m A B s s' md id} :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_ctors) = [] -> id.(ind_relevance) = Irrelevant ->
  deep_neutral Σ Γ (tCase ci p c []) n A s ->
  deep_neutral Σ Γ (tCase ci p c' []) m B s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros declared empty irrelevant left right.
  destruct (normal_derivation_neutral_case_empty wfΣ _ left _ _ declared empty irrelevant)
    as (np & nctx & nret & nc & shape).
  destruct (normal_derivation_neutral_case_empty wfΣ _ right _ _ declared empty irrelevant)
    as (mp & mctx & mret & mc & shape'). subst n m.
  destruct (normal_derivation_neutral_case_empty_inv wfΣ declared irrelevant left)
    as (ci0 & p0 & c0 & md0 & id0 & nI0 & ?s_nI0 & node0 & _ & _ & _ & _ & _ &
      declared0 & _ & _ & _ & side0 & branches0 & args0 & context0 & return0 & scrutinee0).
  destruct (normal_derivation_neutral_case_empty_inv wfΣ declared irrelevant right)
    as (ci1 & p1 & c1 & md1 & id1 & nI1 & ?s_nI1 & node1 & _ & _ & _ & _ & _ &
      declared1 & _ & _ & _ & side1 & branches1 & args1 & context1 & return1 & scrutinee1).
  noconf node0. noconf node1.
  pose proof declared0 as decl0. pose proof declared1 as decl1.
  unshelve eapply declared_inductive_to_gen in decl0, decl1; tea.
  destruct (declared_inductive_inj decl0 decl1) as [<- <-].
  pose (typeUnique := fun Γ A n m s s'
    (l : deep_type Σ Γ A n s) (r : deep_type Σ Γ A m s') =>
    (deep_type_unique wfΣ hNorm hInj l r).1).
  pose (termUnique := fun Γ t A n m nA mA s s'
    (l : deep_normal Σ Γ t n A nA s) (r : deep_normal Σ Γ t m A mA s') =>
    (deep_normal_unique wfΣ hNorm hInj l r).1).
  pose proof (args_unique_of_term_unique termUnique _ _ _ _ _ args0 args1) as ep.
  pose proof (context_unique_of_type_term_unique typeUnique termUnique
    _ _ _ _ context0 context1) as ectx.
  pose proof (deep_type_unique wfΣ hNorm hInj return0 return1).1 as eret.
  assert (ec : normal_form_eqb Σ nc mc = true).
  { eapply (complete_proof_case wfΣ hNorm hInj);
      [| |exact scrutinee0|exact scrutinee1]. all: reflexivity. }
  cbn [normal_form_eqb branches_el_gen list_el_gen].
  now rw !eqb_refl ?normal_sort_eqb_refl
    (normal_form_eqb_refl _ (normal_instance p.(puinst))) ep ectx
    (normal_form_eqb_el _ _ _ _ _ eret (normal_sort_eqb_refl _ _)) ec.
Qed.

(** A chain from a structural neutral type compares its form with the form
    of the target up to lifts: the target's weak-head normal form is a lift
    of a neutral whose form is the left one, at the left sort. *)
Lemma structural_neutral_chain_el (injective : DeclarativeNeutralInjectivity Σ)
    {Γ A B n m S S'} :
  structural_neutral_form n ->
  deep_type Σ Γ A n S -> deep_type Σ Γ B m S' -> Chain Σ Γ A B ->
  normal_type_el_eqb Σ S n S' m = true.
Proof.
  intros shape hA hB ch.
  destruct (deep_type_reduction_certificate Σ Γ A n S hA) as [A0 [redA hA0]].
  destruct (deep_type_reduction_certificate Σ Γ B m S' hB) as [B0 [redB hB0]].
  pose proof (deep_type_red_whnf redA) as whA.
  pose proof (deep_type_red_whnf redB) as whB.
  pose proof (normal_ctx_bridge_refl (typing_wf_local
    (deep_type_has_type Σ _ _ _ _ hA))) as bridge.
  pose proof (chain_reducts wfΣ bridge redA redB ch) as ch0.
  assert (core : nf_el_core n = true) by (destruct shape; reflexivity).
  assert (notUp : forall s0 s1 n', n <> nfUp s0 s1 n')
    by (intros ? ? ? e; destruct shape; discriminate e).
  assert (notV : nf_is_indV n = false) by (destruct shape; reflexivity).
  pose proof (deep_type_whnf_not_up notUp notV hA0) as coreA.
  pose proof (deep_type_whnf_core_not_prod core hA0) as notProd.
  pose proof (normal_derivation_type_sorting Σ _ hA0) as tA0.
  pose proof (normal_derivation_type_sorting Σ _ hB0) as tB0.
  destruct (chain_core_right wfΣ hNorm hInj tA0 whA notProd coreA tB0 whB ch0)
    as [[r [R [tC [wC conv]]]]|lifted];
    [|exfalso; exact (deep_type_whnf_core_not_var wfΣ core hA0 lifted)].
  destruct (deep_type_whnf_lift_core whB hB0) as [[_ hC]|lifted];
    [|exfalso; exact (core_conv_var_node_absurd wfΣ hInj core hA0 whA wC tA0 tC conv lifted)].
  pose proof (normal_derivation_type_sorting Σ _ hC) as tC'.
  destruct (deep_type_whnf_neutral_inv Γ A0 n S
    (structural_neutral_form_neutral n shape) hA0) as [sA [UA neLeft]].
  pose proof (normal_derivation_neutral_whne wfΣ neLeft) as neutralLeft.
  pose proof (hInj Γ  A0 (lift_core B0) S (nf_core_sort S' m) r
    (dn_whnf_ne Σ Γ A0 neutralLeft) wC tA0 tC' conv) as typeAgreement.
  pose proof (type_agreement_neutral_right typeAgreement neutralLeft)
    as neutralRight.
  destruct (deep_type_whnf_whne_certificate neutralRight hC)
    as [sB [UB neRight]].
  rw (el_gen_generic (normal_form_eqb Σ) Σ S n S' m core).
  rw (conv_sorts_agree wfΣ hNorm hInj tA0 tC' conv).
  cbn [andb].
  eapply (structural_neutral_declarative_comparison wfΣ hNorm hInj);
    [exact injective|exact shape|apply dpt_sort|exact neLeft|exact neRight|exact conv].
Qed.

(** A local case step: only the return-type comparison remains a child
    obligation. Parameters and contexts have the same source, and both
    scrutinees are proofs of the same empty proposition. *)
Lemma neutral_case_empty_return_comparison
    {Γ ci p r' c c' np nctx nret nc m A B s s' md id} :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_ctors) = [] -> id.(ind_relevance) = Irrelevant ->
  (forall mret R R',
    deep_type Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) nret R ->
    deep_type Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) r' mret R' ->
    normal_type_el_eqb Σ R nret R' mret = true) ->
  deep_neutral Σ Γ (tCase ci p c [])
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) np nctx nret nfNil nc nfNil) A s ->
  deep_neutral Σ Γ (tCase ci (predicate_with_return p r') c' []) m B s' ->
  normal_form_eqb Σ
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) np nctx nret nfNil nc nfNil) m = true.
Proof.
  intros declared empty irrelevant compareReturn left right.
  destruct (normal_derivation_neutral_case_empty wfΣ _ right _ _ declared empty irrelevant)
    as (mp & mctx & mret & mc & shape'). subst m.
  destruct (normal_derivation_neutral_case_empty_inv wfΣ declared irrelevant left)
    as (ci0 & p0 & c0 & md0 & id0 & nI0 & ?s_nI0 & node0 & _ & _ & _ & _ & _ &
      declared0 & _ & _ & _ & side0 & branches0 & args0 & context0 & return0 & scrutinee0).
  destruct (normal_derivation_neutral_case_empty_inv wfΣ declared irrelevant right)
    as (ci1 & p1 & c1 & md1 & id1 & nI1 & ?s_nI1 & node1 & _ & _ & _ & _ & _ &
      declared1 & _ & _ & _ & side1 & branches1 & args1 & context1 & return1 & scrutinee1).
  noconf node0. noconf node1.
  pose proof declared as decl. pose proof declared0 as decl0.
  pose proof declared1 as decl1.
  unshelve eapply declared_inductive_to_gen in decl, decl0, decl1; tea.
  destruct (declared_inductive_inj decl decl0) as [<- <-].
  destruct (declared_inductive_inj decl decl1) as [<- <-].
  cbn [predicate_with_return] in args1, context1, return1, scrutinee1.
  pose (typeUnique := fun Γ A n m s s'
    (l : deep_type Σ Γ A n s) (r : deep_type Σ Γ A m s') =>
    (deep_type_unique wfΣ hNorm hInj l r).1).
  pose (termUnique := fun Γ t A n m nA mA s s'
    (l : deep_normal Σ Γ t n A nA s) (r : deep_normal Σ Γ t m A mA s') =>
    (deep_normal_unique wfΣ hNorm hInj l r).1).
  pose proof (args_unique_of_term_unique termUnique _ _ _ _ _ args0 args1) as ep.
  pose proof (context_unique_of_type_term_unique typeUnique termUnique
    _ _ _ _ context0 context1) as ectx.
  pose proof (compareReturn _ _ _ return0 return1) as eret.
  destruct side0 as [_ _ _ _ _ _ _ _ _ _ _ eps0].
  destruct side1 as [_ _ _ _ _ _ _ _ _ _ _ eps1].
  cbn [predicate_with_return] in eps1.
  rw -eps0 -eps1 in eret.
  assert (ec : normal_form_eqb Σ nc mc = true).
  { eapply (complete_proof_case wfΣ hNorm hInj);
      [| |exact scrutinee0|exact scrutinee1]. all: reflexivity. }
  cbn [normal_form_eqb predicate_with_return branches_el_gen list_el_gen].
  now rw !eqb_refl ?normal_sort_eqb_refl
    (normal_form_eqb_refl _ (normal_instance p.(puinst))) ep ectx
    eret ec.
Qed.

Theorem neutral_case_empty_structural_return_comparison
    {Γ ci p r' c c' np nctx nret nc m A B s s' md id} :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_ctors) = [] -> id.(ind_relevance) = Irrelevant ->
  structural_type_form nret ->
  Chain Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) r' ->
  deep_neutral Σ Γ (tCase ci p c [])
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) np nctx nret nfNil nc nfNil) A s ->
  deep_neutral Σ Γ (tCase ci (predicate_with_return p r') c' []) m B s' ->
  normal_form_eqb Σ
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) np nctx nret nfNil nc nfNil) m = true.
Proof.
  intros declared empty irrelevant shape converted left right.
  eapply neutral_case_empty_return_comparison; try eassumption.
  intros mret S S' returnLeft returnRight.
  exact (structural_chain_el_comparison_complete wfΣ hNorm hInj _ shape
    _ _ _ _ _ _ _
    (normal_ctx_bridge_refl (typing_wf_local
      (deep_type_has_type Σ _ _ _ _ returnLeft))) returnLeft returnRight converted).
Qed.

Theorem neutral_case_empty_neutral_return_comparison
    (injective : DeclarativeNeutralInjectivity Σ)
    {Γ ci p r' c c' np nctx nret nc m A B s s' md id} :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_ctors) = [] -> id.(ind_relevance) = Irrelevant ->
  structural_neutral_form nret ->
  Chain Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) r' ->
  deep_neutral Σ Γ (tCase ci p c [])
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) np nctx nret nfNil nc nfNil) A s ->
  deep_neutral Σ Γ (tCase ci (predicate_with_return p r') c' []) m B s' ->
  normal_form_eqb Σ
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) np nctx nret nfNil nc nfNil) m = true.
Proof.
  intros declared empty irrelevant shape converted left right.
  eapply neutral_case_empty_return_comparison; try eassumption.
  intros mret S S' returnLeft returnRight.
  exact (structural_neutral_chain_el injective
    shape returnLeft returnRight converted).
Qed.

(** Declarative neutral injectivity supplies return conversion. The typing
    side condition identifies the stored telescope with the declared one. *)
Lemma neutral_case_empty_declarative_return_conversion
    (injective : DeclarativeNeutralInjectivity Σ)
    {Γ ci p r' c c' np nctx nret nc m A B s s' R md id} :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_relevance) = Irrelevant ->
  deep_neutral Σ Γ (tCase ci p c [])
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) np nctx nret nfNil nc nfNil) A s ->
  deep_neutral Σ Γ (tCase ci (predicate_with_return p r') c' []) m B s' ->
  convSpec0 typing Σ Γ  (tCase ci p c [])
    (tCase ci (predicate_with_return p r') c' []) (tSort R) ->
  Chain Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) r'.
Proof.
  intros declared irrelevant left right converted.
  pose proof (declarative_neutral_injectivity injective Γ _ _ _ (dpt_sort Σ Γ R)
    (normal_derivation_neutral_whne wfΣ left)
    (normal_derivation_neutral_whne wfΣ right) converted) as agreement.
  destruct (declarative_neutral_case_left agreement)
    as (p1 & c1 & brs1 & typs & indices & md1 & id1 & node & _ & _ & predicateConv & _).
  noconf node.
  pose proof predicateConv.2.2.2 as returnConv.
  cbn [predicate_with_return] in returnConv.
  destruct (normal_derivation_neutral_case_empty_inv wfΣ declared irrelevant left)
    as (ci0 & p0 & c0 & md0 & id0 & nI0 & ?s_nI0 & node0 & _ & _ & _ & _ & _ &
      declared0 & _ & _ & _ & side0 & _).
  noconf node0.
  pose proof declared as decl. pose proof declared0 as decl0.
  unshelve eapply declared_inductive_to_gen in decl, decl0; tea.
  destruct (declared_inductive_inj decl decl0) as [<- <-].
  destruct side0 as [_ _ _ _ contextEq _ _ _ _ _ _ _].
  rw -(case_predicate_context_eq contextEq) in returnConv.
  exact returnConv.
Qed.

(** Branch conversion is stated in the stored context. The typing cache
    identifies it with the context used by branch normalization. *)
Theorem structural_branches_comparison
    {Γ ci md id p k ctors brs brs' typs n m} :
  All2i (fun i cd br => eq_context_upto_names br.(bcontext)
    (cstr_branch_context ci.(ci_ind) md cd)) k ctors brs ->
  conv_branches (fun Δ t v A => convSpec0 typing Σ Δ  t v A)
    Γ p brs brs' typs ->
  structural_branch_forms n ->
  deep_branches Σ Γ ci md id p k ctors brs n ->
  deep_branches Σ Γ ci md id p k ctors brs' m ->
  normal_form_eqb Σ n m = true.
Proof.
  induction ctors as [|cd ctors IH] in k, brs, brs', typs, n, m |- *;
    intros caches converted shape left right.
  - unfold deep_branches in left, right. depelim left. depelim right.
    apply normal_form_eqb_refl.
  - depelim caches. depelim converted.
    unfold deep_branches in left, right. depelim left. depelim right.
    depelim shape; try discriminate.
    inversion H; subst nctx1 nty1 nb1 nbs1; clear H.
    destruct y as [bctx body]. destruct y0 as [bctx' body'].
    cbn in *.
    destruct c as [branchAlpha bodyConverted].
    assert (rightCache : eq_context_upto_names bctx'
      (cstr_branch_context ci.(ci_ind) md cd)).
    { etransitivity; [|exact a].
      now symmetry. }
    assert (contextAlpha : eq_context_upto_names
      (case_branch_type ci.(ci_ind) md id p
        {| bcontext := bctx; bbody := body |}
        (case_predicate_term ci md id p) k cd).1
      (case_branch_type ci.(ci_ind) md id p
        {| bcontext := bctx'; bbody := body' |}
        (case_predicate_term ci md id p) k cd).1).
    { rw !case_branch_type_fst
        (case_branch_context_eq (p := p)
          (br := {| bcontext := bctx; bbody := body |}) a)
        (case_branch_context_eq (p := p)
          (br := {| bcontext := bctx'; bbody := body' |}) rightCache).
      apply inst_case_context_alpha. exact branchAlpha. }
    pose proof (deep_context_alpha_comparison wfΣ hNorm hInj
      contextAlpha left1 right1) as ectx.
    assert (extendedAlpha : eq_context_upto_names
      (Γ ,,, (case_branch_type ci.(ci_ind) md id p
        {| bcontext := bctx'; bbody := body' |}
        (case_predicate_term ci md id p) k cd).1)
      (Γ ,,, (case_branch_type ci.(ci_ind) md id p
        {| bcontext := bctx; bbody := body |}
        (case_predicate_term ci md id p) k cd).1)).
    { apply All2_app; [now symmetry|reflexivity]. }
    pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ left2)) as wfLeft.
    pose proof (deep_type_alpha (wfΣ := wfΣ) wfLeft extendedAlpha right2) as rightType.
    pose proof (deep_normal_alpha (wfΣ := wfΣ) wfLeft extendedAlpha right3) as rightBody.
    pose proof (deep_type_unique wfΣ hNorm hInj left2 rightType) as ety.
    assert (eb : normal_form_eqb Σ nb nb0 = true).
    { destruct s as [nb bodyShape|proposition].
      - rw -(case_branch_context_eq (p := p)
          (br := {| bcontext := bctx; bbody := body |}) a) in bodyConverted.
        eapply deep_normal_structural_comparison;
          [exact wfΣ|exact hNorm|exact hInj|exact bodyShape|exact left3|exact rightBody|exact bodyConverted].
      - pose proof (deep_normal_proof_sort left3) as proofSort. subst s0.
        pose proof ety.2 as sorts.
        destruct s1; cbn [normal_sort_eqb] in sorts; try discriminate.
        eapply (complete_proof_case wfΣ hNorm hInj);
          [| |exact left3|exact rightBody]. all: reflexivity. }
    pose proof (IH _ _ _ _ _ _ caches converted shape left4 right4) as erest.
    cbn [normal_form_eqb]. now rw ectx ety.1 eb erest.
Qed.

(** A relevant match can have any number of branches. With shared
    predicate and branch terms, only the scrutinee needs conversion
    completeness. Case typing excludes record eta at its inductive type. *)
Theorem neutral_case_relevant_shared_predicate_comparison
    (injective : DeclarativeNeutralInjectivity Σ)
    {Γ ci p c c' brs np nctx nret nbs nc m A B s s' md id} :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_relevance) = Relevant ->
  structural_neutral_form nc ->
  declarative_neutral_agree Σ Γ (tCase ci p c brs) (tCase ci p c' brs) ->
  deep_neutral Σ Γ (tCase ci p c brs)
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) np nctx nret nbs nc nfNil) A s ->
  deep_neutral Σ Γ (tCase ci p c' brs) m B s' ->
  normal_form_eqb Σ
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) np nctx nret nbs nc nfNil) m = true.
Proof.
  intros declared relevant scrutineeShape agreement left right.
  assert (sortRelevant : isSortRel (id.(ind_sort)@[p.(puinst)]) Relevant).
  { pose proof (ind_relevance_compat (on_declared_inductive declared).2) as rel.
    rw relevant in rel. destruct id.(ind_sort); cbn in *; try discriminate; reflexivity. }
  destruct (declarative_neutral_case_left agreement)
    as (p1 & c1 & brs1 & typs & indices & md1 & id1 & node & _ & _ & _ & scrutinees & _).
  noconf node.
  destruct (normal_derivation_neutral_case_relevant wfΣ _ right _ _ declared relevant)
    as (mp & mctx & mret & mbs & mc & shape'). subst m.
  destruct (normal_derivation_neutral_case_inv wfΣ declared relevant left)
    as (ci0 & p0 & c0 & brs0 & md0 & id0 & si0 & sI0 & nI0 & Tc0 & nTc0 & ?s_nTc0 &
      node0 & _ & _ & _ & _ & _ & declared0 & _ & _ & side0 & _ &
      args0 & context0 & return0 & branches0 & scrutinee0 & _ & _ & _).
  destruct (normal_derivation_neutral_case_inv wfΣ declared relevant right)
    as (ci2 & p2 & c2 & brs2 & md2 & id2 & si2 & sI2 & nI2 & Tc2 & nTc2 & ?s_nTc2 &
      node2 & _ & _ & _ & _ & _ & declared2 & _ & _ & _ & _ &
      args2 & context2 & return2 & branches2 & scrutinee2 & _ & _ & _).
  noconf node0. noconf node2.
  pose proof declared as decl. pose proof declared0 as decl0.
  pose proof declared2 as decl2.
  unshelve eapply declared_inductive_to_gen in decl, decl0, decl2; tea.
  destruct (declared_inductive_inj decl decl0) as [<- <-].
  destruct (declared_inductive_inj decl decl2) as [<- <-].
  pose (typeUnique := fun Γ A n m s s'
    (l : deep_type Σ Γ A n s) (r : deep_type Σ Γ A m s') =>
    (deep_type_unique wfΣ hNorm hInj l r).1).
  pose (termUnique := fun Γ t A n m nA mA s s'
    (l : deep_normal Σ Γ t n A nA s) (r : deep_normal Σ Γ t m A mA s') =>
    (deep_normal_unique wfΣ hNorm hInj l r).1).
  pose proof (args_unique_of_term_unique termUnique _ _ _ _ _ args0 args2) as ep.
  pose proof (context_unique_of_type_term_unique typeUnique termUnique
    _ _ _ _ context0 context2) as ectx.
  pose proof (deep_type_unique wfΣ hNorm hInj return0 return2).1 as eret.
  pose proof (branches_unique_of_type_term_unique typeUnique termUnique
    _ _ _ _ _ _ _ _ _ _ branches0 branches2) as ebs.
  destruct side0 as [_ _ _ _ _ _ _ _ _ noEta _ _].
  assert (ec : normal_form_eqb Σ nc mc = true).
  { eapply (structural_neutral_declarative_comparison wfΣ hNorm hInj injective);
      [exact scrutineeShape| |exact scrutinee0|exact scrutinee2|exact scrutinees].
    eapply dpt_ind; eassumption. }
  cbn [normal_form_eqb branches_el_gen list_el_gen].
  now rw !eqb_refl ?normal_sort_eqb_refl
    (normal_form_eqb_refl _ (normal_instance p.(puinst))) ep ectx
    (normal_form_eqb_el _ _ _ _ _ eret (normal_sort_eqb_refl _ _))
    (branches_el_gen_of_eqb _ _ _ _ _ ebs (normal_sort_eqb_refl _ _)) ec.
Qed.

(** Different branch bodies are allowed when their contexts agree up to binder names and
    their left forms belong to the supported branch fragment. *)
Theorem neutral_case_relevant_structural_branches_comparison
    (injective : DeclarativeNeutralInjectivity Σ)
    {Γ ci p c c' brs brs' np nctx nret nbs nc m A B s s' md id} :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_relevance) = Relevant ->
  structural_neutral_form nc -> structural_branch_forms nbs ->
  declarative_neutral_agree Σ Γ (tCase ci p c brs) (tCase ci p c' brs') ->
  deep_neutral Σ Γ (tCase ci p c brs)
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) np nctx nret nbs nc nfNil) A s ->
  deep_neutral Σ Γ (tCase ci p c' brs') m B s' ->
  normal_form_eqb Σ
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) np nctx nret nbs nc nfNil) m = true.
Proof.
  intros declared relevant scrutineeShape branchShape agreement left right.
  assert (sortRelevant : isSortRel (id.(ind_sort)@[p.(puinst)]) Relevant).
  { pose proof (ind_relevance_compat (on_declared_inductive declared).2) as rel.
    rw relevant in rel. destruct id.(ind_sort); cbn in *; try discriminate; reflexivity. }
  destruct (declarative_neutral_case_left agreement)
    as (p1 & c1 & brs1 & typs & indices & md1 & id1 & node & _ & _ & _ & scrutinees & branchConversions).
  noconf node.
  destruct (normal_derivation_neutral_case_relevant wfΣ _ right _ _ declared relevant)
    as (mp & mctx & mret & mbs & mc & shape'). subst m.
  destruct (normal_derivation_neutral_case_inv wfΣ declared relevant left)
    as (ci0 & p0 & c0 & brs0 & md0 & id0 & si0 & sI0 & nI0 & Tc0 & nTc0 & ?s_nTc0 &
      node0 & _ & _ & _ & _ & _ & declared0 & _ & _ & side0 & branchTyping0 &
      args0 & context0 & return0 & branches0 & scrutinee0 & _ & _ & _).
  destruct (normal_derivation_neutral_case_inv wfΣ declared relevant right)
    as (ci2 & p2 & c2 & brs2 & md2 & id2 & si2 & sI2 & nI2 & Tc2 & nTc2 & ?s_nTc2 &
      node2 & _ & _ & _ & _ & _ & declared2 & _ & _ & _ & _ &
      args2 & context2 & return2 & branches2 & scrutinee2 & _ & _ & _).
  noconf node0. noconf node2.
  pose proof declared as decl. pose proof declared0 as decl0.
  pose proof declared2 as decl2.
  unshelve eapply declared_inductive_to_gen in decl, decl0, decl2; tea.
  destruct (declared_inductive_inj decl decl0) as [<- <-].
  destruct (declared_inductive_inj decl decl2) as [<- <-].
  pose (typeUnique := fun Γ A n m s s'
    (l : deep_type Σ Γ A n s) (r : deep_type Σ Γ A m s') =>
    (deep_type_unique wfΣ hNorm hInj l r).1).
  pose (termUnique := fun Γ t A n m nA mA s s'
    (l : deep_normal Σ Γ t n A nA s) (r : deep_normal Σ Γ t m A mA s') =>
    (deep_normal_unique wfΣ hNorm hInj l r).1).
  pose proof (args_unique_of_term_unique termUnique _ _ _ _ _ args0 args2) as ep.
  pose proof (context_unique_of_type_term_unique typeUnique termUnique
    _ _ _ _ context0 context2) as ectx.
  pose proof (deep_type_unique wfΣ hNorm hInj return0 return2).1 as eret.
  assert (ebs : normal_form_eqb Σ nbs mbs = true).
  { eapply structural_branches_comparison;
      [|exact branchConversions|exact branchShape|exact branches0|exact branches2].
    destruct branchTyping0 as [_ branchesTyped].
    eapply All2i_impl; [exact branchesTyped|].
    intros i cd br typed. exact typed.1. }
  destruct side0 as [_ _ _ _ _ _ _ _ _ noEta _ _].
  assert (ec : normal_form_eqb Σ nc mc = true).
  { eapply (structural_neutral_declarative_comparison wfΣ hNorm hInj injective);
      [exact scrutineeShape| |exact scrutinee0|exact scrutinee2|exact scrutinees].
    eapply dpt_ind; eassumption. }
  cbn [normal_form_eqb branches_el_gen list_el_gen].
  now rw !eqb_refl ?normal_sort_eqb_refl
    (normal_form_eqb_refl _ (normal_instance p.(puinst))) ep ectx
    (normal_form_eqb_el _ _ _ _ _ eret (normal_sort_eqb_refl _ _))
    (branches_el_gen_of_eqb _ _ _ _ _ ebs (normal_sort_eqb_refl _ _)) ec.
Qed.

(** Relevant case comparison starts after the scrutinee is exposed as a
    weak-head neutral, as in the case branch of the conversion algorithm. *)
Lemma deep_normal_relevant_case_neutral
    {Γ ci p c brs n A nA s R md id} :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_relevance) = Relevant -> whne Σ Γ c ->
  typing Σ Γ (tCase ci p c brs) (tSort R) ->
  deep_normal Σ Γ (tCase ci p c brs) n A nA s ->
  ∑ T S, deep_neutral Σ Γ (tCase ci p c brs) n T S.
Proof.
  intros declared relevant scrutineeNeutral sorted normal.
  destruct (deep_normal_typed_at_sort wfΣ hNorm hInj normal sorted)
    as [R' typeCert].
  eapply (deep_type_whne_certificate wfΣ hNorm hInj); [|exact typeCert].
  eapply dn_whne_case;
    [exact declared|exact relevant| |exact scrutineeNeutral].
  exact (typing_case_scrutinee (deep_normal_soundness Σ _ _ _ _ _ _ normal)).
Qed.

(** A type-valued empty case is already a weak-head neutral. Its normal
    certificate therefore exposes a neutral certificate for the same form. *)
Lemma deep_normal_empty_case_neutral
    {Γ ci p c n A nA s R md id} :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_ctors) = [] -> id.(ind_relevance) = Irrelevant ->
  typing Σ Γ (tCase ci p c []) (tSort R) ->
  deep_normal Σ Γ (tCase ci p c []) n A nA s ->
  ∑ T S, deep_neutral Σ Γ (tCase ci p c []) n T S.
Proof.
  intros declared empty irrelevant sorted normal.
  destruct (deep_normal_typed_at_sort wfΣ hNorm hInj normal sorted)
    as [R' typeCert].
  eapply (deep_type_whne_certificate wfΣ hNorm hInj); [|exact typeCert].
  eapply dn_whne_case_empty; [exact declared|exact irrelevant|exact empty|reflexivity|].
  exact (typing_case_scrutinee (deep_normal_soundness Σ _ _ _ _ _ _ normal)).
Qed.

Theorem deep_normal_empty_case_proof_scrutinees_comparison
    {Γ ci p c c' n m A B nA nB s s' R R' md id} :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_ctors) = [] -> id.(ind_relevance) = Irrelevant ->
  typing Σ Γ (tCase ci p c []) (tSort R) ->
  typing Σ Γ (tCase ci p c' []) (tSort R') ->
  deep_normal Σ Γ (tCase ci p c []) n A nA s ->
  deep_normal Σ Γ (tCase ci p c' []) m B nB s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros declared empty irrelevant sorted sorted' left right.
  destruct (deep_normal_empty_case_neutral declared empty irrelevant sorted left)
    as [T [S neutralLeft]].
  destruct (deep_normal_empty_case_neutral declared empty irrelevant sorted' right)
    as [T' [S' neutralRight]].
  exact (neutral_case_empty_proof_scrutinees_comparison
    declared empty irrelevant neutralLeft neutralRight).
Qed.

End CaseComparison.

End AbstractPositivity.

Set Default Goal Selector "!".
