(* Distributed under the terms of the MIT license. *)
(** Comparison beneath neutral applications, projections, relevant cases, and
    fixpoint spines. Argument, branch, and recursive body changes are witnessed
    by joinable weak-head reductions. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICEquality PCUICGlobalEnv PCUICCases PCUICRenameTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalSound PCUICNormalComplete PCUICNormalInjectivity
  PCUICNormalContextComplete PCUICNormalReductionComplete PCUICNormalFormEquality
  PCUICNormalFixCongruenceComplete.
From Stdlib Require Import ssreflect ssrbool.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** A branch body is reduced in its instantiated stored context. *)
Definition branch_reduction_congruence {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (Γ : context) (p : predicate term)
    (br br' : branch term) : Type :=
  eq_context_upto_names br.(bcontext) br'.(bcontext) ×
  whred_joinable (Σ := Σ) (Γ ,,, inst_case_branch_context p br)
    br.(bbody) br'.(bbody).

Lemma branch_reduction_congruence_refl {cf : checker_flags} {gc : GuardChecker} Σ Γ p br :
  branch_reduction_congruence Σ Γ p br br.
Proof. split; [reflexivity|apply whred_joinable_refl]. Qed.

(** Shared annotations may contain arbitrary types and terms. Application
    binders may differ in name. Fixpoint spines have their own rule because
    their forms use a separate spine constructor. *)
Inductive neutral_reduction_congruence {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (Γ : context) : term -> term -> Type :=
| nrc_refl t : neutral_reduction_congruence Σ Γ t t
| nrc_app na na' sa sb A B f g a b :
    eq_binder_annot na na' ->
    isFixApp f = false -> isFixApp g = false ->
    neutral_reduction_congruence Σ Γ f g ->
    whred_joinable (Σ := Σ) Γ a b ->
    neutral_reduction_congruence Σ Γ
      (tApp na sa sb A B f a) (tApp na' sa sb A B g b)
| nrc_proj p u params s c c' :
    neutral_reduction_congruence Σ Γ c c' ->
    neutral_reduction_congruence Σ Γ
      (tProj p u params s c) (tProj p u params s c')
| nrc_case ci p c c' brs brs' md id :
    declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
    neutral_reduction_congruence Σ Γ c c' ->
    All2 (branch_reduction_congruence Σ Γ p) brs brs' ->
    neutral_reduction_congruence Σ Γ (tCase ci p c brs) (tCase ci p c' brs')
| nrc_fix defs defs' idx args args' :
    All2 (mfix_entry_reduction_congruence Σ Γ (fix_context defs)) defs defs' ->
    All2 (spine_entry_reduction_congruence Σ Γ) args args' ->
    neutral_reduction_congruence Σ Γ
      (mkApps (tFix defs idx) args) (mkApps (tFix defs' idx) args').

Section CongruenceComparison.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

Theorem branches_reduction_congruence_comparison
    {Γ ci md id p k ctors brs brs' n m} :
  All2i (fun i cd br => eq_context_upto_names br.(bcontext)
    (cstr_branch_context ci.(ci_ind) md cd)) k ctors brs ->
  All2 (branch_reduction_congruence Σ Γ p) brs brs' ->
  deep_branches Σ Γ ci md id p k ctors brs n ->
  deep_branches Σ Γ ci md id p k ctors brs' m ->
  normal_form_eqb Σ n m = true.
Proof.
  induction ctors as [|cd ctors IH] in k, brs, brs', n, m |- *;
    intros caches agreement left right.
  - unfold deep_branches in left, right. depelim left. depelim right.
    apply normal_form_eqb_refl.
  - depelim caches. depelim agreement.
    unfold deep_branches in left, right. depelim left. depelim right.
    match goal with
    | h : branch_reduction_congruence _ _ _ _ _ |- _ =>
      destruct h as [branchAlpha bodies]
    end.
    destruct y as [bctx body]. destruct y0 as [bctx' body'].
    cbn in *.
    assert (rightCache : eq_context_upto_names bctx'
      (cstr_branch_context ci.(ci_ind) md cd)).
    { etransitivity; [|exact a]. now symmetry. }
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
    pose proof (deep_type_unique wfΣ hNorm hInj left2 rightType).1 as ety.
    rw -(case_branch_context_eq (p := p)
      (br := {| bcontext := bctx; bbody := body |}) a) in bodies.
    pose proof (deep_normal_joinable_comparison wfΣ hNorm hInj
      bodies whred_joinable_refl left3 rightBody).1 as eb.
    pose proof (IH _ _ _ _ _ caches agreement left4 right4) as erest.
    cbn [normal_form_eqb]. now rw ectx ety eb erest.
Qed.

Lemma neutral_case_reduction_congruence_comparison
    {Γ ci p c c' brs brs' n m A B s s' md id} :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  (forall nc mc Tc Tc' sc sc',
    deep_neutral Σ Γ c nc Tc sc -> deep_neutral Σ Γ c' mc Tc' sc' ->
    normal_form_eqb Σ nc mc = true) ->
  All2 (branch_reduction_congruence Σ Γ p) brs brs' ->
  deep_neutral Σ Γ (tCase ci p c brs) n A s ->
  deep_neutral Σ Γ (tCase ci p c' brs') m B s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros declared relevant scrutineeComplete branchAgreement left right.
  destruct (normal_derivation_neutral_case_relevant wfΣ _ left _ _ declared relevant)
    as (np & nctx & nret & nbs & nc & shape). subst n.
  destruct (normal_derivation_neutral_case_relevant wfΣ _ right _ _ declared relevant)
    as (mp & mctx & mret & mbs & mc & shape'). subst m.
  destruct (normal_derivation_neutral_case_inv wfΣ declared relevant left)
    as (ci0 & p0 & c0 & brs0 & md0 & id0 & si0 & sI0 & nI0 & Tc0 & nTc0 & ?s_nTc0 &
      node0 & _ & _ & _ & _ & _ & declared0 & _ & _ & _ & branchTyping0 &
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
  { eapply branches_reduction_congruence_comparison;
      [|exact branchAgreement|exact branches0|exact branches2].
    destruct branchTyping0 as [_ branchesTyped].
    eapply All2i_impl; [exact branchesTyped|].
    intros i cd br typed. exact typed.1. }
  pose proof (scrutineeComplete _ _ _ _ _ _ scrutinee0 scrutinee2) as ec.
  cbn [normal_form_eqb list_el_gen].
  now rw !eqb_refl ?normal_sort_eqb_refl
    (normal_form_eqb_refl _ (normal_instance p.(puinst))) ep ectx
    (normal_form_eqb_el _ _ _ _ _ eret (normal_sort_eqb_refl _ _))
    (branches_el_gen_of_eqb _ _ _ _ _ ebs (normal_sort_eqb_refl _ _)) ec.
Qed.

Theorem neutral_reduction_congruence_comparison
    {Γ x y} (agreement : neutral_reduction_congruence Σ Γ x y) :
  forall n m A B s s', deep_neutral Σ Γ x n A s -> deep_neutral Σ Γ y m B s' ->
  normal_form_eqb Σ n m = true.
Proof.
  induction agreement; intros n m X Y sx sy left right.
  - exact (normal_derivation_determinism wfΣ hNorm hInj _ left _ _ _ right).1.
  - destruct (normal_derivation_neutral_app_form _ left e0)
      as (nf & nA & nB & narg & ->).
    destruct (normal_derivation_neutral_app_form _ right e1)
      as (mf & mA & mB & marg & ->).
    destruct (normal_derivation_neutral_app_inv left)
      as (na0 & A0 & B0 & f0 & a0 & S & Tf & node & rel & binder & function & head & dom & cod & arg).
    destruct (normal_derivation_neutral_app_inv right)
      as (na1 & A1 & B1 & g0 & b0 & S' & Tg & node' & rel' & binder' & function' & head' & dom' & cod' & arg').
    noconf node. noconf node'.
    pose proof (IHagreement _ _ _ _ _ _ head head') as ef.
    pose proof (deep_type_unique wfΣ hNorm hInj dom dom').1 as edom.
    assert (alpha : eq_context_upto_names (Γ ,, vass na sa A) (Γ ,, vass na' sa A)).
    { constructor; [constructor; exact e|reflexivity]. }
    pose proof (deep_type_alpha_unique wfΣ hNorm hInj alpha cod cod').1 as ecod.
    pose proof (deep_normal_joinable_comparison wfΣ hNorm hInj
      w whred_joinable_refl arg arg').1 as ea.
    cbn [normal_form_eqb]. unfold eq_binder_annot in e.
    now rw e !eqb_refl ?normal_sort_eqb_refl ef
      (normal_form_eqb_el _ _ _ _ _ edom (normal_sort_eqb_refl _ _))
      (normal_form_eqb_el _ _ _ _ _ ecod (normal_sort_eqb_refl _ _)) ea.
  - destruct (normal_derivation_neutral_proj_form _ left) as (np & nc & ->).
    destruct (normal_derivation_neutral_proj_form _ right) as (mp & mc & ->).
    destruct (normal_derivation_neutral_proj_inv left)
      as (u0 & params0 & c0 & md & id & cd & pd & sr & nI & nfield & Tc & src &
        node & instance & declared & len & type & paramsCert & typed & scrut & field & sort).
    destruct (normal_derivation_neutral_proj_inv right)
      as (u1 & params1 & c1 & md' & id' & cd' & pd' & sr' & nI' & nfield' & Tc' & src' &
        node' & instance' & declared' & len' & type' & paramsCert' & typed' & scrut' & field' & sort').
    noconf node. noconf node'.
    pose proof declared as decl. pose proof declared' as decl'.
    unshelve eapply declared_projection_to_gen in decl, decl'; tea.
    destruct (declared_projection_inj decl decl') as [<- [<- [<- <-]]].
    pose (termUnique := fun Γ t A n m nA mA s s'
      (l : deep_normal Σ Γ t n A nA s) (r : deep_normal Σ Γ t m A mA s') =>
      (deep_normal_unique wfΣ hNorm hInj l r).1).
    eapply neutral_proj_components_unique; [exact termUnique|exact paramsCert|exact paramsCert'|].
    exact (IHagreement _ _ _ _ _ _ scrut scrut').
  - eapply neutral_case_reduction_congruence_comparison;
      [exact d|exact e|exact IHagreement|exact a|exact left|exact right].
  - eapply (neutral_fix_reduction_congruence_comparison wfΣ hNorm hInj); eassumption.
Qed.
(** Reduction of an argument is a congruence even though neutral application
    does not reduce its argument at weak head. *)
Corollary neutral_app_argument_whred_comparison
    {Γ na sa sb A B f a b n m T T' s s'} :
  isFixApp f = false -> whred Σ Γ a b ->
  deep_neutral Σ Γ (tApp na sa sb A B f a) n T s ->
  deep_neutral Σ Γ (tApp na sa sb A B f b) m T' s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros ordinary reduced left right.
  assert (joined : whred_joinable (Σ := Σ) Γ a b).
  { exists b. split; [exact reduced|apply dn_red_refl]. }
  exact (neutral_reduction_congruence_comparison
    (nrc_app Σ Γ na na sa sb A B f f a b
      (eq_binder_annot_refl na) ordinary ordinary (nrc_refl Σ Γ f) joined)
    _ _ _ _ _ _ left right).
Qed.
End CongruenceComparison.

End AbstractPositivity.

Set Default Goal Selector "!".
