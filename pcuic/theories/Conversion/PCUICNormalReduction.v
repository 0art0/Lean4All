(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICUnivSubst PCUICCases PCUICCumulativitySpec PCUICTyping PCUICGlobalEnv
  PCUICNormalLegacy PCUICNormal.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

(** All reduction and normal-form judgments in this file are the active
    judgments from PCUICNormal. Only the pure syntax predicates [value_head],
    [value_former], [whnf_former] and [value_head_mkApps]
    are shared with the legacy module; no legacy reduction proof is used. *)
Definition normal_step_property (P : context -> term -> term -> Type) j : Type :=
  match j with nj_step Γ t u => P Γ t u | _ => unit end.

Section Shape.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma normal_derivation_step_head j (h : normal_derivation Σ j) :
  normal_step_property (fun _ t _ => value_head t = false) j.
Proof.
  induction h; cbn [normal_step_property] in *; try exact tt;
    unfold value_head in *; rewrite ?head_tapp ?head_mkApps //=.
Qed.

Lemma deep_whred1_not_value_head {Γ t v} : whred1 Σ Γ t v -> value_head t = false.
Proof. exact (normal_derivation_step_head (nj_step Γ t v)). Qed.

Lemma deep_whred1_mkApps_nostep {Γ f args v} :
  ~~ isApp f -> value_former f = true -> whred1 Σ Γ (mkApps f args) v -> False.
Proof.
  intros hf hv h. pose proof (deep_whred1_not_value_head h) as e.
  unfold value_head in e. rewrite (value_head_mkApps hf) in e. congruence.
Qed.

Lemma deep_whred1_tConstruct {Γ i k u args v} :
  whred1 Σ Γ (mkApps (tConstruct i k u) args) v -> False.
Proof. exact (deep_whred1_mkApps_nostep (f := tConstruct i k u) (args := args) eq_refl eq_refl). Qed.
Lemma deep_whred1_tCoFix {Γ mfix idx args v} :
  whred1 Σ Γ (mkApps (tCoFix mfix idx) args) v -> False.
Proof. exact (deep_whred1_mkApps_nostep (f := tCoFix mfix idx) (args := args) eq_refl eq_refl). Qed.
Lemma deep_whred1_tInd {Γ i u args v} :
  whred1 Σ Γ (mkApps (tInd i u) args) v -> False.
Proof. exact (deep_whred1_mkApps_nostep (f := tInd i u) (args := args) eq_refl eq_refl). Qed.
Lemma deep_whred1_tSort {Γ s v} : whred1 Σ Γ (tSort s) v -> False.
Proof. exact (deep_whred1_mkApps_nostep (f := tSort s) (args := []) eq_refl eq_refl). Qed.
Lemma deep_whred1_tProd {Γ na A B v} : whred1 Σ Γ (tProd na A B) v -> False.
Proof. exact (deep_whred1_mkApps_nostep (f := tProd na A B) (args := []) eq_refl eq_refl). Qed.
Lemma deep_whred1_tLambda {Γ na A b v} : whred1 Σ Γ (tLambda na A b) v -> False.
Proof. unfold whred1. intro h. depelim h. Qed.
Lemma deep_whred1_tFix_bare {Γ mfix idx v} : whred1 Σ Γ (tFix mfix idx) v -> False.
Proof. unfold whred1. intro h. depelim h. Qed.

Lemma deep_whred1_tApp_inv {Γ f a v} : whred1 Σ Γ (tApp f a) v ->
  (∑ na A b, f = tLambda na A b)
  + (∑ mfix idx args narg fn,
       (f = mkApps (tFix mfix idx) args)
       × (unfold_fix mfix idx = Some (narg, fn)) × (#|args| = narg))
  + (∑ f', whred1 Σ Γ f f').
Proof.
  unfold whred1. intro h. depelim h.
  - left; left. now do 3 eexists.
  - left; right. now do 5 eexists.
  - left; right. now do 5 eexists.
  - right. now eexists.
Qed.

Lemma deep_whred1_tFix_short {Γ mfix idx args narg fn v} :
  unfold_fix mfix idx = Some (narg, fn) -> #|args| <= narg ->
  whred1 Σ Γ (mkApps (tFix mfix idx) args) v -> False.
Proof.
  intros hu. revert v. induction args using rev_ind; intros v hlen h.
  - cbn in h. exact (deep_whred1_tFix_bare h).
  - rewrite length_app /= in hlen. rewrite mkApps_app /= in h.
    destruct (deep_whred1_tApp_inv h)
      as [[(na & A & bd & e)|(mfix2 & idx2 & args2 & narg2 & fn2 & e & hu2 & hlen2)]|(f' & hf')].
    + pose proof (f_equal head e) as e'.
      rewrite (value_head_mkApps (f := tFix mfix idx) eq_refl) in e'.
      cbn in e'. discriminate e'.
    + destruct (mkApps_eq_inj e eq_refl eq_refl) as [hhd htl].
      noconf hhd. rewrite hu in hu2. noconf hu2. subst args2. lia.
    + eapply IHargs; [|exact hf']. lia.
Qed.
End Shape.

(** A fixpoint spine has a single outer comparison constructor, including
    after neutral type conversion. Ordinary application cannot split it into
    an [nfApp] around a shorter [nfFix]. This is a structural invariant and
    needs neither well-formedness nor any metatheoretic assumption. *)
Definition normal_fix_form_property j : Type :=
  match j with
  | nj_neutral _ t n _ _ | nj_type_whnf _ t n _ =>
    forall mfix idx args, t = mkApps (tFix mfix idx) args ->
      ∑ nds ns, n = nfFix idx nds ns
  | _ => unit
  end.

Lemma normal_derivation_fix_form {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : normal_fix_form_property j.
Proof.
  induction h; cbn [normal_fix_form_property] in *; try exact tt;
    intros mf ix ar et; try solve [eauto].
  all: pose proof (f_equal head et) as eh;
    rewrite ?head_mkApps ?head_tapp in eh;
    cbn [head decompose_app decompose_app_rec] in eh; try discriminate eh.
  - match goal with guard : isFixApp _ = false |- _ =>
      unfold isFixApp in guard; rewrite eh in guard; discriminate guard
    end.
  - injection eh as em ei. subst mf ix. now do 2 eexists.
Qed.

Lemma deep_neutral_fix_form {cf : checker_flags} Σ Γ mfix idx args n A s :
  normal_derivation Σ (nj_neutral Γ (mkApps (tFix mfix idx) args) n A s) ->
  ∑ nds ns, n = nfFix idx nds ns.
Proof. intro h. exact (normal_derivation_fix_form Σ _ h _ _ _ eq_refl). Qed.

Lemma deep_type_whnf_fix_form {cf : checker_flags} Σ Γ mfix idx args n s :
  deep_type_whnf Σ Γ (mkApps (tFix mfix idx) args) n s ->
  ∑ nds ns, n = nfFix idx nds ns.
Proof. intro h. exact (normal_derivation_fix_form Σ _ h _ _ _ eq_refl). Qed.


Local Ltac solve_case_relevance :=
  match goal with
  | d : irrelevant_case_data _ _ _ _ _ _ |- _ =>
    pose proof (ic_relevance d); congruence
  end.

Section Determinism.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Determinism of raw steps needs no normalization, constructor injectivity,
    relevance exclusivity, or correctness of the deep test. The declaration
    lookup separates ordinary case reduction from irrelevant iota. *)
Lemma normal_derivation_step_deterministic j (h : normal_derivation Σ j) :
  normal_step_property (fun Γ t v => forall v', whred1 Σ Γ t v' -> v = v') j.
Proof.
  induction h; cbn [normal_step_property] in *; try exact tt;
    intros v' h'; unfold whred1 in h'.
  - (* wh_beta *)
    depelim h'.
    + reflexivity.
    + (* wh_fix: the head would be both a lambda and a fixpoint spine *)
      exfalso. pose proof (e' := f_equal head H).
      rewrite (value_head_mkApps (f := tFix _ _) eq_refl) in e'.
      cbn in e'. discriminate e'.
    + (* wh_fix_arg: same clash *)
      exfalso. pose proof (e' := f_equal head H).
      rewrite (value_head_mkApps (f := tFix _ _) eq_refl) in e'.
      cbn in e'. discriminate e'.
    + exfalso. eapply deep_whred1_tLambda; eassumption.

  - (* wh_zeta *) now depelim h'.
  - (* wh_rel *) depelim h'. congruence.
  - (* wh_delta *)
    depelim h'.
    unshelve eapply declared_constant_to_gen in d, d0; tea.
    pose proof (declared_constant_inj _ _ d d0). subst decl0. congruence.

  - (* Relevant iota. *)
    depelim h'.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst args0. congruence.
    + exfalso. solve_case_relevance.
    + exfalso. pose proof (f_equal head H) as e'.
      rewrite (value_head_mkApps (f := tConstruct _ _ _) eq_refl) in e'.
      rewrite (value_head_mkApps (f := tCoFix _ _) eq_refl) in e'. discriminate e'.
    + exfalso. eapply deep_whred1_tConstruct; eassumption.

  - (* Irrelevant iota: the deep tests determine availability, not the reduct. *)
    depelim h'.
    + exfalso. solve_case_relevance.
    + apply irrelevant_case_reduct_unique.
    + exfalso. solve_case_relevance.
    + exfalso. solve_case_relevance.

  - (* Cofix under a relevant match. *)
    depelim h'.
    + exfalso. pose proof (f_equal head H) as e'.
      rewrite (value_head_mkApps (f := tConstruct _ _ _) eq_refl) in e'.
      rewrite (value_head_mkApps (f := tCoFix _ _) eq_refl) in e'. discriminate e'.
    + exfalso. solve_case_relevance.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst. congruence.
    + exfalso. eapply deep_whred1_tCoFix; eassumption.

  - (* wh_cofix_proj *)
    depelim h'.
    + (* another cofix step at the same spine *)
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst. congruence.
    + exfalso. pose proof (e' := f_equal head H).
      rewrite (value_head_mkApps (f := tCoFix _ _) eq_refl) in e'.
      rewrite (value_head_mkApps (f := tConstruct _ _ _) eq_refl) in e'. discriminate e'.
    + exfalso. eapply deep_whred1_tCoFix; eassumption.

  - (* wh_proj *)
    depelim h'.
    + exfalso. pose proof (e' := f_equal head H).
      rewrite (value_head_mkApps (f := tConstruct _ _ _) eq_refl) in e'.
      rewrite (value_head_mkApps (f := tCoFix _ _) eq_refl) in e'. discriminate e'.
    + (* another projection at the same spine *)
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst. congruence.
    + exfalso. eapply deep_whred1_tConstruct; eassumption.

  - (* wh_fix *)
    depelim h'.
    + (* beta: impossible, see the [wh_beta] case *)
      exfalso. pose proof (e' := f_equal head H).
      rewrite (value_head_mkApps (f := tFix _ _) eq_refl) in e'.
      cbn in e'. discriminate e'.
    + (* another fix step at the same spine *)
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst args0. congruence.
    + (* the recursive argument steps, but it is a constructor *)
      exfalso.
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst args0.
      match goal with hc : isConstruct_app _ = true |- _ =>
        unfold isConstruct_app in hc;
        destruct (decompose_app a) as [hd tl] eqn:eda; cbn in hc;
        destruct hd; try discriminate hc end.
      pose proof (ha := decompose_app_inv eda). subst a.
      eapply deep_whred1_tConstruct; eassumption.
    + (* the head steps, but a fixpoint waiting for its argument does not *)
      exfalso. eapply deep_whred1_tFix_short; [eassumption| |eassumption]. lia.

  - (* wh_fix_arg *)
    depelim h'.
    + exfalso. pose proof (e' := f_equal head H).
      rewrite (value_head_mkApps (f := tFix _ _) eq_refl) in e'.
      cbn in e'. discriminate e'.
    + exfalso.
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst args0.
      match goal with hc : isConstruct_app _ = true |- _ =>
        unfold isConstruct_app in hc;
        destruct (decompose_app a) as [hd tl] eqn:eda; cbn in hc;
        destruct hd; try discriminate hc end.
      pose proof (ha := decompose_app_inv eda). subst a.
      eapply deep_whred1_tConstruct; eassumption.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst args0. f_equal. now apply IHh.
    + exfalso. eapply deep_whred1_tFix_short; [eassumption| |eassumption]. lia.

  - (* wh_app *)
    depelim h'.
    + exfalso. eapply deep_whred1_tLambda; eassumption.
    + exfalso. eapply deep_whred1_tFix_short; [eassumption| |eassumption]. lia.
    + exfalso. eapply deep_whred1_tFix_short; [eassumption| |eassumption]. lia.
    + f_equal. now apply IHh.

  - (* wh_case *)
    depelim h'.
    + exfalso. eapply deep_whred1_tConstruct; eassumption.
    + exfalso. solve_case_relevance.
    + exfalso. eapply deep_whred1_tCoFix; eassumption.
    + f_equal. now apply IHh.

  - (* wh_proj_c *)
    depelim h'.
    + exfalso. eapply deep_whred1_tCoFix; eassumption.
    + exfalso. eapply deep_whred1_tConstruct; eassumption.
    + f_equal. now apply IHh.
Qed.

Theorem deep_whred1_det {Γ t v v'} :
  whred1 Σ Γ t v -> whred1 Σ Γ t v' -> v = v'.
Proof. exact (fun h => normal_derivation_step_deterministic _ h v'). Qed.
End Determinism.

Section NeutralShape.
Context {cf : checker_flags} {Σ : global_env_ext}.

Definition normal_neutral_shape j : Type :=
  match j with nj_whne _ t => whnf_former (head t) = false | _ => unit end.

Lemma normal_derivation_neutral_shape j (h : normal_derivation Σ j) : normal_neutral_shape j.
Proof.
  induction h; cbn [normal_neutral_shape] in *; try exact tt;
    try (rewrite ?head_tapp //=).
  all: rewrite (value_head_mkApps (f := tFix _ _) eq_refl) //.
Qed.

Lemma deep_whne_not_whnf_former {Γ t} : whne Σ Γ t -> whnf_former (head t) = false.
Proof. exact (normal_derivation_neutral_shape (nj_whne Γ t)). Qed.

Lemma deep_whne_tLambda_False {Γ na A b} : whne Σ Γ (tLambda na A b) -> False.
Proof. intro h. pose proof (deep_whne_not_whnf_former h) as e. discriminate e. Qed.

Lemma deep_whne_tConstruct_False {Γ i k u args} :
  whne Σ Γ (mkApps (tConstruct i k u) args) -> False.
Proof.
  intro h. pose proof (deep_whne_not_whnf_former h) as e.
  rewrite (value_head_mkApps (f := tConstruct _ _ _) eq_refl) in e. discriminate e.
Qed.
Lemma deep_whne_tCoFix_False {Γ mfix idx args} :
  whne Σ Γ (mkApps (tCoFix mfix idx) args) -> False.
Proof.
  intro h. pose proof (deep_whne_not_whnf_former h) as e.
  rewrite (value_head_mkApps (f := tCoFix _ _) eq_refl) in e. discriminate e.
Qed.
Lemma deep_whne_not_isConstruct_app {Γ a} : whne Σ Γ a -> isConstruct_app a = false.
Proof.
  intro h. pose proof (deep_whne_not_whnf_former h) as e.
  unfold isConstruct_app, head in *. destruct (decompose_app a).1; cbn in *; congruence.
Qed.

Lemma deep_whred1_tFix_undef {Γ mfix idx args v} :
  unfold_fix mfix idx = None ->
  whred1 Σ Γ (mkApps (tFix mfix idx) args) v -> False.
Proof.
  intro hu. revert v. induction args using rev_ind; intros v h.
  - cbn in h. exact (deep_whred1_tFix_bare h).
  - rewrite mkApps_app /= in h. depelim h.
    + pose proof (e' := f_equal head H).
      rewrite (value_head_mkApps (f := tFix _ _) eq_refl) in e'.
      cbn in e'. discriminate e'.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. congruence.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. congruence.
    + now eapply IHargs.
Qed.

(** A fixpoint whose recursive argument is present but stuck is itself stuck.
    The two hypotheses on that argument are what the [whne_tFix_stuck] case of
    the induction below supplies from its own induction hypothesis. *)
Lemma deep_whred1_tFix_stuck {Γ mfix idx narg fn a} :
  unfold_fix mfix idx = Some (narg, fn) ->
  (fix_relevance Σ mfix idx = Some Relevant ->
    forall w, whred1 Σ Γ a w -> False) ->
  (* A neutral argument is not constructor headed. For an irrelevant
     recursive declaration, the operational relevance guards conflict. *)
  (fix_relevance Σ mfix idx = Some Relevant ->
     isConstruct_app a = true -> False) ->
  forall args v, nth_error args narg = Some a ->
  whred1 Σ Γ (mkApps (tFix mfix idx) args) v -> False.
Proof.
  intros hu hns hnc args. induction args using rev_ind; intros v hnth h.
  - now rewrite nth_error_nil in hnth.
  - rewrite mkApps_app /= in h.
    (* where the recursive argument sits in [args ++ [x]] *)
    destruct (Nat.lt_total narg #|args|) as [hlt|[heq|hgt]].
    + (* strictly inside [args]: the head is already stuck, by induction *)
      rewrite nth_error_app1 in hnth; [assumption|].
      depelim h.
      * pose proof (e' := f_equal head H).
        rewrite (value_head_mkApps (f := tFix _ _) eq_refl) in e'.
        cbn in e'. discriminate e'.
      * destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
        noconf hhd. subst args0.
        match goal with hu2 : unfold_fix _ _ = Some _ |- _ =>
          rewrite hu in hu2; noconf hu2 end. lia.
      * destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
        noconf hhd. subst args0.
        match goal with hu2 : unfold_fix _ _ = Some _ |- _ =>
          rewrite hu in hu2; noconf hu2 end. lia.
      * now eapply IHargs.
    + (* it is the last argument: the fixpoint would fire here *)
      subst narg. rewrite nth_error_app2 in hnth; [lia|].
      rewrite Nat.sub_diag /= in hnth. noconf hnth.
      depelim h.
      * pose proof (e' := f_equal head H).
        rewrite (value_head_mkApps (f := tFix _ _) eq_refl) in e'.
        cbn in e'. discriminate e'.
      * destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
        noconf hhd. subst args0.
        match goal with
        | hr : fix_relevance Σ mfix idx = Some Relevant,
          hc : isConstruct_app ?y = true |- _ => exact (hnc hr hc)
        end.
      * destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
        noconf hhd. subst args0. eapply hns; eassumption.
      * eapply deep_whred1_tFix_short; [exact hu| |eassumption]. lia.
    + (* beyond the spine: there is no such argument *)
      exfalso. rewrite nth_error_app2 in hnth; [lia|].
      destruct (narg - #|args|) as [|k] eqn:ek; [lia|].
      cbn in hnth. destruct k; cbn in hnth; discriminate.
Qed.


End NeutralShape.

(** An irrelevant recursive argument can itself reduce; the fixpoint still
    cannot inspect it. This result does not need deep-test consistency. *)
Lemma deep_whred1_tFix_irrel {cf : checker_flags} {Σ : global_env_ext}
    {Γ mfix idx args narg fn a v} :
  unfold_fix mfix idx = Some (narg, fn) -> nth_error args narg = Some a ->
  fix_relevance Σ mfix idx = Some Irrelevant ->
  whred1 Σ Γ (mkApps (tFix mfix idx) args) v -> False.
Proof.
  intros hu hn hi r. eapply deep_whred1_tFix_stuck; [exact hu| | |exact hn|exact r].
  - intros hr. congruence.
  - intros hr. congruence.
Qed.

Definition normal_nostep_property {cf : checker_flags} (Σ : global_env_ext) j : Type :=
  match j with
  | nj_whne Γ t | nj_whnf Γ t => forall v, whred1 Σ Γ t v -> False
  | _ => unit
  end.

Section NoStep.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  (hTest : IrrelevantCaseTestConsistent Σ).

Lemma normal_derivation_nostep j (h : normal_derivation Σ j) : normal_nostep_property Σ j.
Proof.
  induction h; cbn [normal_nostep_property] in *; try exact tt;
    intros v step; unfold whred1 in step.
  - depelim step. congruence.
  - depelim step.
    unshelve eapply declared_constant_to_gen in d, d0; tea.
    pose proof (declared_constant_inj _ _ d d0). subst decl0. congruence.
  - depelim step.
    + now eapply deep_whne_tLambda_False.
    + unfold isFixApp in e.
      rewrite (value_head_mkApps (f := tFix _ _) eq_refl) in e. discriminate e.
    + unfold isFixApp in e.
      rewrite (value_head_mkApps (f := tFix _ _) eq_refl) in e. discriminate e.
    + now eapply IHh.
  - now eapply deep_whred1_tFix_undef.
  - eapply deep_whred1_tFix_short; [exact e| |exact step]. now apply nth_error_None.
  - eapply deep_whred1_tFix_stuck; [exact e| | |exact e0|exact step].
    + intros hr w r. exact (IHh w r).
    + intros hr hc. pose proof (deep_whne_not_isConstruct_app h) as hn. congruence.
  - eapply deep_whred1_tFix_irrel; eassumption.
  - depelim step.
    + now eapply deep_whne_tConstruct_False.
    + solve_case_relevance.
    + now eapply deep_whne_tCoFix_False.
    + now eapply IHh.
  - depelim step.
    + solve_case_relevance.
    + pose proof (hTest _ _ _ _ _ d d0 _ _ _ _ h1 h2 step1 step2) as etest. congruence.
    + solve_case_relevance.
    + solve_case_relevance.
  - depelim step.
    + match goal with h : nth_error [] _ = Some _ |- _ =>
        rewrite nth_error_nil in h; discriminate h end.
    + pose proof (ic_one_branch d0) as ebr. discriminate ebr.
    + congruence.
    + congruence.
  - depelim step.
    + now eapply deep_whne_tCoFix_False.
    + now eapply deep_whne_tConstruct_False.
    + now eapply IHh.
  - now eapply IHh.
  - exact (deep_whred1_tSort step).
  - exact (deep_whred1_tProd step).
  - exact (deep_whred1_tLambda step).
  - exact (deep_whred1_tInd step).
  - exact (deep_whred1_tConstruct step).
  - exact (deep_whred1_tCoFix step).
Qed.

Theorem deep_whnf_nostep {Γ t v} : whnf Σ Γ t -> whred1 Σ Γ t v -> False.
Proof. exact (fun h => normal_derivation_nostep _ h v). Qed.
Theorem deep_whne_nostep {Γ t v} : whne Σ Γ t -> whred1 Σ Γ t v -> False.
Proof. exact (fun h => normal_derivation_nostep _ h v). Qed.
End NoStep.

Definition normal_red_property (P : context -> term -> term -> Type) j : Type :=
  match j with nj_red Γ t u => P Γ t u | _ => unit end.

Section Unique.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  (hTest : IrrelevantCaseTestConsistent Σ).

Lemma normal_derivation_red_unique j (h : normal_derivation Σ j) :
  normal_red_property (fun Γ t u => forall v,
    whnf Σ Γ u -> whred Σ Γ t v -> whnf Σ Γ v -> u = v) j.
Proof.
  induction h; cbn [normal_red_property] in *; try exact tt;
    intros w hu r hw; unfold whred in r.
  - depelim r; [reflexivity|].
    exfalso. exact (deep_whnf_nostep hTest hu r1).
  - depelim r.
    + exfalso. exact (deep_whnf_nostep hTest hw h1).
    + pose proof (deep_whred1_det h1 r1) as e. subst.
      exact (IHh2 _ hu r2 hw).
Qed.

(** The common source need not be typed. The two weak-head derivations can
    use different sorting and typing data in their nested deep tests. *)
Theorem deep_whnf_unique {Γ t u v} :
  whred Σ Γ t u -> whnf Σ Γ u -> whred Σ Γ t v -> whnf Σ Γ v -> u = v.
Proof. exact (fun h => normal_derivation_red_unique _ h v). Qed.
End Unique.
