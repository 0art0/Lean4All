(* Distributed under the terms of the MIT license. *)
(** Neutral comparison in the joint completeness induction. Certificate
    induction handles changes of assigned type; normal-form size handles
    recursive neutral children. Type and term children remain explicit. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICEquality
  PCUICCumulativitySpec PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalSound PCUICNormalComplete PCUICNormalInjectivity
  PCUICNormalRenaming PCUICNormalFormEquality PCUICNormalComparisonSteps.
From Stdlib Require Import ssreflect ssrbool Lia Arith.Wf_nat.
Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section NeutralInduction.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ).

Lemma type_comparison_below_mono {k l} :
  k <= l -> type_comparison_below Σ l -> type_comparison_below Σ k.
Proof.
  intros smaller complete n size Γ Δ A B m s s' R bridge left right converted.
  eapply complete; [lia|exact bridge|exact left|exact right|exact converted].
Qed.

Lemma term_comparison_below_mono {k l} :
  k <= l -> term_comparison_below Σ l -> term_comparison_below Σ k.
Proof.
  intros smaller complete n size Γ Δ t u A B m nA mA s s' T bridge left right converted.
  eapply complete; [lia|exact bridge|exact left|exact right|exact converted].
Qed.

Definition neutral_comparison_step_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral Γ t n A s =>
      forall bound,
        type_comparison_below Σ bound -> term_comparison_below Σ bound ->
        neutral_comparison_below Σ bound ->
        forall Δ u m B s', normal_ctx_bridge Σ Γ Δ ->
          declarative_neutral_agree Σ Γ t u -> deep_neutral Σ Δ u m B s' ->
          nf_size n <= bound -> normal_form_eqb Σ n m = true
  | _ => unit
  end.

(** A change of inferred type retains its term form and uses the certificate
    induction hypothesis at the same size. Other neutral nodes use their
    component comparison steps. *)
Theorem certified_neutral_comparison_step {j}
    (h : certified_derivation Σ j) : neutral_comparison_step_property j.
Proof.
  induction h; cbn [neutral_comparison_step_property] in *; try exact tt.
  - intros bound types terms neutrals Δ u m B s' bridge agreement right smaller.
    pose proof (declarative_neutral_rel_left agreement) as ->.
    rw (normal_derivation_neutral_rel_form _ right).
    apply normal_form_eqb_refl.
  - intros bound types terms neutrals Δ v m B s' bridge agreement right smaller.
    destruct (declarative_neutral_const_left agreement) as [u' [-> instances]].
    rw (normal_derivation_neutral_const_form _ right).
    cbn [normal_form_eqb]. rw eqb_refl.
    now apply normal_instance_eqb_spec.
  - intros bound types terms neutrals Δ u m B' s' bridge agreement right smaller.
    eapply (neutral_app_declarative_comparison_step wfΣ);
      try eassumption.
    eapply dn_neutral_app; eassumption.
  - intros bound types terms neutrals Δ v m B s' bridge agreement right smaller.
    eapply (neutral_proj_declarative_comparison_step wfΣ);
      try eassumption.
    eapply dn_neutral_proj; eassumption.
  - intros bound types terms neutrals Δ u m B s' bridge agreement right smaller.
    eapply (neutral_case_declarative_comparison_step wfΣ normalizes injective);
      try eassumption.
    eapply dn_neutral_case; eassumption.
  - intros bound types terms neutrals Δ u m B s' bridge agreement right smaller.
    eapply (neutral_case_declarative_comparison_step wfΣ normalizes injective);
      try eassumption.
    + exact (ic_declared d).
    + eapply dn_neutral_case_irrel; eassumption.
  - intros bound types terms neutrals Δ u m B s' bridge agreement right smaller.
    eapply (neutral_case_declarative_comparison_step wfΣ normalizes injective);
      try eassumption.
    eapply dn_neutral_case_empty; eassumption.
  - intros bound types terms neutrals Δ u m B s' bridge agreement right smaller.
    eapply (neutral_fix_declarative_comparison_step wfΣ);
      try eassumption.
    eapply dn_neutral_fix; eassumption.
  - exact IHh1.
Qed.

(** Recursive neutral comparison follows from type and term comparison at
    smaller sizes. No independent neutral comparison hypothesis is needed. *)
Theorem neutral_comparison_below_of_type_term bound :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  neutral_comparison_below Σ bound.
Proof.
  induction bound as [bound IH] using lt_wf_rect.
  intros types terms n smaller Γ Δ t u A B m s s' bridge left right agreement.
  pose proof (type_comparison_below_mono (k := nf_size n) (l := bound) ltac:(lia) types)
    as childTypes.
  pose proof (term_comparison_below_mono (k := nf_size n) (l := bound) ltac:(lia) terms)
    as childTerms.
  pose proof (IH (nf_size n) smaller childTypes childTerms) as childNeutrals.
  exact (certified_neutral_comparison_step left (nf_size n)
    childTypes childTerms childNeutrals Δ u m B s' bridge agreement right (Nat.le_refl _)).
Qed.

(** Neutral comparison at the next size is available before type and term
    comparison at that size, since its children are strictly smaller. *)
Theorem neutral_comparison_below_successor bound :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  neutral_comparison_below Σ (S bound).
Proof.
  intros types terms n smaller Γ Δ t u A B m s s' bridge left right agreement.
  exact (certified_neutral_comparison_step left bound types terms
    (neutral_comparison_below_of_type_term _ types terms)
    Δ u m B s' bridge agreement right ltac:(lia)).
Qed.

(** The type and term successor steps are the remaining proof obligations.
    At each size, neutrals are proved first, then types, then terms. *)
Theorem joint_comparison_induction
    (typeStep : forall bound,
      type_comparison_below Σ bound -> term_comparison_below Σ bound ->
      neutral_comparison_below Σ (S bound) -> type_comparison_below Σ (S bound))
    (termStep : forall bound,
      type_comparison_below Σ (S bound) -> term_comparison_below Σ bound ->
      neutral_comparison_below Σ (S bound) -> term_comparison_below Σ (S bound)) :
  forall bound, type_comparison_below Σ bound ×
    term_comparison_below Σ bound × neutral_comparison_below Σ bound.
Proof.
  intro bound. induction bound as [|bound [types [terms neutrals]]].
  - split; [intros n smaller; lia|].
    split; intros n smaller; lia.
  - pose proof (neutral_comparison_below_successor bound types terms) as nextNeutrals.
    pose proof (typeStep bound types terms nextNeutrals) as nextTypes.
    exact (nextTypes, (termStep bound nextTypes terms nextNeutrals, nextNeutrals)).
Qed.

Theorem neutral_declarative_comparison_from_children
    {Γ Δ t u n m A B s s'} :
  type_comparison_below Σ (nf_size n) -> term_comparison_below Σ (nf_size n) ->
  normal_ctx_bridge Σ Γ Δ -> declarative_neutral_agree Σ Γ t u ->
  deep_neutral Σ Γ t n A s -> deep_neutral Σ Δ u m B s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros types terms bridge agreement left right.
  exact (certified_neutral_comparison_step left (nf_size n) types terms
    (neutral_comparison_below_of_type_term _ types terms)
    Δ u m B s' bridge agreement right (Nat.le_refl _)).
Qed.

(** At a universe, declarative injectivity supplies source agreement. Only
    the type and term children remain for the joint induction to compare. *)
Theorem neutral_universe_comparison_from_children
    (heads : DeclarativeNeutralInjectivity Σ)
    {Γ x y r n m Tx Ty sx sy} :
  type_comparison_below Σ (nf_size n) -> term_comparison_below Σ (nf_size n) ->
  whne Σ Γ x -> whne Σ Γ y ->
  cumulSpec0 typing Σ Γ Conv x y (tSort r) ->
  deep_neutral Σ Γ x n Tx sx -> deep_neutral Σ Γ y m Ty sy ->
  normal_form_eqb Σ n m = true.
Proof.
  intros types terms neutral neutral' converted left right.
  pose proof (declarative_neutral_injectivity heads Γ x y (tSort r)
    (dpt_sort Σ Γ r) neutral neutral' converted) as agreement.
  eapply neutral_declarative_comparison_from_children;
    [exact types|exact terms| |exact agreement|exact left|exact right].
  exact (normal_ctx_bridge_refl (typing_wf_local (cumul_typing wfΣ _ _ _ _ _ converted).1)).
Qed.

(** Completing the two successor proofs discharges the public certified
    application contract through the joint induction. *)
Theorem joint_steps_certified_neutral_app
    (heads : DeclarativeNeutralInjectivity Σ)
    (typeStep : forall bound,
      type_comparison_below Σ bound -> term_comparison_below Σ bound ->
      neutral_comparison_below Σ (S bound) -> type_comparison_below Σ (S bound))
    (termStep : forall bound,
      type_comparison_below Σ (S bound) -> term_comparison_below Σ bound ->
      neutral_comparison_below Σ (S bound) -> term_comparison_below Σ (S bound)) :
  CertifiedNeutralAppComparison Σ.
Proof.
  intros Γ x y r n m Tx Ty sx sy app app' neutral neutral' converted
    left right relevant relevant'.
  destruct (joint_comparison_induction typeStep termStep (nf_size n))
    as [types [terms neutrals]].
  exact (neutral_universe_comparison_from_children heads types terms
    neutral neutral' converted left right).
Qed.

End NeutralInduction.
