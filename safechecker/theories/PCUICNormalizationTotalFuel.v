(* Distributed under the terms of the MIT license. *)
(** * Fuel with explicit sort validity *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst
  PCUICGlobalEnv PCUICCases PCUICWfUniverses PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalFormEquality.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormalDeterminism PCUICNormalComplete.
From MetaRocq.SafeChecker Require Import PCUICNormalization PCUICNormalizationProperties
  PCUICNormalizationCompleteness PCUICNormalizationFuel PCUICNormalizationHeadFuel
  PCUICNormalizationTypeFuel PCUICNormalizationTermFuel PCUICNormalizationNeutralFuel
  PCUICNormalizationHeadProperties PCUICSafeConversionView TemplateAnnotationSearch.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Validity.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}.

(** Validity of the sorts requested by the evaluator, throughout a
    computational certificate. Besides the certificate's own sort, these
    include stored declaration sorts, inferred sorts at neutral types, and
    predicate sorts used by branches. *)
Definition certificate_sort_validity j (cert : normal_derivation Σ j) : Prop.
Proof.
  induction cert.
  all: first [
    match goal with
    | cert1 : normal_derivation _ (nj_whne _ (tRel _)),
      cert2 : normal_derivation _ (nj_type _ (lift0 _ (decl_type ?decl)) _ _),
      IHcert1 : Prop, IHcert2 : Prop |- _ =>
      exact (wf_sort Σ decl.(decl_sort) /\ IHcert1 /\ IHcert2)
    end |
    match goal with
    | cert1 : normal_derivation _ (nj_whne _ (tProj _ ?u _ _ _)),
      idecl : one_inductive_body,
      IHcert1 : Prop, IHcert2 : Prop, IHcert3 : Prop,
      IHcert4 : Prop, IHcert5 : Prop, IHcert6 : Prop, IHcert7 : Prop |- _ =>
      exact (wf_sort Σ (subst_instance_sort u idecl.(ind_sort)) /\ IHcert1 /\ IHcert2 /\ IHcert3 /\
        IHcert4 /\ IHcert5 /\ IHcert6 /\ IHcert7)
    end |
    match goal with
    | cert1 : normal_derivation _ (nj_whne _ (tCase _ ?p _ _)),
      idecl : one_inductive_body, IHcert1 : Prop, IHcert2 : Prop,
      IHcert3 : Prop, IHcert4 : Prop, IHcert5 : Prop, IHcert6 : Prop,
      IHcert7 : Prop, IHcert8 : Prop |- _ =>
      exact (wf_sort Σ (subst_instance_sort p.(puinst) idecl.(ind_sort)) /\ IHcert1 /\ IHcert2 /\
        IHcert3 /\ IHcert4 /\ IHcert5 /\ IHcert6 /\ IHcert7 /\ IHcert8)
    end |

    (tryif (let T := type of IHcert3 in idtac) then fail else idtac);
    match goal with
    | cert2 : normal_derivation _ (nj_neutral _ _ _ (tSort ?s') _),
      w : wf_sort _ _, IHcert1 : Prop, IHcert2 : Prop |- _ =>
      exact (wf_sort Σ s' /\ IHcert1 /\ IHcert2)
    end |
    (tryif (let T := type of IHcert5 in idtac) then fail else idtac);
    match goal with
    | cert4 : normal_derivation _ (nj_branches _ _ _ _ ?p _ _ _ _),
      IHcert1 : Prop, IHcert2 : Prop, IHcert3 : Prop, IHcert4 : Prop |- _ =>
      exact (wf_sort Σ p.(psort) /\ IHcert1 /\ IHcert2 /\ IHcert3 /\ IHcert4)
    end |
    match goal with
    | P1 : Prop, P2 : Prop, P3 : Prop, P4 : Prop, P5 : Prop, P6 : Prop, P7 : Prop, P8 : Prop |- _ =>
      exact (P1 /\ P2 /\ P3 /\ P4 /\ P5 /\ P6 /\ P7 /\ P8)
    | P1 : Prop, P2 : Prop, P3 : Prop, P4 : Prop, P5 : Prop, P6 : Prop, P7 : Prop |- _ =>
      exact (P1 /\ P2 /\ P3 /\ P4 /\ P5 /\ P6 /\ P7)
    | P1 : Prop, P2 : Prop, P3 : Prop, P4 : Prop, P5 : Prop, P6 : Prop |- _ =>
      exact (P1 /\ P2 /\ P3 /\ P4 /\ P5 /\ P6)
    | P1 : Prop, P2 : Prop, P3 : Prop, P4 : Prop, P5 : Prop |- _ =>
      exact (P1 /\ P2 /\ P3 /\ P4 /\ P5)
    | P1 : Prop, P2 : Prop, P3 : Prop, P4 : Prop |- _ =>
      exact (P1 /\ P2 /\ P3 /\ P4)
    | P1 : Prop, P2 : Prop, P3 : Prop |- _ => exact (P1 /\ P2 /\ P3)
    | P1 : Prop, P2 : Prop |- _ => exact (P1 /\ P2)
    | P1 : Prop |- _ => exact P1
    | |- _ => exact True
    end].
Defined.

Definition neutral_sort_wf_statement j : Prop :=
  match j with nj_neutral _ _ _ _ s => wf_sort Σ s | _ => True end.

(** A product's deep type certificate normalizes its codomain, whose sort is
    therefore well formed. A product does not reduce, so the certificate's
    weak-head representative is the product itself. *)
Lemma computational_product_codomain_sort_wf {Γ na sA sB A B n s} :
  normal_derivation Σ (nj_type Γ (tProd na sA sB A B) n s) -> wf_sort Σ sB.
Proof.
  intro h. depelim h. depelim h1.
  pose proof (PCUICDeepNormalDeterminism.red_from_value_former Γ (tProd na sA sB A B) _
    eq_refl h1_1) as same.
  subst A'. depelim h2.
  all: try match goal with h : normal_derivation _ (nj_type _ _ _ ?x) |- wf_sort _ ?x =>
    exact (computed_type_sort_wf _ h) end.
  (* a product is not neutral *)
  match goal with h : normal_derivation _ (nj_whne _ (tProd _ _ _ _ _)) |- _ =>
    exfalso; pose proof (PCUICDeepNormalDeterminism.whne_not_value_former _ _ h) as bad;
    discriminate bad end.
Qed.

Lemma computational_neutral_sort_wf j (cert : normal_derivation Σ j) :
  neutral_sort_wf_statement j.
Proof.
  induction cert; cbn [neutral_sort_wf_statement] in *; try exact I.
  - exact (computed_type_sort_wf _ cert2).
  - exact (computed_type_sort_wf _ cert2).
  - exact (computational_product_codomain_sort_wf cert3).
  - exact (computed_type_sort_wf _ cert6).
  - exact (computed_type_sort_wf _ cert4).
  - exact (computed_type_sort_wf _ cert5).
  - exact (computed_type_sort_wf _ cert3).
  - exact (computed_type_sort_wf _ cert4).
  - exact IHcert1.
Qed.
Lemma computational_normal_sort_wf j (cert : normal_derivation Σ j) :
  match j with
  | nj_normal _ _ _ _ _ s | nj_normal_whnf _ _ _ _ _ s => wf_sort Σ s
  | _ => True
  end.
Proof.
  destruct j; try exact I.
  - exact (computed_type_sort_wf _ (computational_normal_type_certificate _ cert)).
  - exact (computed_type_sort_wf _ (computational_normal_type_certificate _ cert)).
Qed.
End Validity.

Section ReductionFuel.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Lemma type_fuel_before_reduction Γ A B s (red : deep_red_type Σ Γ A B s) :
  query_fuel_bound wfΣ guards (task_head Γ A) ->
  query_fuel_bound wfΣ guards (task_type Γ B s) ->
  query_fuel_bound wfΣ guards (task_type Γ A s).
Proof.
  intros head body. depelim red.
  apply (type_fuel_from_head_bounds wfΣ guards Γ A B s red1 red2 head).
  exact (type_head_fuel_from_type_query wfΣ guards Γ B s red2 body).
Defined.
End ReductionFuel.

Section TotalFuel.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Definition total_fuel_statement j : Type :=
  match j with
  | nj_step Γ t u | nj_red Γ t u =>
      query_fuel_bound wfΣ guards (task_head Γ u) ->
      query_fuel_bound wfΣ guards (task_head Γ t)
  | nj_whne Γ t | nj_whnf Γ t | nj_red_type Γ t _ _ | nj_red_term Γ t _ _ _ =>
      query_fuel_bound wfΣ guards (task_head Γ t)
  | nj_type Γ A _ s | nj_type_whnf Γ A _ s =>
      forall requested, wf_sort Σ requested -> normal_sort_eqb Σ s requested = true ->
      query_fuel_bound wfΣ guards (task_type Γ A requested)
  | nj_normal Γ t _ A _ s | nj_normal_whnf Γ t _ A _ s =>
      forall requested, wf_sort Σ requested -> normal_sort_eqb Σ s requested = true ->
      {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t A requested <> None}
  | nj_neutral Γ t _ A s =>
      (query_fuel_bound wfΣ guards (task_head Γ t) *
      (query_fuel_bound wfΣ guards (task_type Γ A s) ->
      forall requested, wf_sort Σ requested -> normal_sort_eqb Σ s requested = true ->
      query_fuel_bound wfΣ guards (task_neutral Γ t requested)))%type
  | nj_args Γ args Δ _ => query_fuel_bound wfΣ guards (task_args Γ args Δ)
  | nj_context Γ Δ _ => query_fuel_bound wfΣ guards (task_context Γ Δ)
  | nj_mfix Γ Ξ ds _ => query_fuel_bound wfΣ guards (task_mfix Γ Ξ ds)
  | nj_branches Γ ci md id p k ctors brs _ =>
      query_fuel_bound wfΣ guards (task_branches Γ ci md id p k ctors brs)
  | nj_spine Γ h T args _ _ => forall hint,
      query_fuel_bound wfΣ guards (task_spine Γ h T args hint)
  end.

Local Ltac sort_valid := first [assumption |
  match goal with
  | c : normal_derivation _ _ |- _ =>
    first [exact (computed_type_sort_wf _ c) |
      exact (computational_normal_sort_wf _ c) |
      exact (computational_neutral_sort_wf _ c)]
  end].
Local Ltac type_leaf :=
  match goal with IH : forall requested, wf_sort _ requested -> _ ->
    query_fuel_bound _ _ (task_type ?G ?A requested) |- query_fuel_bound _ _ (task_type ?G ?A ?s) =>
    apply (IH s); [sort_valid|apply normal_sort_eqb_refl]
  end.
Local Ltac promote_bound fuel success :=
  lazymatch type of success with
  | run_normalization ?env ?gs ?old ?q = Some ?result =>
    let later := fresh "later" in
    assert (later : run_normalization env gs fuel q = Some result)
      by (exact (run_normalization_extends wfΣ gs old fuel
        ltac:(unfold fuel; lia) q result success));
    clear success; rename later into success
  end.

(** All evaluator tasks share this certificate induction. Recursive type,
    head, term, neutral, and structural calls use child induction hypotheses;
    none requires a global fuel bound for another class of tasks. A neutral
    task takes a bound for its result type, which its caller supplies. *)
Lemma computational_total_fuel j (cert : normal_derivation Σ j) :
  certificate_sort_validity _ cert -> total_fuel_statement j.
Proof.
  induction cert; intro validity;
    cbv beta iota zeta delta [certificate_sort_validity normal_derivation_rect] in validity;
    repeat match goal with h : _ /\ _ |- _ => destruct h end;
    repeat match goal with
    | IH : certificate_sort_validity _ ?c -> _ |- _ =>
      let V := fresh "childValidity" in
      assert (V : certificate_sort_validity _ c) by assumption;
      specialize (IH V); clear V;
      repeat multimatch goal with h : ?P |- _ =>
        unify P (certificate_sort_validity _ c); clear h
      end
    end;
    try (lazymatch type of validity with wf_sort _ _ => fail | _ => clear validity end);
    repeat match goal with h : certificate_sort_validity _ _ |- _ => clear h end;
    cbn [total_fuel_statement] in *.
  - intro bound. apply (beta_head_fuel wfΣ guards). exact bound.
  - intro bound. apply (zeta_head_fuel wfΣ guards). exact bound.
  - destruct (nth_error Γ i) as [decl|] eqn:lookup; [|discriminate e].
    cbn in e. injection e as defined.
    exact (rel_definition_head_fuel wfΣ guards Γ i decl body lookup defined).
  - exact (delta_head_fuel wfΣ guards Γ c u decl body d e).
  - exact (iota_head_fuel wfΣ guards Γ ci k u args p brs br mdecl idecl d e e0 e1 e2).
  - exact (iota_irrelevant_head_fuel wfΣ guards Γ ci p c brs d nl nr cert1 cert2 e
      (IHcert1 _ (computed_type_sort_wf _ cert1) (normal_sort_eqb_refl Σ _))
      (IHcert2 _ (computed_type_sort_wf _ cert2) (normal_sort_eqb_refl Σ _))).
  - exact (cofix_projection_head_fuel wfΣ guards Γ p u pars s mfix idx args narg fn e).
  - exact (constructor_projection_head_fuel wfΣ guards Γ p u pars s u' args arg e e0).
  - exact (fix_contraction_head_fuel wfΣ guards Γ mfix idx args narg fn a e e0 e1 e2).
  - exact (fix_argument_congruence_head_fuel wfΣ guards Γ mfix idx pre a suffix a' narg fn
      e e0 e1 (dn_red_step Σ Γ a.(aa_arg) a' a' cert (dn_red_refl Σ Γ a')) IHcert).
  - exact (application_congruence_head_fuel wfΣ guards Γ na sA sB A B f f' a
      (dn_red_step Σ Γ f f' f' cert (dn_red_refl Σ Γ f')) IHcert).
  - exact (case_congruence_head_fuel wfΣ guards Γ ci p c c' brs mdecl idecl d e
      (dn_red_step Σ Γ c c' c' cert (dn_red_refl Σ Γ c')) IHcert).
  - exact (projection_congruence_head_fuel wfΣ guards Γ p u pars s c c'
      (dn_red_step Σ Γ c c' c' cert (dn_red_refl Σ Γ c')) IHcert).
  - exact (fun bound => bound).
  - intro bound. exact (IHcert1 (IHcert2 bound)).
  - destruct (nth_error Γ i) as [decl|] eqn:lookup; [|discriminate e].
    cbn in e. injection e as assumption.
    exact (rel_head_fuel wfΣ guards Γ i decl lookup assumption).
  - exact (opaque_head_fuel wfΣ guards Γ c u decl d e).
  - exact (neutral_application_head_fuel wfΣ guards Γ na sA sB A B f a cert e IHcert).
  - exact (neutral_case_head_fuel wfΣ guards Γ ci p c brs mdecl idecl d e cert IHcert).
  - exact (neutral_irrelevant_case_head_fuel wfΣ guards Γ ci p c brs d nl nr cert1 cert2 e
      (IHcert1 _ (computed_type_sort_wf _ cert1) (normal_sort_eqb_refl Σ _))
      (IHcert2 _ (computed_type_sort_wf _ cert2) (normal_sort_eqb_refl Σ _))).
  - exact (empty_irrelevant_case_head_fuel wfΣ guards Γ ci p c brs mdecl idecl d e e0 e1).
  - exact (neutral_projection_head_fuel wfΣ guards Γ p u pars s c cert IHcert).
  - exact (undefined_fix_head_fuel wfΣ guards Γ mfix idx e).
  - exact (short_fix_head_fuel wfΣ guards Γ mfix idx args narg fn e e0).
  - exact (stuck_fix_head_fuel wfΣ guards Γ mfix idx args narg fn a e e0 cert IHcert).
  - exact (irrelevant_fix_head_fuel wfΣ guards Γ mfix idx args narg fn a e e0 e1).
  - exact IHcert.
  - apply (value_head_fuel wfΣ guards). reflexivity.
  - apply (value_head_fuel wfΣ guards). reflexivity.
  - apply (value_head_fuel wfΣ guards). reflexivity.
  - apply (value_head_fuel wfΣ guards). reflexivity.
  - apply (value_head_fuel wfΣ guards). reflexivity.
  - apply (value_head_fuel wfΣ guards). reflexivity.
  - apply (cofix_head_fuel wfΣ guards).
  - exact (IHcert1 IHcert2).
  - exact (IHcert1 IHcert2).
  - intros requested valid equal.
    exact (type_fuel_before_reduction wfΣ guards _ _ _ _
      (computational_red_type_at_sort _ _ _ _ cert1 requested)
      IHcert1 (IHcert2 requested valid equal)).
  - intros requested valid equal.
    eapply type_fuel_from_head_bounds; [apply dn_red_refl|apply dn_whnf_sort| |].
    + apply value_head_fuel. reflexivity.
    + apply type_head_sort_fuel; [exact w|exact valid|].
      eapply normal_sort_eqb_trans; [apply normal_sort_eqb_sym; exact equal|exact e].
  - intros requested valid equal.
    eapply type_fuel_from_head_bounds; [apply dn_red_refl|apply dn_whnf_prod| |].
    + apply value_head_fuel. reflexivity.
    + eapply type_head_product_fuel; [exact valid|exact e| |type_leaf|type_leaf].
      eapply normal_sort_eqb_trans; [apply normal_sort_eqb_sym; exact equal|exact e0].
  - intros requested valid equal.
    eapply type_fuel_from_head_bounds; [apply dn_red_refl|apply dn_whnf_ind| |].
    + apply value_head_fuel. reflexivity.
    + eapply type_head_inductive_fuel; [exact d|exact c|exact valid| |exact IHcert].
      eapply normal_sort_eqb_trans; [apply normal_sort_eqb_sym; exact equal|exact e].
  - intros requested valid equal.
    assert (inferredValid : wf_sort Σ s') by assumption.
    assert (neutralValid : wf_sort Σ S) by (exact (computational_neutral_sort_wf _ cert2)).
    assert (sourceBound : query_fuel_bound wfΣ guards (task_type Γ (tSort s') S)).
    { eapply type_fuel_from_head_bounds; [apply dn_red_refl|apply dn_whnf_sort| |].
      - apply value_head_fuel. reflexivity.
      - exact (type_head_sort_fuel wfΣ guards Γ s' S inferredValid neutralValid e). }
    eapply type_fuel_from_head_bounds; [apply dn_red_refl|apply dn_whnf_ne; exact cert1|exact IHcert1|].
    eapply type_head_neutral_fuel; [exact cert2|exact valid| |].
    + eapply normal_sort_eqb_trans; [apply normal_sort_eqb_sym; exact equal|exact e0].
    + apply (IHcert2.2 sourceBound (Sort.super requested) (wf_sort_super valid)).
      eapply normal_sort_eqb_trans; [exact e|].
      apply normal_sort_eqb_spec, compare_sort_super', normal_sort_eqb_spec.
      eapply normal_sort_eqb_trans; [apply normal_sort_eqb_sym; exact e0|exact equal].
  - intros requested requestedValid requestedSort.
    pose proof (IHcert3 requested requestedValid requestedSort) as endpoint.
    destruct (normalize_with_fuel_bound wfΣ guards _ _ _ _ endpoint)
      as [fuel [nTy [hTy [nTerm [hTerm [typeSuccess termSuccess]]]]]].
    eapply reduction_entry_fuel;
      [exact (computational_red_type_at_sort _ _ _ _ cert1 requested)|
       exact (computational_red_term_at_sort _ _ _ _ _ cert2 requested)| |exact IHcert2|exact endpoint].
    eapply type_fuel_before_reduction;
      [exact (computational_red_type_at_sort _ _ _ _ cert1 requested)|exact IHcert1|].
    exists fuel, (existT _ nTy hTy). exact typeSuccess.
  - intros requested requestedValid requestedSort.
    pose proof (PCUICNormalComplete.normal_sort_eqb_prop_l requestedSort) as same.
    subst requested.
    destruct (IHcert _ (computed_type_sort_wf _ cert) (normal_sort_eqb_refl Σ _))
      as [fuel [result success]].
    apply (normalization_termination_proof wfΣ guards Γ t A).
    exists fuel. rw success. discriminate.
  - intros requested requestedValid requestedSort.
    eapply (sort_type_entry_fuel wfΣ guards Γ (tSort s) (tSort s) (tSort S) S requested).
    + apply dn_red_type; [apply dn_red_refl|apply dn_whnf_sort].
    + apply dn_red_refl.
    + apply dn_whnf_sort.
    + reflexivity.
    + exact (IHcert requested requestedValid requestedSort).
    + apply value_head_fuel. reflexivity.
    + exact (type_head_sort_fuel wfΣ guards Γ s S w
        (computational_sort_type_wf Γ S U cert) e).
  - intros requested requestedValid requestedSort.
    eapply (sort_type_entry_fuel wfΣ guards Γ (tProd na sA sB A B) (tProd na sA sB A B)
      (tSort S) S requested).
    + apply dn_red_type; [apply dn_red_refl|apply dn_whnf_sort].
    + apply dn_red_refl.
    + apply dn_whnf_prod.
    + reflexivity.
    + exact (IHcert1 requested requestedValid requestedSort).
    + apply value_head_fuel. reflexivity.
    + eapply type_head_product_fuel;
        [exact (computational_sort_type_wf Γ S U cert1)|exact e|exact e0|type_leaf|type_leaf].
  - intros requested requestedValid requestedSort.
    eapply function_entry_fuel_from_body.
    + apply dn_red_type; [apply dn_red_refl|apply dn_whnf_prod].
    + apply dn_red_refl.
    + exact cert1.
    + eapply type_fuel_from_head_bounds; [apply dn_red_refl|apply dn_whnf_prod| |].
      * apply value_head_fuel. reflexivity.
      * eapply type_head_product_fuel; [exact requestedValid|exact e| |type_leaf|type_leaf].
        eapply normal_sort_eqb_trans; [apply normal_sort_eqb_sym; exact requestedSort|exact e0].
    + exact IHcert1.
    + exact (IHcert4 sB (computed_type_sort_wf _ cert3) (normal_sort_eqb_refl Σ sB)).
  - intros requested requestedValid requestedSort.
    eapply (sort_type_entry_fuel wfΣ guards Γ (tInd i u args) (tInd i u args) (tSort S) S requested).
    + apply dn_red_type; [apply dn_red_refl|apply dn_whnf_sort].
    + apply dn_red_refl.
    + apply dn_whnf_ind.
    + reflexivity.
    + exact (IHcert1 requested requestedValid requestedSort).
    + apply value_head_fuel. reflexivity.
    + eapply type_head_inductive_fuel;
        [exact d|exact c|exact (computational_sort_type_wf Γ S U cert1)|exact e|].
      exact IHcert2.
  - intros requested requestedValid requestedSort.
    pose proof (IHcert1 requested requestedValid requestedSort) as typeBound.
    pose proof (computational_type_whnf_from_query wfΣ guards _ _ _ _ cert1 requested requestedSort typeBound)
      as requestedType.
    eapply (constructor_entry_fuel wfΣ guards Γ (tConstruct i k u args)
      (tInd i v params) i k u args mdecl idecl cdecl v params nI requested
      (dn_red_type Σ Γ (tInd i v params) (tInd i v params) requested
        (dn_red_refl Σ Γ _) (dn_whnf_ind Σ Γ i v params)) requestedType nT sT cert3).
    + exact d.
    + exact c.
    + exact e.
    + exact e0.
    + apply dn_red_refl.
    + exact typeBound.
    + apply value_head_fuel. reflexivity.
    + exact IHcert2.
    + apply (IHcert3 requested requestedValid).
      eapply normal_sort_eqb_trans; [apply normal_sort_eqb_sym; exact e1|exact requestedSort].
  - intros requested requestedValid requestedSort.
    pose proof (IHcert2 requested requestedValid requestedSort) as typeBound.
    pose proof (computational_type_whnf_from_query wfΣ guards _ _ _ _ cert2 requested requestedSort typeBound)
      as requestedType.
    eapply (record_entry_fuel wfΣ guards Γ t t (tInd ind u params)
      ind u params mdecl idecl cdecl nI requested
      (dn_red_type Σ Γ (tInd ind u params) (tInd ind u params) requested
        (dn_red_refl Σ Γ _) (dn_whnf_ind Σ Γ ind u params)) requestedType).
    + exact d.
    + exact e.
    + apply dn_red_refl.
    + exact cert1.
    + exact typeBound.
    + exact IHcert1.
    + exact IHcert3.
  - intros requested requestedValid requestedSort.
    pose proof (IHcert1 requested requestedValid requestedSort) as typeBound.
    pose proof (computational_type_whnf_from_query wfΣ guards _ _ _ _ cert1 requested requestedSort typeBound)
      as requestedType.
    eapply (cofix_entry_fuel wfΣ guards Γ (mkApps (tCoFix mfix idx) args)
      (tInd i u params) mfix idx decl args i u params mdecl idecl nI requested
      (dn_red_type Σ Γ (tInd i u params) (tInd i u params) requested
        (dn_red_refl Σ Γ _) (dn_whnf_ind Σ Γ i u params)) requestedType
      nargs T nT sT cert3 cert4).
    + exact d.
    + exact e0.
    + exact e.
    + exact c.
    + exact i0.
    + exact e1.
    + apply dn_red_refl.
    + exact typeBound.
    + apply cofix_head_fuel.
    + exact IHcert2.
    + exact (IHcert3 requested).
    + apply (IHcert4 requested requestedValid).
      eapply normal_sort_eqb_trans; [apply normal_sort_eqb_sym; exact e2|exact requestedSort].
  - intros requested requestedValid requestedSort.
    pose proof (IHcert1 requested requestedValid requestedSort) as typeBound.
    pose proof (computational_type_whnf_from_query wfΣ guards _ _ _ _ cert1 requested requestedSort typeBound)
      as requestedType.
    destruct requested as [| |level].
    { destruct typeBound as [fuel [result success]].
      apply (normalization_termination_proof wfΣ guards Γ t A).
      exists fuel. rw success. discriminate. }
    all: eapply (computational_neutral_entry_fuel wfΣ guards Γ t t A A nA _
      (dn_red_type Σ Γ A A _ (dn_red_refl Σ Γ _) (computed_type_head_whnf _ cert1))
      requestedType n A' s' nA' cert2 cert3);
      [reflexivity|apply dn_red_refl|
       eapply normal_sort_eqb_trans; [apply normal_sort_eqb_sym; exact requestedSort|exact e]|
       exact e1|exact y|exact e0|exact typeBound|
       exact IHcert2.1|
       apply (IHcert2.2 (IHcert3 _ (computed_type_sort_wf _ cert3) (normal_sort_eqb_refl Σ _)) _ requestedValid);
         eapply normal_sort_eqb_trans; [apply normal_sort_eqb_sym; exact e|exact requestedSort]].
  - split; [exact IHcert1|]. intros resultBound requested requestedValid requestedSort.
    assert (assumption : decl.(decl_body) = None).
    { destruct decl.(decl_body) as [body|] eqn:bodyEq; [|reflexivity].
      exfalso. eapply (PCUICDeepNormalDeterminism.deep_whnf_nostep wfΣ
        (dn_whnf_ne Σ Γ (tRel i) cert1)).
      apply dn_rel. rw e. cbn. exact (f_equal Some bodyEq). }
    apply (neutral_rel_fuel_from_type wfΣ guards Γ i decl requested e assumption).
    exact (IHcert2 decl.(decl_sort) ltac:(sort_valid) e0).
  - split; [exact IHcert1|]. intros resultBound requested requestedValid requestedSort.
    assert (opaque : decl.(cst_body) = None).
    { destruct decl.(cst_body) as [body|] eqn:bodyEq; [|reflexivity].
      exfalso. eapply (PCUICDeepNormalDeterminism.deep_whnf_nostep wfΣ
        (dn_whnf_ne Σ Γ (tConst c u) cert1)).
      exact (dn_delta Σ Γ c decl body u d bodyEq). }
    apply (neutral_const_fuel_from_type wfΣ guards Γ c u decl requested d opaque c0).
    exact (IHcert2 requested requestedValid requestedSort).
  - split; [exact IHcert1|]. intros resultBound requested requestedValid requestedSort.
    eapply (computational_neutral_application_fuel wfΣ guards Γ na sA sB A B f a requested
      nf na' sA' sB' A' B' S nTf nA nB cert1 cert2 cert3 cert4 cert5); try solve [lazymatch goal with
      | |- query_fuel_bound _ _ _ => fail
      | _ => eassumption end].
    + exact IHcert1.
    + exact (IHcert2.2 (IHcert3 _ (computed_type_sort_wf _ cert3) (normal_sort_eqb_refl Σ _)) (Sort.sort_of_product sA sB)
        (wf_sort_product (computed_type_sort_wf _ cert4) (computed_type_sort_wf _ cert5)) e1).
    + exact (IHcert6 sA (computational_normal_sort_wf _ cert6) (normal_sort_eqb_refl Σ _)).
    + exact (IHcert5 _ (computed_type_sort_wf _ cert5) (normal_sort_eqb_refl Σ _)).
    + exact (IHcert7 sA' (computational_normal_sort_wf _ cert7) (normal_sort_eqb_refl Σ _)).
    + exact (resultBound).
  - split; [exact IHcert1|]. intros resultBound requested requestedValid requestedSort.
    pose proof (computational_inductive_sort wfΣ Γ p.(proj_ind) u params
      mdecl idecl nI sr cert2 (proj1 d)) as storedSort.
    eapply (computational_neutral_projection_fuel wfΣ guards Γ p u params s c mdecl idecl cdecl pdecl
      requested nI sr nc u' args src nTc cert1 cert2 cert4 cert5); try solve [lazymatch goal with
      | |- query_fuel_bound _ _ _ => fail
      | _ => eassumption end].
    + exact IHcert1.
    + exact (IHcert2 (subst_instance_sort u idecl.(ind_sort)) ltac:(sort_valid) storedSort).
    + exact IHcert3.
    + apply (IHcert4.2 (IHcert5 _ (computed_type_sort_wf _ cert5) (normal_sort_eqb_refl Σ _)) (subst_instance_sort u idecl.(ind_sort)) ltac:(sort_valid)). eapply normal_sort_eqb_trans; eassumption.
    + exact (IHcert6 _ (computed_type_sort_wf _ cert6) (normal_sort_eqb_refl Σ _)).
    + exact (IHcert7 _ (computed_type_sort_wf _ cert7) (normal_sort_eqb_refl Σ _)).
  - split; [exact IHcert1|]. intros resultBound requested requestedValid requestedSort.
    pose proof (ncc_sort _ _ _ _ _ _ n) as sortEq. subst ps.
    pose (stored := lift_computed_type Γ _ nI sI cert6).
    pose proof (computational_inductive_sort wfΣ Γ ci.(ci_ind) p.(puinst)
      (p.(pparams) ++ p.(pindices)) mdecl idecl nI sI stored d) as storedSort.
    eapply (computational_neutral_relevant_case_fuel wfΣ guards Γ ci p c brs mdecl idecl requested
      nI sI nc Tc si nTc cert1 stored cert7 cert8); try solve [lazymatch goal with
      | |- query_fuel_bound _ _ _ => fail
      | _ => eassumption end].
    + exact IHcert1.
    + exact IHcert2.
    + exact IHcert3.
    + exact (IHcert4 _ (computed_type_sort_wf _ cert4) (normal_sort_eqb_refl Σ _)).
    + exact IHcert5.
    + apply type_head_fuel_from_type_query; [apply dn_whnf_ind|].
      exact (IHcert6 (subst_instance_sort p.(puinst) idecl.(ind_sort)) ltac:(sort_valid) storedSort).
    + apply (IHcert7.2 (IHcert8 _ (computed_type_sort_wf _ cert8) (normal_sort_eqb_refl Σ _)) (subst_instance_sort p.(puinst) idecl.(ind_sort)) ltac:(sort_valid)). eapply normal_sort_eqb_trans; eassumption.
    + exact (resultBound).
  - split.
    { exact (neutral_irrelevant_case_head_fuel wfΣ guards Γ ci p c brs d nl nr cert1 cert2 e
        (IHcert1 _ (computed_type_sort_wf _ cert1) (normal_sort_eqb_refl Σ _))
        (IHcert2 _ (computed_type_sort_wf _ cert2) (normal_sort_eqb_refl Σ _))). }
    intros resultBound requested requestedValid requestedSort.
    pose proof (ncc_sort _ _ _ _ _ _ n) as sortEq. subst ps.
    destruct (normalize_with_fuel_bound wfΣ guards _ _ _ _
      (IHcert7 _ ltac:(sort_valid) (normal_sort_eqb_refl Σ _)))
      as [storedFuel [mI [hI [nf [hn [storedSuccess termSuccess]]]]]].
    eapply (computational_neutral_irrelevant_case_fuel wfΣ guards Γ ci p c brs requested d nl nr cert1 cert2 e).
    + exact (IHcert1 _ (computed_type_sort_wf _ cert1) (normal_sort_eqb_refl Σ _)).
    + exact (IHcert2 _ (computed_type_sort_wf _ cert2) (normal_sort_eqb_refl Σ _)).
    + exact IHcert3.
    + exact IHcert4.
    + exact (IHcert5 _ (computed_type_sort_wf _ cert5) (normal_sort_eqb_refl Σ _)).
    + rw -d.(ic_one_constructor) -d.(ic_one_branch) in cert6, IHcert6.
      exact IHcert6.
    + exists storedFuel, (existT _ mI hI). exact storedSuccess.
    + exact (resultBound).
  - split.
    { exact (empty_irrelevant_case_head_fuel wfΣ guards Γ ci p c [] mdecl idecl d e0 e eq_refl). }
    intros resultBound requested requestedValid requestedSort.
    pose proof (ncc_sort _ _ _ _ _ _ n) as sortEq. subst ps.
    destruct (normalize_with_fuel_bound wfΣ guards _ _ _ _
      (IHcert4 _ ltac:(sort_valid) (normal_sort_eqb_refl Σ _)))
      as [storedFuel [mI [hI [nf [hn [storedSuccess termSuccess]]]]]].
    eapply (computational_neutral_empty_case_fuel wfΣ guards Γ ci p c mdecl idecl requested d e e0 n).
    + exact IHcert1.
    + exact IHcert2.
    + exact (IHcert3 _ (computed_type_sort_wf _ cert3) (normal_sort_eqb_refl Σ _)).
    + exists storedFuel, (existT _ mI hI). exact storedSuccess.
    + exact (resultBound).
  - split; [exact IHcert1|]. intros resultBound requested requestedValid requestedSort.
    eapply (computational_neutral_fix_fuel wfΣ guards Γ mfix idx decl args requested nargs A
      cert1 cert3 e f i).
    + exact IHcert1.
    + exact IHcert2.
    + exact (IHcert3 requested).
    + exact (IHcert4 requested requestedValid requestedSort).
  - split; [exact IHcert1.1|]. intros resultBound requested requestedValid requestedSort.
    exact (IHcert1.2 (type_fuel_before_reduction wfΣ guards _ _ _ _ cert2 IHcert2 resultBound)
      requested requestedValid requestedSort).
  - intro hint. exists 1, (existT _ nfNil (existT _ T (dn_spine_nil Σ Γ h T))).
    reflexivity.
  - intro hint.
    destruct (IHcert1 (Sort.sort_of_product a.(aa_sdom) a.(aa_scod))
      (wf_sort_product (computed_type_sort_wf _ cert2) (computed_type_sort_wf _ cert3)) e)
      as [incomingFuel [[mT hmT] incoming]].
    destruct (normalize_with_fuel_bound wfΣ guards _ _ _ _
      (IHcert4 a.(aa_sdom) (computed_type_sort_wf _ cert2) (normal_sort_eqb_refl Σ _)))
      as [argumentFuel [mA [hmA [marg [hmarg [domain argument]]]]]].
    destruct (IHcert3 _ (computed_type_sort_wf _ cert3) (normal_sort_eqb_refl Σ _))
      as [codomainFuel [[mB hmB] codomain]].
    (* the incoming type's weak-head form, at whose domain the argument is
       normalized again and at whose codomain the spine continues *)
    destruct IHcert5 as [headFuel [head headSuccess]].
    pose proof cert5 as exposure. depelim exposure.
    match goal with
    | r : normal_derivation _ (nj_red _ T _), w : normal_derivation _ (nj_whnf _ _) |- _ =>
      pose proof (PCUICDeepNormalDeterminism.deep_red_whnf_unique wfΣ
        head.(head_reduction) head.(head_normal) r w) as headShape
    end.
    destruct (normalize_with_fuel_bound wfΣ guards _ _ _ _
      (IHcert7 sA' (computed_type_sort_wf _ cert6) (normal_sort_eqb_refl Σ _)))
      as [readFuel [mA' [hmA' [marg' [hmarg' [domain' argument']]]]]].
    destruct (IHcert8 hint) as [tailFuel [[margs [U htail]] tail]].
    pose (fuel := (incomingFuel + argumentFuel + codomainFuel + headFuel + readFuel
      + tailFuel)%nat).
    promote_bound fuel incoming. promote_bound fuel domain.
    promote_bound fuel argument. promote_bound fuel codomain.
    promote_bound fuel headSuccess. promote_bound fuel domain'.
    promote_bound fuel argument'. promote_bound fuel tail.
    assert (equal : normal_form_eqb Σ mT
      (nfProd a.(aa_name).(binder_relevance) a.(aa_sdom) a.(aa_scod) mA mB) = true).
    { destruct (PCUICDeepNormalDeterminism.deep_type_unique wfΣ cert1 hmT)
        as [incomingEq incomingSort].
      destruct (PCUICDeepNormalDeterminism.deep_type_unique wfΣ cert2 hmA)
        as [domainEq domainSort].
      destruct (PCUICDeepNormalDeterminism.deep_type_unique wfΣ cert3 hmB)
        as [codomainEq codomainSort].
      eapply normal_form_eqb_trans; [apply normal_form_eqb_sym; exact incomingEq|].
      eapply normal_form_eqb_trans; [exact e1|].
      cbn [normal_form_eqb].
      rw eqb_refl !normal_sort_eqb_refl domainEq codomainEq. reflexivity. }
    apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
    change (normalize_spine (run_normalization (sq wfΣ) guards fuel) Γ h T (a :: args) hint <> None).
    unfold normalize_spine.
    destruct (Classes.eq_dec (relevance_of_sort a.(aa_sdom)) a.(aa_name).(binder_relevance))
      as [valid|invalid]; [|contradiction].
    rw incoming domain codomain.
    apply verified_not_none; [exact equal|].
    intro witness. rw argument headSuccess.
    destruct head as [W reduction normal source]. cbn in headShape. subst W.
    cbn beta iota. rw domain' argument' tail. discriminate.
  - exists 1, (existT _ nfNil (dn_args_nil Σ Γ)). reflexivity.
  - destruct (normalize_with_fuel_bound wfΣ guards _ _ _ _
      (IHcert2 _ ltac:(sort_valid) (normal_sort_eqb_refl Σ _)))
      as [entryFuel [mA [hmA [ma [hma [domain argument]]]]]].
    destruct IHcert3 as [tailFuel [[margs htail] tail]].
    pose (fuel := (entryFuel + tailFuel)%nat).
    promote_bound fuel domain. promote_bound fuel argument. promote_bound fuel tail.
    apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
    change (normalize_arguments (run_normalization (sq wfΣ) guards fuel)
      Γ (a :: args) (vass na s A :: Δ) <> None).
    cbn [normalize_arguments vass].
    destruct (Classes.eq_dec (relevance_of_sort s) na.(binder_relevance))
      as [valid|invalid]; [|contradiction].
    rw domain argument tail. discriminate.
  - destruct IHcert as [fuel [[margs htail] tail]].
    apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
    change (normalize_arguments (run_normalization (sq wfΣ) guards fuel)
      Γ args (vdef na s b A :: Δ) <> None).
    cbn [normalize_arguments vdef].
    destruct (Classes.eq_dec (relevance_of_sort s) na.(binder_relevance))
      as [valid|invalid]; [|contradiction].
    rw tail. discriminate.
  - exists 1, (existT _ nfNil (dn_context_nil Σ Γ)). reflexivity.
  - destruct (IHcert2 _ (computed_type_sort_wf _ cert2) (normal_sort_eqb_refl Σ _))
      as [entryFuel [[mA hmA] domain]].
    destruct IHcert1 as [tailFuel [[mctx htail] tail]].
    pose (fuel := (entryFuel + tailFuel)%nat).
    promote_bound fuel domain. promote_bound fuel tail.
    apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
    change (normalize_context (run_normalization (sq wfΣ) guards fuel)
      Γ (vass na s A :: Δ) <> None).
    cbn [normalize_context vass].
    destruct (Classes.eq_dec (relevance_of_sort s) na.(binder_relevance))
      as [valid|invalid]; [|contradiction].
    rw tail domain. discriminate.
  - destruct (normalize_with_fuel_bound wfΣ guards _ _ _ _
      (IHcert3 _ ltac:(sort_valid) (normal_sort_eqb_refl Σ _)))
      as [entryFuel [mA [hmA [mb [hmb [domain body]]]]]].
    destruct IHcert1 as [tailFuel [[mctx htail] tail]].
    pose (fuel := (entryFuel + tailFuel)%nat).
    promote_bound fuel domain. promote_bound fuel body. promote_bound fuel tail.
    apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
    change (normalize_context (run_normalization (sq wfΣ) guards fuel)
      Γ (vdef na s b A :: Δ) <> None).
    cbn [normalize_context vdef].
    destruct (Classes.eq_dec (relevance_of_sort s) na.(binder_relevance))
      as [valid|invalid]; [|contradiction].
    rw tail domain body. discriminate.
  - exists 1, (existT _ nfNil (dn_branches_nil Σ Γ ci mdecl idecl p k)). reflexivity.
  - destruct (normalize_with_fuel_bound wfΣ guards _ _ _ _
      (IHcert3 p.(psort) ltac:(sort_valid) e))
      as [entryFuel [mA [hmA [mb [hmb [domain body]]]]]].
    destruct IHcert1 as [contextFuel [[mctx hctx] ctx]].
    destruct IHcert4 as [tailFuel [[mbrs htail] tail]].
    pose (fuel := (entryFuel + contextFuel + tailFuel)%nat).
    promote_bound fuel domain. promote_bound fuel body.
    promote_bound fuel ctx. promote_bound fuel tail.
    apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
    change (normalize_branches (run_normalization (sq wfΣ) guards fuel)
      Γ ci mdecl idecl p k (cdecl :: ctors) (br :: brs) <> None).
    unfold normalize_branches.
    destruct (context_names_dec br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl))
      as [valid|invalid]; [|contradiction].
    rw ctx domain body tail. discriminate.
  - exists 1, (existT _ nfNil (dn_mfix_nil Σ Γ Ξ)). reflexivity.
  - destruct (IHcert1 _ (computed_type_sort_wf _ cert1) (normal_sort_eqb_refl Σ _))
      as [typeFuel [[mty hmty] declaredType]].
    destruct (normalize_with_fuel_bound wfΣ guards _ _ _ _
      (IHcert2 _ ltac:(sort_valid) (normal_sort_eqb_refl Σ _)))
      as [bodyFuel [mlift [hmlift [mb [hmb [liftedType body]]]]]].
    destruct IHcert3 as [tailFuel [[mds htail] tail]].
    pose (fuel := (typeFuel + bodyFuel + tailFuel)%nat).
    promote_bound fuel declaredType. promote_bound fuel liftedType.
    promote_bound fuel body. promote_bound fuel tail.
    apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
    change (normalize_mfix (run_normalization (sq wfΣ) guards fuel) Γ Ξ (d :: ds) <> None).
    unfold normalize_mfix.
    match goal with
    | |- context [@Classes.eq_dec ?ty ?instance ?left ?right] =>
      destruct (@Classes.eq_dec ty instance left right) as [valid|invalid];
        [|contradiction]
    end.
    rw declaredType liftedType body tail. discriminate.
Defined.

Corollary computational_type_total_fuel Γ A nA s
    (cert : deep_type Σ Γ A nA s) :
  certificate_sort_validity _ cert ->
  query_fuel_bound wfΣ guards (task_type Γ A s).
Proof.
  intro valid.
  exact (computational_total_fuel _ cert valid s
    (computed_type_sort_wf _ cert) (normal_sort_eqb_refl Σ s)).
Defined.

Corollary computational_normal_total_fuel Γ t n A nA s
    (cert : deep_normal Σ Γ t n A nA s) :
  certificate_sort_validity _ cert ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t A s <> None}.
Proof.
  intro valid.
  exact (computational_total_fuel _ cert valid s
    (computational_normal_sort_wf _ cert) (normal_sort_eqb_refl Σ s)).
Defined.

Corollary computational_normal_total_fuel_at_sort Γ t n A nA s
    (cert : deep_normal Σ Γ t n A nA s) requested :
  certificate_sort_validity _ cert -> wf_sort Σ requested ->
  normal_sort_eqb Σ s requested = true ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t A requested <> None}.
Proof. intro valid. exact (computational_total_fuel _ cert valid requested). Defined.

End TotalFuel.
