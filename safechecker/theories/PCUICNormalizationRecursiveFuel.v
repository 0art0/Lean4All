(* Distributed under the terms of the MIT license. *)
(** * Joint fuel for terms, neutrals and structural tasks *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst
  PCUICGlobalEnv PCUICCases.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalFormEquality.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormalDeterminism PCUICNormalComplete.
From MetaRocq.SafeChecker Require Import PCUICNormalization PCUICNormalizationProperties
  PCUICNormalizationCompleteness PCUICNormalizationFuel PCUICNormalizationHeadFuel
  PCUICNormalizationTypeFuel PCUICNormalizationTermFuel PCUICNormalizationNeutralFuel
  PCUICNormalizationHeadProperties PCUICSafeConversionView TemplateAnnotationSearch.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section RecursiveFuel.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (type_bounds : forall Γ A nA s requested,
    deep_type Σ Γ A nA s -> normal_sort_eqb Σ s requested = true ->
    query_fuel_bound wfΣ guards (task_type Γ A requested)).

Definition recursive_fuel_statement j : Type :=
  match j with
  | nj_normal Γ t _ A _ s | nj_normal_whnf Γ t _ A _ s =>
      forall requested, normal_sort_eqb Σ s requested = true ->
      {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t A requested <> None}
  | nj_neutral Γ t _ A s => forall nA, deep_type Σ Γ A nA s -> forall requested,
      normal_sort_eqb Σ s requested = true ->
      query_fuel_bound wfΣ guards (task_neutral Γ t requested)
  | nj_args Γ args Δ _ => query_fuel_bound wfΣ guards (task_args Γ args Δ)
  | nj_context Γ Δ _ => query_fuel_bound wfΣ guards (task_context Γ Δ)
  | nj_mfix Γ Ξ ds _ => query_fuel_bound wfΣ guards (task_mfix Γ Ξ ds)
  | nj_branches Γ ci md id p k ctors brs _ =>
      query_fuel_bound wfΣ guards (task_branches Γ ci md id p k ctors brs)
  | nj_spine Γ h T args _ _ => forall hint,
      query_fuel_bound wfΣ guards (task_spine Γ h T args hint)
  | _ => unit
  end.

Local Ltac type_leaf :=
  eapply type_bounds; [eassumption|apply normal_sort_eqb_refl].
Local Ltac head_leaf cert :=
  exact (computational_head_fuel_from_type_calls wfΣ guards
    (fun Γ A n s h => type_bounds Γ A n s s h (normal_sort_eqb_refl Σ s)) _ cert).
Local Ltac promote_bound fuel success :=
  lazymatch type of success with
  | run_normalization ?env ?gs ?old ?q = Some ?result =>
    let later := fresh "later" in
    assert (later : run_normalization env gs fuel q = Some result)
      by (exact (run_normalization_extends wfΣ gs old fuel
        ltac:(unfold fuel; lia) q result success));
    clear success; rename later into success
  end.

(** Recursive term, neutral and list calls are all discharged by the same
    certificate induction. Only type queries remain as external obligations. *)
Lemma computational_recursive_fuel j (cert : normal_derivation Σ j) :
  recursive_fuel_statement j.
Proof.
  induction cert; cbn [recursive_fuel_statement] in *; try exact tt.
  - intros requested requestedSort.
    eapply reduction_entry_fuel;
      [exact (computational_red_type_at_sort _ _ _ _ cert1 requested)|
       exact (computational_red_term_at_sort _ _ _ _ _ cert2 requested)| | |
       exact (IHcert3 requested requestedSort)].
    + apply (type_bounds Γ A nA s requested
        (dn_type_red Σ Γ A A' nA s cert1
          (computational_normal_type_certificate _ cert3)) requestedSort).
    + depelim cert2.
      exact (computational_reduction_head_fuel_from_type_calls wfΣ guards
        (fun Γ A n s h => type_bounds Γ A n s s h (normal_sort_eqb_refl Σ s))
        _ _ _ cert2_1 cert2_2).
  - intros requested requestedSort.
    pose proof (PCUICNormalComplete.normal_sort_eqb_prop_l requestedSort) as same.
    subst requested.
    destruct (type_bounds _ _ _ _ _ cert (normal_sort_eqb_refl Σ _))
      as [fuel [result success]].
    apply (normalization_termination_proof wfΣ guards Γ t A).
    exists fuel. rw success. discriminate.
  - intros requested requestedSort.
    eapply (sort_type_entry_fuel wfΣ guards Γ (tSort s) (tSort s) (tSort S) S requested).
    + apply dn_red_type; [apply dn_red_refl|apply dn_whnf_sort].
    + apply dn_red_refl.
    + apply dn_whnf_sort.
    + reflexivity.
    + exact (type_bounds _ _ _ _ _ (lift_computed_type _ _ _ _ cert) requestedSort).
    + apply value_head_fuel. reflexivity.
    + exact (type_head_sort_fuel wfΣ guards Γ s S w
        (computational_sort_type_wf Γ S U cert) e).
  - intros requested requestedSort.
    eapply (sort_type_entry_fuel wfΣ guards Γ (tProd na sA sB A B) (tProd na sA sB A B)
      (tSort S) S requested).
    + apply dn_red_type; [apply dn_red_refl|apply dn_whnf_sort].
    + apply dn_red_refl.
    + apply dn_whnf_prod.
    + reflexivity.
    + exact (type_bounds _ _ _ _ _ (lift_computed_type _ _ _ _ cert1) requestedSort).
    + apply value_head_fuel. reflexivity.
    + eapply type_head_product_fuel;
        [exact (computational_sort_type_wf Γ S U cert1)|exact e|exact e0|type_leaf|type_leaf].
  - intros requested requestedSort.
    eapply function_entry_fuel_from_body.
    + apply dn_red_type; [apply dn_red_refl|apply dn_whnf_prod].
    + apply dn_red_refl.
    + exact cert1.
    + exact (type_bounds _ _ _ _ _
        (lift_computed_type _ _ _ _ (dn_type_prod Σ Γ na sA sB A B S nA nB w e e0 cert2 cert3))
        requestedSort).
    + head_leaf cert1.
    + exact (IHcert4 sB (normal_sort_eqb_refl Σ sB)).
  - intros requested requestedSort.
    eapply (sort_type_entry_fuel wfΣ guards Γ (tInd i u args) (tInd i u args) (tSort S) S requested).
    + apply dn_red_type; [apply dn_red_refl|apply dn_whnf_sort].
    + apply dn_red_refl.
    + apply dn_whnf_ind.
    + reflexivity.
    + exact (type_bounds _ _ _ _ _ (lift_computed_type _ _ _ _ cert1) requestedSort).
    + apply value_head_fuel. reflexivity.
    + eapply type_head_inductive_fuel;
        [exact d|exact c|exact (computational_sort_type_wf Γ S U cert1)|exact e|].
      exact IHcert2.
  - intros requested requestedSort.
    pose proof (type_bounds _ _ _ _ _ (lift_computed_type _ _ _ _ cert1) requestedSort) as typeBound.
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
    + apply (type_bounds _ _ _ _ _ cert3).
      eapply normal_sort_eqb_trans; [apply normal_sort_eqb_sym; exact e1|exact requestedSort].
  - intros requested requestedSort.
    pose proof (type_bounds _ _ _ _ _ (lift_computed_type _ _ _ _ cert2) requestedSort) as typeBound.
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
    + head_leaf cert1.
    + exact IHcert3.
  - intros requested requestedSort.
    pose proof (type_bounds _ _ _ _ _ (lift_computed_type _ _ _ _ cert1) requestedSort) as typeBound.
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
    + apply (type_bounds _ _ _ _ _ cert4).
      eapply normal_sort_eqb_trans; [apply normal_sort_eqb_sym; exact e2|exact requestedSort].
  - intros requested requestedSort.
    pose proof (type_bounds _ _ _ _ _ (lift_computed_type _ _ _ _ cert1) requestedSort) as typeBound.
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
       head_leaf (PCUICDeepNormalDeterminism.normal_derivation_neutral_whne cert2)|
       apply (IHcert2 nA' cert3);
         eapply normal_sort_eqb_trans; [apply normal_sort_eqb_sym; exact e|exact requestedSort]].
  - intros resultForm resultType requested requestedSort.
    assert (assumption : decl.(decl_body) = None).
    { destruct decl.(decl_body) as [body|] eqn:bodyEq; [|reflexivity].
      exfalso. eapply (PCUICDeepNormalDeterminism.deep_whnf_nostep wfΣ
        (dn_whnf_ne Σ Γ (tRel i) cert1)).
      apply dn_rel. rw e. cbn. exact (f_equal Some bodyEq). }
    apply (neutral_rel_fuel_from_type wfΣ guards Γ i decl requested e assumption).
    exact (type_bounds _ _ _ _ _ cert2 e0).
  - intros resultForm resultType requested requestedSort.
    assert (opaque : decl.(cst_body) = None).
    { destruct decl.(cst_body) as [body|] eqn:bodyEq; [|reflexivity].
      exfalso. eapply (PCUICDeepNormalDeterminism.deep_whnf_nostep wfΣ
        (dn_whnf_ne Σ Γ (tConst c u) cert1)).
      exact (dn_delta Σ Γ c decl body u d bodyEq). }
    apply (neutral_const_fuel_from_type wfΣ guards Γ c u decl requested d opaque c0).
    exact (type_bounds _ _ _ _ _ cert2 requestedSort).
  - intros resultForm resultType requested requestedSort.
    eapply (computational_neutral_application_fuel wfΣ guards Γ na sA sB A B f a requested
      nf na' sA' sB' A' B' S nTf nA nB cert1 cert2 cert3 cert4 cert5); try solve [lazymatch goal with
      | |- query_fuel_bound _ _ _ => fail
      | _ => eassumption end].
    + exact (computational_head_fuel_from_type_calls wfΣ guards
        (fun Γ A n s h => type_bounds Γ A n s s h (normal_sort_eqb_refl Σ s)) _ cert1).
    + exact (IHcert2 nTf cert3 _ e1).
    + exact (IHcert6 _ (normal_sort_eqb_refl Σ _)).
    + exact (type_bounds _ _ _ _ _ cert5 (normal_sort_eqb_refl Σ _)).
    + exact (IHcert7 _ (normal_sort_eqb_refl Σ _)).
    + exact (type_bounds _ _ _ _ _ resultType (normal_sort_eqb_refl Σ _)).
  - intros resultForm resultType requested requestedSort.
    pose proof (computational_inductive_sort wfΣ Γ p.(proj_ind) u params
      mdecl idecl nI sr cert2 (proj1 d)) as storedSort.
    eapply (computational_neutral_projection_fuel wfΣ guards Γ p u params s c mdecl idecl cdecl pdecl
      requested nI sr nc u' args src nTc cert1 cert2 cert4 cert5); try solve [lazymatch goal with
      | |- query_fuel_bound _ _ _ => fail
      | _ => eassumption end].
    + exact (computational_head_fuel_from_type_calls wfΣ guards
        (fun Γ A n s h => type_bounds Γ A n s s h (normal_sort_eqb_refl Σ s)) _ cert1).
    + exact (type_bounds _ _ _ _ _ cert2 storedSort).
    + exact IHcert3.
    + apply (IHcert4 nTc cert5). eapply normal_sort_eqb_trans; eassumption.
    + exact (type_bounds _ _ _ _ _ cert6 (normal_sort_eqb_refl Σ _)).
    + exact (type_bounds _ _ _ _ _ cert7 (normal_sort_eqb_refl Σ _)).
  - intros resultForm resultType requested requestedSort.
    pose proof (ncc_sort _ _ _ _ _ _ n) as sortEq. subst ps.
    pose (stored := lift_computed_type Γ _ nI sI cert6).
    pose proof (computational_inductive_sort wfΣ Γ ci.(ci_ind) p.(puinst)
      (p.(pparams) ++ p.(pindices)) mdecl idecl nI sI stored d) as storedSort.
    eapply (computational_neutral_relevant_case_fuel wfΣ guards Γ ci p c brs mdecl idecl requested
      nI sI nc Tc si nTc cert1 stored cert7 cert8); try solve [lazymatch goal with
      | |- query_fuel_bound _ _ _ => fail
      | _ => eassumption end].
    + exact (computational_head_fuel_from_type_calls wfΣ guards
        (fun Γ A n s h => type_bounds Γ A n s s h (normal_sort_eqb_refl Σ s)) _ cert1).
    + exact IHcert2.
    + exact IHcert3.
    + exact (type_bounds _ _ _ _ _ cert4 (normal_sort_eqb_refl Σ _)).
    + exact IHcert5.
    + apply type_head_fuel_from_type_query; [apply dn_whnf_ind|].
      exact (type_bounds _ _ _ _ _ stored storedSort).
    + apply (IHcert7 nTc cert8). eapply normal_sort_eqb_trans; eassumption.
    + exact (type_bounds _ _ _ _ _ resultType (normal_sort_eqb_refl Σ _)).
  - intros resultForm resultType requested requestedSort.
    pose proof (ncc_sort _ _ _ _ _ _ n) as sortEq. subst ps.
    destruct (normalize_with_fuel_bound wfΣ guards _ _ _ _
      (IHcert7 _ (normal_sort_eqb_refl Σ _)))
      as [storedFuel [mI [hI [nf [hn [storedSuccess termSuccess]]]]]].
    eapply (computational_neutral_irrelevant_case_fuel wfΣ guards Γ ci p c brs requested d nl nr cert1 cert2 e).
    + exact (type_bounds _ _ _ _ _ cert1 (normal_sort_eqb_refl Σ _)).
    + exact (type_bounds _ _ _ _ _ cert2 (normal_sort_eqb_refl Σ _)).
    + exact IHcert3.
    + exact IHcert4.
    + exact (type_bounds _ _ _ _ _ cert5 (normal_sort_eqb_refl Σ _)).
    + rw -d.(ic_one_constructor) -d.(ic_one_branch) in cert6, IHcert6.
      exact IHcert6.
    + exists storedFuel, (existT _ mI hI). exact storedSuccess.
    + exact (type_bounds _ _ _ _ _ resultType (normal_sort_eqb_refl Σ _)).
  - intros resultForm resultType requested requestedSort.
    pose proof (ncc_sort _ _ _ _ _ _ n) as sortEq. subst ps.
    destruct (normalize_with_fuel_bound wfΣ guards _ _ _ _
      (IHcert4 _ (normal_sort_eqb_refl Σ _)))
      as [storedFuel [mI [hI [nf [hn [storedSuccess termSuccess]]]]]].
    eapply (computational_neutral_empty_case_fuel wfΣ guards Γ ci p c mdecl idecl requested d e e0 n).
    + exact IHcert1.
    + exact IHcert2.
    + exact (type_bounds _ _ _ _ _ cert3 (normal_sort_eqb_refl Σ _)).
    + exists storedFuel, (existT _ mI hI). exact storedSuccess.
    + exact (type_bounds _ _ _ _ _ resultType (normal_sort_eqb_refl Σ _)).
  - intros resultForm resultType requested requestedSort.
    eapply (computational_neutral_fix_fuel wfΣ guards Γ mfix idx decl args requested nargs A
      cert1 cert3 e f i).
    + exact (computational_head_fuel_from_type_calls wfΣ guards
        (fun Γ A n s h => type_bounds Γ A n s s h (normal_sort_eqb_refl Σ s)) _ cert1).
    + exact IHcert2.
    + exact (IHcert3 requested).
    + exact (type_bounds _ _ _ _ _ cert4 requestedSort).
  - intros resultForm resultType requested requestedSort.
    exact (IHcert1 resultForm (computational_type_before_reduction _ _ _ _ _ cert2 resultType)
      requested requestedSort).
  - intro hint. exists 1, (existT _ nfNil (existT _ T (dn_spine_nil Σ Γ h T))).
    reflexivity.
  - intro hint.
    destruct (type_bounds _ _ _ _ _ cert1 e)
      as [incomingFuel [[mT hmT] incoming]].
    destruct (normalize_with_fuel_bound wfΣ guards _ _ _ _
      (IHcert4 _ (normal_sort_eqb_refl Σ _)))
      as [argumentFuel [mA [hmA [marg [hmarg [domain argument]]]]]].
    destruct (type_bounds _ _ _ _ _ cert3 (normal_sort_eqb_refl Σ _))
      as [codomainFuel [[mB hmB] codomain]].
    (* the incoming type's weak-head form, at whose domain the argument is
       normalized again and at whose codomain the spine continues *)
    pose proof cert5 as exposure. depelim exposure.
    match goal with
    | r : normal_derivation _ (nj_red _ T _), w : normal_derivation _ (nj_whnf _ _) |- _ =>
      destruct (computational_head_fuel_from_type_calls wfΣ guards
        (fun Γ A n s h => type_bounds Γ A n s s h (normal_sort_eqb_refl Σ s)) _ r
        (computational_head_fuel_from_type_calls wfΣ guards
          (fun Γ A n s h => type_bounds Γ A n s s h (normal_sort_eqb_refl Σ s)) _ w))
        as [headFuel [head headSuccess]];
      pose proof (PCUICDeepNormalDeterminism.deep_red_whnf_unique wfΣ
        head.(head_reduction) head.(head_normal) r w) as headShape
    end.
    destruct (normalize_with_fuel_bound wfΣ guards _ _ _ _
      (IHcert7 _ (normal_sort_eqb_refl Σ _)))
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
      (IHcert2 _ (normal_sort_eqb_refl Σ _)))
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
  - destruct (type_bounds _ _ _ _ _ cert2 (normal_sort_eqb_refl Σ _))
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
      (IHcert3 _ (normal_sort_eqb_refl Σ _)))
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
      (IHcert3 _ e))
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
  - destruct (type_bounds _ _ _ _ _ cert1 (normal_sort_eqb_refl Σ _))
      as [typeFuel [[mty hmty] declaredType]].
    destruct (normalize_with_fuel_bound wfΣ guards _ _ _ _
      (IHcert2 _ (normal_sort_eqb_refl Σ _)))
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
Lemma computational_term_recursive_fuel j (cert : normal_derivation Σ j) :
  normal_term_fuel_statement wfΣ guards j.
Proof.
  destruct j; cbn [normal_term_fuel_statement]; try exact tt.
  all: exact (computational_recursive_fuel _ cert).
Defined.

Lemma computational_neutral_recursive_fuel j (cert : normal_derivation Σ j) :
  neutral_fuel_statement wfΣ guards j.
Proof.
  destruct j; cbn [neutral_fuel_statement]; try exact tt.
  exact (computational_recursive_fuel _ cert).
Defined.

Corollary computational_normal_recursive_fuel Γ t n A nA s
    (cert : deep_normal Σ Γ t n A nA s) requested :
  normal_sort_eqb Σ s requested = true ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t A requested <> None}.
Proof. exact (computational_recursive_fuel _ cert requested). Defined.

Corollary computational_args_recursive_fuel Γ args Δ n
    (cert : deep_args Σ Γ args Δ n) :
  query_fuel_bound wfΣ guards (task_args Γ args Δ).
Proof. exact (computational_recursive_fuel _ cert). Defined.

Corollary computational_neutral_joint_fuel Γ t n A s
    (cert : deep_neutral Σ Γ t n A s) nA
    (typeCert : deep_type Σ Γ A nA s) requested :
  normal_sort_eqb Σ s requested = true ->
  query_fuel_bound wfΣ guards (task_neutral Γ t requested).
Proof. exact (computational_recursive_fuel _ cert nA typeCert requested). Defined.

End RecursiveFuel.
