(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.PCUIC.Conversion Require PCUICNormalRenaming PCUICChainCollapse.
(** * Typing and conversion lemmas for computational certificates. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICWfUniverses
  PCUICCumulativitySpec PCUICAnnotatedTypingUnique PCUICConversionChain
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICLiftSubst
  PCUICGlobalEnv PCUICCases PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalForms
  PCUICNormalFormEquality PCUICNormalStructuralComplete PCUICNormalSound.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComplete
  PCUICComputationalNormalCertification PCUICComputationalNormalComparison
  PCUICDeepNormalDeterminism PCUICComputationalNormalSound.
From MetaRocq.SafeChecker Require Import PCUICNormalization
    TemplateAnnotationSearch.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section CacheComparison.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma certified_type_normalization Γ A s :
  typing Σ Γ A (tSort s) ->
  {n : normal_form & TypingCertificates.deep_type Σ Γ A n s}.
Proof.
  intro typed.
  pose proof (type_Sort Σ Γ s (typing_wf_local typed)
    (typing_wf_sort wfΣ typed)) as sorted.
  destruct (@TypingCertificates.deep_type_normalization_in cf gc Σ hNorm
    Γ A (tSort s) (Sort.super s) typed sorted) as [nS [n normal]].
  exists n. exact (PCUICNormalComplete.deep_normal_sort_type wfΣ normal).
Qed.

(** Chain related types compare up to lifts, each at its own sort: the lift
    erasing comparison is complete along chains (TO_REVIEW 1.12, note 28). *)
Lemma certified_type_chain_agreement Γ A B (chain : Chain Σ Γ A B) :
  forall n m s s',
  TypingCertificates.deep_type Σ Γ A n s ->
  TypingCertificates.deep_type Σ Γ B m s' ->
  normal_type_el_eqb Σ s n s' m = true.
Proof.
  intros n m s s' left right.
  destruct (PCUICNormalComparisonInduction.joint_comparison_induction wfΣ hNorm hInj
    hComparison (S (PCUICNormalRenaming.nf_size n))) as [types [terms _]].
  exact (PCUICNormalComparisonInduction.el_comparison_below_of_type wfΣ hNorm hInj _ types terms n
    ltac:(lia) Γ Γ A B m s s'
    (normal_ctx_bridge_refl (typing_wf_local (TypingCertificates.deep_type_has_type Σ _ _ _ _ left)))
    left right chain).
Qed.

(** Inferred and cached types of the same term compare, including when
    typing uniqueness connects them through several universe indices. *)
Lemma computed_type_cache_agreement Γ t A B n m s s' r r'
    (left : deep_type Σ Γ A n s) (right : deep_type Σ Γ B m s') :
  typing Σ Γ t A -> typing Σ Γ t B ->
  typing Σ Γ A (tSort r) -> typing Σ Γ B (tSort r') ->
  normal_type_el_eqb Σ s n s' m = true × relevance_of_sort s = relevance_of_sort s'.
Proof.
  intros typedA typedB sortedA sortedB.
  destruct (PCUICComputationalNormalCertification.ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads left r sortedA) as [actualA certifiedA].
  destruct (PCUICComputationalNormalCertification.ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads right r' sortedB) as [actualB certifiedB].
  pose proof (typing_unique wfΣ Γ t A B typedA typedB) as chain.
  split.
  - exact (certified_type_chain_agreement Γ A B chain n m s s' certifiedA certifiedB).
  - exact (PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj chain
      (TypingCertificates.deep_type_has_type Σ _ _ _ _ certifiedA)
      (TypingCertificates.deep_type_has_type Σ _ _ _ _ certifiedB)).
Qed.

Lemma neutral_result_cache_constraints Γ t A nA s
    (hA : deep_type_whnf Σ Γ A nA s) (whA : whnf Σ Γ A)
    (head : computed_neutral (Σ := Σ) Γ t) :
  typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
  (relevance_of_sort s = relevance_of_sort head.(neutral_sort)) ×
  (normal_type_el_eqb Σ s nA head.(neutral_sort) head.(neutral_type_form) = true).
Proof.
  intros typed sorted.
  destruct (PCUICComputationalNormalCertification.ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads head.(neutral_derivation) _ typed) as [inferred [inferredSorted certified]].
  destruct (computed_type_cache_agreement Γ t _ _ _ _ _ _ _ _
    (lift_computed_type Γ _ _ _ hA whA)
    (lift_computed_type Γ _ _ _ head.(neutral_type_derivation) head.(neutral_type_head))
    typed inferred sorted inferredSorted) as [types sorts].
  exact (sorts, types).
Qed.
End CacheComparison.

Section WorkerSuccess.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.

Lemma verified_not_none {A : Type} test (next : test = true -> option A) :
  test = true -> (forall witness, next witness <> None) ->
  when_verified test next <> None.
Proof.
  destruct test; [intros _ success; apply success|discriminate].
Qed.

Lemma observed_not_none {I A : Type} (P : I -> Type) input observed
    (next : forall value, P value -> option A) (witness : P input) :
  input = observed ->
  (forall evidence, next observed evidence <> None) ->
  next input witness <> None.
Proof. intros <- success. apply success. Qed.

Lemma normalize_application_neutral_success (worker : normalization_worker (Σ := Σ))
    Γ na sa sb A B f a nf na' sa' sb' A' B' S nTf hf hTf whTf
    (original : whne Σ Γ (tApp na sa sb A B f a))
    nA (hA : deep_type Σ Γ A nA sa)
    nB (hB : deep_type Σ (Γ ,, vass na sa A) B nB sb)
    narg (harg : deep_normal Σ Γ a narg A nA sa)
    nA' (hA' : deep_type Σ Γ A' nA' sa')
    narg' (harg' : deep_normal Σ Γ a narg' A' nA' sa')
    nresult (hresult : deep_type Σ Γ (subst0 [a] B') nresult sb') :
  original_neutral worker Γ (tApp na sa sb A B f a) = Some original ->
  isFixApp f = false -> isSortRel sa na.(binder_relevance) ->
  worker (task_neutral Γ f (Sort.sort_of_product sa sb)) =
    Some {| neutral_form := nf; neutral_type := tProd na' sa' sb' A' B'; neutral_sort := S;
      neutral_type_form := nTf; neutral_derivation := hf;
      neutral_type_derivation := hTf; neutral_type_head := whTf |} ->
  normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true ->
  worker (task_type Γ A sa) = Some (existT _ nA hA) ->
  worker (task_type (Γ ,, vass na sa A) B sb) = Some (existT _ nB hB) ->
  normal_form_eqb Σ nTf (nfProd na.(binder_relevance) sa sb nA nB) = true ->
  worker (task_term Γ a A nA sa hA) = Some (existT _ narg harg) ->
  worker (task_type Γ A' sa') = Some (existT _ nA' hA') ->
  worker (task_term Γ a A' nA' sa' hA') = Some (existT _ narg' harg') ->
  worker (task_type Γ (subst0 [a] B') sb') = Some (existT _ nresult hresult) ->
  normalize_application_neutral worker Γ na sa sb A B f a <> None.
Proof.
  intros source notfix relevant function
    sorts domain codomain types argument domain' argument' result.
  unfold normalize_application_neutral. rw source.
  apply verified_not_none.
  - rw notfix. reflexivity.
  - intro witness. cbn.
    destruct (Classes.eq_dec (relevance_of_sort sa) na.(binder_relevance))
      as [valid|invalid]; [|contradiction].
    rw function. cbn.
    apply verified_not_none; [exact sorts|].
    intro sortWitness. rw domain codomain.
    apply verified_not_none; [exact types|].
    intro typeWitness. rw argument domain' argument'.
    unfold finish_neutral. rw result. discriminate.
Qed.

End WorkerSuccess.

(** Apply [observed_not_none] at the first occurrence of [X] in the goal's
    continuation, which is known to compute to [V].  [V] is elaborated against
    [observed_not_none], so it may be a bare [None]. *)
Tactic Notation "observe_not_none" constr(X) uconstr(V) :=
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern X at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_not_none with (next := fn) (observed := V)
    end
  end.

Section NeutralResultCompleteness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma non_eta_type_complete Γ A nA s (hA : deep_type_whnf Σ Γ A nA s) :
  (match A with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end) ->
  (forall i u args md id, A = tInd i u args ->
    declared_inductive Σ i md id -> eta_record id = false) ->
  non_eta_type (sq wfΣ) A <> None.
Proof.
  intros nonproduct nonrecord.
  destruct A; cbn [non_eta_type] in *; try contradiction; try discriminate.
  depelim hA.
  1,2: assert (lookup : lookup_inductive Σ ind = Some (mdecl, idecl))
    by (apply declared_inductive_lookup_gen;
      exact (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)).
  1,2: observe_not_none (lookup_inductive Σ ind) (Some (mdecl, idecl));
      [exact lookup|intro lookupEvidence].
  1,2: cbn.
  1,2: apply verified_not_none;
    [apply negb_true_iff; exact (nonrecord ind ui args mdecl idecl eq_refl d)
    |intro witness; discriminate].
  - exfalso.
    match goal with neutral : normal_derivation _ (nj_whne _ (tInd _ _ _)) |- _ =>
      pose proof (PCUICDeepNormalDeterminism.whne_not_value_former _ _ neutral) as invalid;
      discriminate invalid
    end.
Qed.

Lemma normalize_term_neutral_typed_success
    (worker : normalization_worker (Σ := Σ)) Γ t A nA s
    (hA : deep_type_whnf Σ Γ A nA s) (whA : whnf Σ Γ A)
    (head : computed_neutral (Σ := Σ) Γ t) :
  typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
  (match A with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end) ->
  (forall i u args md id, A = tInd i u args ->
    declared_inductive Σ i md id -> eta_record id = false) ->
  worker (task_neutral Γ t s) = Some head ->
  normalize_term_neutral (sq wfΣ) worker Γ t A nA s hA <> None.
Proof.
  intros typed sorted nonproduct nonrecord neutral.
  pose proof (non_eta_type_complete Γ A nA s hA nonproduct nonrecord) as noneta.
  destruct (neutral_result_cache_constraints wfΣ hNorm hInj hHeads hComparison
    Γ t A nA s hA whA head typed sorted) as [sorts types].
  destruct head as [n T S nT hn hT whT]. cbn in sorts, types.
  unfold normalize_term_neutral.
  destruct (non_eta_type (sq wfΣ) A) as [[nonproduct' nonrecord']|]; [|contradiction].
  rw neutral. cbn.
  destruct (Classes.eq_dec (relevance_of_sort s) (relevance_of_sort S)) as [sameRel|bad];
    [|contradiction].
  apply verified_not_none; [exact types|].
  intro typeWitness. discriminate.
Qed.
End NeutralResultCompleteness.

Section NeutralHeadCompleteness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma transport_option_not_none {I : Type} (P : I -> Type) x y
    (same : x = y) (input : option (P y)) :
  input <> None -> eq_rect_r (fun i => option (P i)) input same <> None.
Proof. destruct same. exact (fun success => success). Qed.

(** Dispatching a neutral term at a non-eta type adds no recursive calls
    beyond the neutral computation itself. *)
Lemma normalize_term_head_neutral_typed_success
    (worker : normalization_worker (Σ := Σ)) Γ t A nA s
    (hA : deep_type_whnf Σ Γ A nA s) (whA : whnf Σ Γ A) (normal : whnf Σ Γ t)
    (result : computed_neutral (Σ := Σ) Γ t) :
  whne Σ Γ t ->
  typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
  (match A with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end) ->
  (forall i u args md id, A = tInd i u args ->
    declared_inductive Σ i md id -> eta_record id = false) ->
  worker (task_neutral Γ t s) = Some result ->
  normalize_term_head (sq wfΣ) guards worker Γ t A nA s hA normal <> None.
Proof.
  intros neutral typed sorted nonproduct nonrecord success.
  pose proof (PCUICDeepNormalDeterminism.whne_not_value_former Γ t neutral)
    as notvalue.
  depelim hA.
  - destruct t; try discriminate notvalue;
      cbn [normalize_term_head normalize_term_head_certificate normalize_term_sort];
      eapply normalize_term_neutral_typed_success; eauto.
  - contradiction.
  - cbn [normalize_term_head normalize_term_head_certificate normalize_term_ind].
    unfold normalize_term_ind.
    observe_not_none (eta_record idecl) false;
      [exact (nonrecord i u args mdecl idecl eq_refl d)|intro eta].
    cbn.
    destruct t; try discriminate notvalue.
    all: cbn beta iota zeta.
    all: try solve [unfold normalize_term_ind_other;
      cbn [decompose_app decompose_app_rec computational_decomposition
        computational_decomposition_rec];
      eapply normalize_term_neutral_typed_success; eauto].
    all: lazymatch type of neutral with whne _ _ ?term =>
      pose proof (computational_decomposition term) as decomposition;
      destruct (decompose_app term) as [head arguments] eqn:parts;
      cbn in decomposition;
      unfold normalize_term_ind_other;
      observe_not_none (decompose_app term) ((head, arguments));
        [exact parts|intro same]
        end.
    all: cbn beta iota zeta.
    all: apply (@transport_option_not_none term
      (fun t0 => {n : normal_form & deep_normal_whnf Σ Γ t0 n
        (tInd i u args) _ s}) _ _ same).
    all: destruct head.
    all: cbn [fst snd] in decomposition |- *.
    all: try solve [lazymatch type of decomposition with
      | ?term = mkApps (tCoFix ?ds ?idx) ?args =>
        assert (impossible : whne Σ Γ (mkApps (tCoFix ds idx) args))
          by (rewrite <- decomposition; exact neutral);
        exact (False_rect _ (PCUICDeepNormalDeterminism.whne_not_mkApps_cofix
          Γ ds idx args impossible))
      end].
    all: rewrite <- decomposition.
    all: eapply normalize_term_neutral_typed_success; eauto.
  - cbn [normalize_term_head normalize_term_head_certificate normalize_term_ind].
    unfold normalize_term_ind.
    observe_not_none (eta_record idecl) false;
      [exact (nonrecord i u args mdecl idecl eq_refl d)|intro eta].
    cbn.
    destruct t; try discriminate notvalue.
    all: cbn beta iota zeta.
    all: try solve [unfold normalize_term_ind_other;
      cbn [decompose_app decompose_app_rec computational_decomposition
        computational_decomposition_rec];
      eapply normalize_term_neutral_typed_success; eauto].
    all: lazymatch type of neutral with whne _ _ ?term =>
      pose proof (computational_decomposition term) as decomposition;
      destruct (decompose_app term) as [head arguments] eqn:parts;
      cbn in decomposition;
      unfold normalize_term_ind_other;
      observe_not_none (decompose_app term) ((head, arguments));
        [exact parts|intro same]
        end.
    all: cbn beta iota zeta.
    all: apply (@transport_option_not_none term
      (fun t0 => {n : normal_form & deep_normal_whnf Σ Γ t0 n
        (tInd i u args) _ s}) _ _ same).
    all: destruct head.
    all: cbn [fst snd] in decomposition |- *.
    all: try solve [lazymatch type of decomposition with
      | ?term = mkApps (tCoFix ?ds ?idx) ?args =>
        assert (impossible : whne Σ Γ (mkApps (tCoFix ds idx) args))
          by (rewrite <- decomposition; exact neutral);
        exact (False_rect _ (PCUICDeepNormalDeterminism.whne_not_mkApps_cofix
          Γ ds idx args impossible))
      end].
    all: rewrite <- decomposition.
    all: eapply normalize_term_neutral_typed_success; eauto.
  - cbn [normalize_term_head normalize_term_head_certificate].
    eapply normalize_term_neutral_typed_success; eauto.
  - contradiction.
Qed.
End NeutralHeadCompleteness.

Section ComputationalTypeTerms.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ).

Lemma computational_type_whnf_at_sort Γ A n s
    (cert : deep_type_whnf Σ Γ A n s) requested :
  wf_sort Σ requested -> normal_sort_eqb Σ s requested = true ->
  deep_type_whnf Σ Γ A n requested.
Proof.
  intros valid equal. depelim cert.
  - eapply dn_type_sort; [exact w|exact valid|].
    eapply (normal_sort_eqb_trans Σ requested s _);
      [apply normal_sort_eqb_sym; exact equal|eassumption].
  - eapply dn_type_prod; try eassumption.
    eapply (normal_sort_eqb_trans Σ requested s _);
      [apply normal_sort_eqb_sym; exact equal|eassumption].
  - eapply dn_type_ind; [exact d|eassumption|exact c|exact valid| |exact cert].
    eapply (normal_sort_eqb_trans Σ requested s _);
      [apply normal_sort_eqb_sym; exact equal|eassumption].
  - eapply dn_type_indV; [exact d|eassumption|exact c|exact valid| |exact cert].
    eapply (normal_sort_eqb_trans Σ requested s _);
      [apply normal_sort_eqb_sym; exact equal|eassumption].
  - eapply dn_type_neutral; [exact valid|eassumption|eassumption|eassumption|].
    match goal with el : normal_type_el_eqb _ (Sort.super s) (nfSort s) _ _ = true |- _ =>
      refine (normal_type_el_eqb_trans Σ _ _ (Sort.super s) (nfSort s) _ _ _ el) end.
    pose proof (normal_sort_eqb_sym _ _ _ equal) as back.
    cbn. apply andb_true_iff; split; [|exact back].
    apply normal_sort_eqb_spec. apply PCUICConversionBoundary.compare_sort_super'.
    apply normal_sort_eqb_spec. exact back.
  - eapply dn_type_up; try eassumption.
    eapply (normal_sort_eqb_trans Σ requested s _);
      [apply normal_sort_eqb_sym; exact equal|eassumption].
Defined.

Lemma computational_type_at_sort Γ A n s
    (cert : deep_type Σ Γ A n s) requested :
  wf_sort Σ requested -> normal_sort_eqb Σ s requested = true ->
  deep_type Σ Γ A n requested.
Proof.
  intros valid equal. depelim cert. depelim cert1.
  eapply dn_type_red.
  - exact (dn_red_type Σ Γ A A' requested cert1_1 cert1_2).
  - exact (computational_type_whnf_at_sort _ _ _ _ cert2 requested valid equal).
Defined.

(** The type of a neutral lowered by [dn_neutral_lower] (TO_REVIEW note
    44): a normal type of an inductive gives one of its lift. *)
Lemma computational_lift_ind_type Γ s s' i u args nI
    (cert : deep_type Σ Γ (tInd i u args) nI s) :
  wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
  ∑ nU, deep_type Σ Γ (tUp s s' (tInd i u args)) nU s'.
Proof.
  intros valid le. depelim cert. depelim cert1.
  pose proof (PCUICDeepNormalDeterminism.red_from_value_former Γ
    (tInd i u args) _ eq_refl cert1_1) as ->.
  destruct (normal_sort_eqb Σ s s') eqn:e.
  - exists nI. eapply dn_type_red.
    + eapply dn_red_type; [|exact cert1_2].
      eapply dn_red_step; [apply dn_up_refl; exact e|apply dn_red_refl].
    + exact (computational_type_whnf_at_sort _ _ _ _ cert2 s' valid e).
  - exists (nf_up s s' nI). eapply dn_type_red.
    + eapply dn_red_type; [apply dn_red_refl|apply dn_whnf_up_ind; exact e].
    + eapply dn_type_up; [exact valid|exact valid|apply normal_sort_eqb_refl|
        exact e|exact le|exact cert2].
Defined.

End ComputationalTypeTerms.
