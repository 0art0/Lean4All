(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Completeness of normalization checks

    Typing and comparison completeness justify the checks on inferred and
    cached types. Recursive evaluator calls still require successful fuel
    bounds; the lemmas here combine those bounds at individual nodes. *)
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
  PCUICNormalizationProperties PCUICNormalizationHeadProperties TemplateAnnotationSearch.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section CacheComparison.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hInj : Property1 Σ) (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma certified_type_normalization Γ A s :
  typing Σ Γ A (tSort s) ->
  {n : normal_form & TypingCertificates.deep_type Σ Γ A n s}.
Proof.
  intro typed.
  pose proof (type_Sort Σ Γ s (typing_wf_local typed)
    (typing_wf_sort wfΣ typed)) as sorted.
  destruct (@TypingCertificates.deep_type_normalization_in cf Σ hNorm
    Γ A (tSort s) (Sort.super s) typed sorted) as [nS [n normal]].
  exists n. exact (PCUICNormalComplete.deep_normal_sort_type wfΣ normal).
Qed.

(** Structural forms compare directly from constructor injectivity. For
    other forms, normalization of intermediate types connects conversion
    steps whose sort indices may differ. *)
Lemma certified_type_chain_agreement Γ A B (chain : Chain Σ Γ A B) :
  forall n m s s',
  TypingCertificates.deep_type Σ Γ A n s ->
  TypingCertificates.deep_type Σ Γ B m s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros n m s s' left right.
  destruct (structural_type_formb n) eqn:leftShape.
  - exact (structural_type_chain_comparison wfΣ hInj
      (structural_type_formb_sound _ leftShape) chain left right).
  - destruct (structural_type_formb m) eqn:rightShape.
    + apply normal_form_eqb_sym.
      eapply (structural_type_comparison_complete wfΣ hInj).
      * exact (structural_type_formb_sound _ rightShape).
      * exact (normal_ctx_bridge_refl
          (typing_wf_local (TypingCertificates.deep_type_has_type Σ _ _ _ _ right))).
      * exact right.
      * exact left.
      * apply cumul_Sym.
        exact (PCUICComputationalNormalSound.ComputationalSoundness.chain_comparison_at_sort
          wfΣ chain (TypingCertificates.deep_type_has_type Σ _ _ _ _ left)).
    + clear leftShape rightShape. revert n m s s' left right.
      induction chain as [A|A B C [r step] chain IH]; intros n m s s' left right.
      * exact (PCUICNormalComplete.deep_type_unique wfΣ hNorm hInj left right).1.
      * destruct (cumul_typing wfΣ Γ Conv A B (tSort r) step) as [_ typedB].
        destruct (certified_type_normalization Γ B r typedB) as [middle normalizedB].
        eapply normal_form_eqb_trans.
        -- exact (PCUICNormalComplete.type_comparison_complete_of_conversion
            wfΣ hNorm hInj
            (joint_steps_certified_neutral_app wfΣ hNorm hInj hComparison) step n middle s r left normalizedB).
        -- exact (IH middle m r s' normalizedB right).
Qed.

(** Inferred and cached types of the same term compare, including when
    typing uniqueness connects them through several universe indices. *)
Lemma computed_type_cache_agreement Γ t A B n m s s' r r'
    (left : deep_type Σ Γ A n s) (right : deep_type Σ Γ B m s') :
  typing Σ Γ t A -> typing Σ Γ t B ->
  typing Σ Γ A (tSort r) -> typing Σ Γ B (tSort r') ->
  normal_form_eqb Σ n m = true × normal_sort_eqb Σ s s' = true.
Proof.
  intros typedA typedB sortedA sortedB.
  destruct (PCUICComputationalNormalCertification.ComputationalCertification.computational_derivation_certification
    wfΣ hInj left r sortedA) as [actualA certifiedA].
  destruct (PCUICComputationalNormalCertification.ComputationalCertification.computational_derivation_certification
    wfΣ hInj right r' sortedB) as [actualB certifiedB].
  pose proof (typing_unique wfΣ Γ t A B typedA typedB) as chain.
  split.
  - exact (certified_type_chain_agreement Γ A B chain n m s s' certifiedA certifiedB).
  - apply normal_sort_eqb_spec.
    exact (PCUICNormalComplete.chain_sort_indices wfΣ hNorm hInj chain actualA actualB).
Qed.

Lemma computed_product_type_shape Γ T n S r sa sb nA nB
    (normal : deep_type_whnf Σ Γ T n S) :
  normal_form_eqb Σ n (nfProd r sa sb nA nB) = true ->
  {na' : aname & {sa' : sort & {sb' : sort & {A' : term & {B' : term &
    T = tProd na' sa' sb' A' B'}}}}}.
Proof.
  intro equal. destruct n; cbn [normal_form_eqb] in equal; try discriminate.
  destruct (PCUICComputationalNormalComparison.ComputationalComparison.comp_deep_type_whnf_product_inv
    normal _ _ _ _ _ eq_refl
    (PCUICComputationalNormalComparison.ComputationalComparison.normal_derivation_comp_residuals
      wfΣ hInj normal)) as [na' [A' [B' [hA' [hB' [shape rest]]]]]].
  exists na', domain_sort, codomain_sort, A', B'. exact shape.
Qed.

(** A computed neutral function must expose a product compatible with the
    application annotation. This proves all three checks made before the
    argument is normalized: shape, sort, and cached product form. *)
Lemma neutral_application_cache_constraints Γ na sa sb A B f nA nB
    (hA : deep_type Σ Γ A nA sa)
    (hB : deep_type Σ (Γ ,, vass na sa A) B nB sb)
    (head : computed_neutral (Σ := Σ) Γ f) :
  isSortRel sa na.(binder_relevance) ->
  typing Σ Γ f (tProd na sa sb A B) ->
  typing Σ Γ (tProd na sa sb A B) (tSort (Sort.sort_of_product sa sb)) ->
  ({na' : aname & {sa' : sort & {sb' : sort & {A' : term & {B' : term &
    head.(neutral_type) = tProd na' sa' sb' A' B'}}}}}) ×
  (normal_sort_eqb Σ head.(neutral_sort) (Sort.sort_of_product sa sb) = true) ×
  (normal_form_eqb Σ head.(neutral_type_form)
    (nfProd na.(binder_relevance) sa sb nA nB) = true).
Proof.
  intros relevant typed sorted.
  destruct (PCUICComputationalNormalCertification.ComputationalCertification.computational_derivation_certification
    wfΣ hInj head.(neutral_derivation) _ typed) as [inferred [inferredSorted certified]].
  pose (product := dn_type_prod Σ Γ na sa sb A B (Sort.sort_of_product sa sb)
    nA nB (typing_wf_sort wfΣ sorted) relevant
    (normal_sort_eqb_refl Σ (Sort.sort_of_product sa sb)) hA hB).
  destruct (computed_type_cache_agreement Γ f _ _ _ _ _ _ _ _
    (lift_computed_type Γ _ _ _ head.(neutral_type_derivation))
    (lift_computed_type Γ _ _ _ product) inferred typed inferredSorted sorted)
    as [types sorts].
  split.
  - exact (computed_product_type_shape Γ _ _ _ _ _ _ _ _ head.(neutral_type_derivation) types).
  - exact (sorts, types).
Qed.

Lemma computed_inductive_type_form Γ i u args n s
    (normal : deep_type Σ Γ (tInd i u args) n s) :
  {nargs : normal_form & n = nfInd i (normal_instance u) nargs}.
Proof.
  destruct (type_head Γ _ n s normal) as [T [reduction normalized]].
  depelim reduction.
  assert (same : T = tInd i u args).
  { exact (PCUICDeepNormalDeterminism.deep_red_whnf_unique wfΣ
      reduction1 reduction2 (dn_red_refl Σ Γ _) (dn_whnf_ind Σ Γ i u args)). }
  subst T. depelim normalized.
  - exists nargs. reflexivity.
  - exfalso.
    match goal with neutral : normal_derivation _ (nj_whne _ (tInd _ _ _)) |- _ =>
      pose proof (PCUICDeepNormalDeterminism.whne_not_value_former _ _ neutral) as invalid;
      discriminate invalid
    end.
Qed.

Lemma computed_inductive_type_shape Γ T n S i nu nargs
    (normal : deep_type_whnf Σ Γ T n S) :
  normal_form_eqb Σ n (nfInd i nu nargs) = true ->
  {i' : inductive & {u' : Instance.t & {args' : list term & T = tInd i' u' args'}}}.
Proof.
  intro equal. destruct n; cbn [normal_form_eqb] in equal; try discriminate.
  destruct (PCUICComputationalNormalComparison.ComputationalComparison.comp_deep_type_whnf_ind_inv
    normal _ _ _ eq_refl
    (PCUICComputationalNormalComparison.ComputationalComparison.normal_derivation_comp_residuals
      wfΣ hInj normal)) as [u' [args' [md [id [hargs [shape rest]]]]]].
  exists name, u', args'. exact shape.
Qed.

(** Projection and case inference use the same checks on their scrutinee's
    inferred inductive type. *)
Lemma neutral_inductive_cache_constraints Γ c i u args s nI
    (hI : deep_type Σ Γ (tInd i u args) nI s)
    (head : computed_neutral (Σ := Σ) Γ c) :
  typing Σ Γ c (tInd i u args) ->
  typing Σ Γ (tInd i u args) (tSort s) ->
  ({i' : inductive & {u' : Instance.t & {args' : list term &
    head.(neutral_type) = tInd i' u' args'}}}) ×
  (normal_sort_eqb Σ head.(neutral_sort) s = true) ×
  (normal_form_eqb Σ nI head.(neutral_type_form) = true).
Proof.
  intros typed sorted.
  destruct (PCUICComputationalNormalCertification.ComputationalCertification.computational_derivation_certification
    wfΣ hInj head.(neutral_derivation) _ typed) as [inferred [inferredSorted certified]].
  destruct (computed_type_cache_agreement Γ c _ _ _ _ _ _ _ _
    (lift_computed_type Γ _ _ _ head.(neutral_type_derivation)) hI
    inferred typed inferredSorted sorted) as [types sorts].
  destruct (computed_inductive_type_form Γ i u args nI s hI) as [nargs form].
  split.
  - apply (computed_inductive_type_shape Γ _ _ _ i (normal_instance u) nargs
      head.(neutral_type_derivation)). rw -form. exact types.
  - split; [exact sorts|]. apply normal_form_eqb_sym. exact types.
Qed.

Lemma neutral_result_cache_constraints Γ t A nA s
    (hA : deep_type_whnf Σ Γ A nA s)
    (head : computed_neutral (Σ := Σ) Γ t) :
  typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
  (normal_sort_eqb Σ s head.(neutral_sort) = true) ×
  (normal_form_eqb Σ nA head.(neutral_type_form) = true).
Proof.
  intros typed sorted.
  destruct (PCUICComputationalNormalCertification.ComputationalCertification.computational_derivation_certification
    wfΣ hInj head.(neutral_derivation) _ typed) as [inferred [inferredSorted certified]].
  destruct (computed_type_cache_agreement Γ t _ _ _ _ _ _ _ _
    (lift_computed_type Γ _ _ _ hA)
    (lift_computed_type Γ _ _ _ head.(neutral_type_derivation))
    typed inferred sorted inferredSorted) as [types sorts].
  exact (sorts, types).
Qed.
End CacheComparison.

Section WorkerSuccess.
Context {cf : checker_flags} {Σ : global_env_ext}.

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
    Γ na sa sb A B f a nf Tf S nTf hf hTf
    (original : whne Σ Γ (tApp na sa sb A B f a))
    nA (hA : deep_type Σ Γ A nA sa)
    nB (hB : deep_type Σ (Γ ,, vass na sa A) B nB sb)
    narg (harg : deep_normal Σ Γ a narg A nA sa)
    nresult (hresult : deep_type Σ Γ (subst0 [a] B) nresult sb) :
  original_neutral worker Γ (tApp na sa sb A B f a) = Some original ->
  isFixApp f = false -> isSortRel sa na.(binder_relevance) ->
  worker (task_neutral Γ f (Sort.sort_of_product sa sb)) =
    Some {| neutral_form := nf; neutral_type := Tf; neutral_sort := S;
      neutral_type_form := nTf; neutral_derivation := hf;
      neutral_type_derivation := hTf |} ->
  ({na' : aname & {sa' : sort & {sb' : sort & {A' : term & {B' : term &
    Tf = tProd na' sa' sb' A' B'}}}}}) ->
  normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true ->
  worker (task_type Γ A sa) = Some (existT _ nA hA) ->
  worker (task_type (Γ ,, vass na sa A) B sb) = Some (existT _ nB hB) ->
  normal_form_eqb Σ nTf (nfProd na.(binder_relevance) sa sb nA nB) = true ->
  worker (task_term Γ a A nA sa hA) = Some (existT _ narg harg) ->
  worker (task_type Γ (subst0 [a] B) sb) = Some (existT _ nresult hresult) ->
  normalize_application_neutral worker Γ na sa sb A B f a <> None.
Proof.
  intros source notfix relevant function [na' [sa' [sb' [A' [B' shape]]]]]
    sorts domain codomain types argument result. subst Tf.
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
    intro typeWitness. rw argument.
    unfold finish_neutral. rw result. discriminate.
Qed.
End WorkerSuccess.

Section ApplicationCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hInj : Property1 Σ) (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma normalize_application_neutral_typed_success
    (worker : normalization_worker (Σ := Σ)) Γ na sa sb A B f a
    (original : whne Σ Γ (tApp na sa sb A B f a))
    (head : computed_neutral (Σ := Σ) Γ f)
    nA (hA : deep_type Σ Γ A nA sa)
    nB (hB : deep_type Σ (Γ ,, vass na sa A) B nB sb)
    narg (harg : deep_normal Σ Γ a narg A nA sa)
    nresult (hresult : deep_type Σ Γ (subst0 [a] B) nresult sb) :
  isFixApp f = false -> isSortRel sa na.(binder_relevance) ->
  typing Σ Γ f (tProd na sa sb A B) ->
  typing Σ Γ (tProd na sa sb A B) (tSort (Sort.sort_of_product sa sb)) ->
  original_neutral worker Γ (tApp na sa sb A B f a) = Some original ->
  worker (task_neutral Γ f (Sort.sort_of_product sa sb)) = Some head ->
  worker (task_type Γ A sa) = Some (existT _ nA hA) ->
  worker (task_type (Γ ,, vass na sa A) B sb) = Some (existT _ nB hB) ->
  worker (task_term Γ a A nA sa hA) = Some (existT _ narg harg) ->
  worker (task_type Γ (subst0 [a] B) sb) = Some (existT _ nresult hresult) ->
  normalize_application_neutral worker Γ na sa sb A B f a <> None.
Proof.
  intros notfix relevant typed sorted source function domain codomain argument result.
  destruct (neutral_application_cache_constraints wfΣ hNorm hInj hComparison
    Γ na sa sb A B f nA nB hA hB head relevant typed sorted)
    as [shape [sorts types]].
  destruct head as [nf Tf S nTf hf hTf]. cbn in shape, sorts, types.
  eapply normalize_application_neutral_success;
    [exact source|exact notfix|exact relevant|exact function|exact shape|
     exact sorts|exact domain|exact codomain|exact types|exact argument|exact result].
Qed.

Context (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

(** Fuel preservation keeps the exact domain certificate supplied to the
    argument task when the independent bounds are combined. *)
Lemma run_neutral_application_from_bounds
    sourceFuel functionFuel domainFuel codomainFuel argumentFuel resultFuel
    Γ na sa sb A B f a hint
    (original : whne Σ Γ (tApp na sa sb A B f a))
    (sourceHead : computed_head (Σ := Σ) Γ (tApp na sa sb A B f a))
    (head : computed_neutral (Σ := Σ) Γ f)
    nA (hA : deep_type Σ Γ A nA sa)
    nB (hB : deep_type Σ (Γ ,, vass na sa A) B nB sb)
    narg (harg : deep_normal Σ Γ a narg A nA sa)
    nresult (hresult : deep_type Σ Γ (subst0 [a] B) nresult sb) :
  isFixApp f = false -> isSortRel sa na.(binder_relevance) ->
  typing Σ Γ f (tProd na sa sb A B) ->
  typing Σ Γ (tProd na sa sb A B) (tSort (Sort.sort_of_product sa sb)) ->
  run_normalization (sq wfΣ) guards sourceFuel
    (task_head Γ (tApp na sa sb A B f a)) = Some sourceHead ->
  run_normalization (sq wfΣ) guards functionFuel
    (task_neutral Γ f (Sort.sort_of_product sa sb)) = Some head ->
  run_normalization (sq wfΣ) guards domainFuel (task_type Γ A sa) = Some (existT _ nA hA) ->
  run_normalization (sq wfΣ) guards codomainFuel
    (task_type (Γ ,, vass na sa A) B sb) = Some (existT _ nB hB) ->
  run_normalization (sq wfΣ) guards argumentFuel
    (task_term Γ a A nA sa hA) = Some (existT _ narg harg) ->
  run_normalization (sq wfΣ) guards resultFuel
    (task_type Γ (subst0 [a] B) sb) = Some (existT _ nresult hresult) ->
  {fuel : nat & run_normalization (sq wfΣ) guards fuel
    (task_neutral Γ (tApp na sa sb A B f a) hint) <> None}.
Proof.
  intros notfix relevant typed sorted source function domain codomain argument result.
  destruct (run_original_neutral_complete wfΣ guards sourceFuel Γ
    (tApp na sa sb A B f a) sourceHead original source) as [sourceNeutral sourceCache].
  pose (fuel := (sourceFuel + functionFuel + domainFuel + codomainFuel + argumentFuel + resultFuel)%nat).
  assert (source' : original_neutral (run_normalization (sq wfΣ) guards fuel)
    Γ (tApp na sa sb A B f a) = Some sourceNeutral).
  { eapply original_neutral_extends; [|exact sourceCache].
    apply run_normalization_extends. unfold fuel. lia. }
  assert (function' : run_normalization (sq wfΣ) guards fuel
    (task_neutral Γ f (Sort.sort_of_product sa sb)) = Some head).
  { exact (run_normalization_extends wfΣ guards functionFuel fuel
      ltac:(unfold fuel; lia) _ _ function). }
  assert (domain' : run_normalization (sq wfΣ) guards fuel
    (task_type Γ A sa) = Some (existT _ nA hA)).
  { exact (run_normalization_extends wfΣ guards domainFuel fuel
      ltac:(unfold fuel; lia) _ _ domain). }
  assert (codomain' : run_normalization (sq wfΣ) guards fuel
    (task_type (Γ ,, vass na sa A) B sb) = Some (existT _ nB hB)).
  { exact (run_normalization_extends wfΣ guards codomainFuel fuel
      ltac:(unfold fuel; lia) _ _ codomain). }
  assert (argument' : run_normalization (sq wfΣ) guards fuel
    (task_term Γ a A nA sa hA) = Some (existT _ narg harg)).
  { exact (run_normalization_extends wfΣ guards argumentFuel fuel
      ltac:(unfold fuel; lia) _ _ argument). }
  assert (result' : run_normalization (sq wfΣ) guards fuel
    (task_type Γ (subst0 [a] B) sb) = Some (existT _ nresult hresult)).
  { exact (run_normalization_extends wfΣ guards resultFuel fuel
      ltac:(unfold fuel; lia) _ _ result). }
  exists (S fuel).
  assert (notfixapp : isFixApp (tApp na sa sb A B f a) = false).
  { unfold isFixApp. rw (head_tapp (mk_app_annot na sa sb A B a) f). exact notfix. }
  change (normalize_neutral guards (run_normalization (sq wfΣ) guards fuel)
    Γ (tApp na sa sb A B f a) hint <> None).
  unfold normalize_neutral. rw notfixapp.
  eapply normalize_application_neutral_typed_success;
    [exact notfix|exact relevant|exact typed|exact sorted|exact source'|
     exact function'|exact domain'|exact codomain'|exact argument'|exact result'].
Qed.
End ApplicationCompleteness.

Section SpineCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hInj : Property1 Σ) (hComparison : DeclarativeComparisonInjectivity Σ).

(** A spine may start at a let-headed declaration type. Typing uniqueness
    compares that incoming type with the stored product without requiring
    them to be syntactically identical. *)
Lemma normalize_spine_typed_success (worker : normalization_worker (Σ := Σ))
    Γ h T a args hint r
    nT (hT : deep_type Σ Γ T nT (Sort.sort_of_product a.(aa_sdom) a.(aa_scod)))
    nA (hA : deep_type Σ Γ a.(aa_dom) nA a.(aa_sdom))
    nB (hB : deep_type Σ (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom))
      a.(aa_cod) nB a.(aa_scod))
    narg (harg : deep_normal Σ Γ a.(aa_arg) narg a.(aa_dom) nA a.(aa_sdom))
    nargs T' (tail : deep_spine Σ Γ
      (tApp a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) h a.(aa_arg))
      (subst0 [a.(aa_arg)] a.(aa_cod)) args nargs T') :
  isSortRel a.(aa_sdom) a.(aa_name).(binder_relevance) ->
  typing Σ Γ h T ->
  typing Σ Γ h (tProd a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod)) ->
  typing Σ Γ T (tSort r) ->
  typing Σ Γ (tProd a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod))
    (tSort (Sort.sort_of_product a.(aa_sdom) a.(aa_scod))) ->
  worker (task_type Γ T (Sort.sort_of_product a.(aa_sdom) a.(aa_scod))) =
    Some (existT _ nT hT) ->
  worker (task_type Γ a.(aa_dom) a.(aa_sdom)) = Some (existT _ nA hA) ->
  worker (task_type (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom))
    a.(aa_cod) a.(aa_scod)) = Some (existT _ nB hB) ->
  worker (task_term Γ a.(aa_arg) a.(aa_dom) nA a.(aa_sdom) hA) =
    Some (existT _ narg harg) ->
  worker (task_spine Γ
    (tApp a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) h a.(aa_arg))
    (subst0 [a.(aa_arg)] a.(aa_cod)) args hint) =
    Some (existT _ nargs (existT _ T' tail)) ->
  normalize_spine worker Γ h T (a :: args) hint <> None.
Proof.
  intros relevant typed stored sorted sortedProduct incoming domain codomain argument rest.
  pose (product := dn_type_prod Σ Γ a.(aa_name) a.(aa_sdom) a.(aa_scod)
    a.(aa_dom) a.(aa_cod) (Sort.sort_of_product a.(aa_sdom) a.(aa_scod))
    nA nB (typing_wf_sort wfΣ sortedProduct) relevant
    (normal_sort_eqb_refl Σ (Sort.sort_of_product a.(aa_sdom) a.(aa_scod))) hA hB).
  destruct (computed_type_cache_agreement wfΣ hNorm hInj hComparison
    Γ h _ _ _ _ _ _ _ _ hT (lift_computed_type Γ _ _ _ product)
    typed stored sorted sortedProduct) as [types sorts].
  cbn [normalize_spine].
  destruct (Classes.eq_dec (relevance_of_sort a.(aa_sdom)) a.(aa_name).(binder_relevance))
    as [valid|invalid]; [|contradiction].
  rw incoming domain codomain.
  apply verified_not_none; [exact types|].
  intro typeWitness. rw argument rest. discriminate.
Qed.
End SpineCompleteness.

Section NeutralResultCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hInj : Property1 Σ) (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma non_eta_type_complete Γ A nA s (hA : deep_type_whnf Σ Γ A nA s) :
  (match A with tProd _ _ _ _ _ => False | _ => True end) ->
  (forall i u args md id, A = tInd i u args ->
    declared_inductive Σ i md id -> eta_record id = false) ->
  non_eta_type (sq wfΣ) A <> None.
Proof.
  intros nonproduct nonrecord.
  destruct A; cbn [non_eta_type] in *; try contradiction; try discriminate.
  depelim hA.
  - assert (lookup : lookup_inductive Σ ind = Some (mdecl, idecl)).
    { apply declared_inductive_lookup_gen.
      exact (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d). }
    lazymatch goal with |- ?F ?witness <> None =>
      let abstracted := eval pattern (lookup_inductive Σ ind) at 1 in F in
      lazymatch abstracted with ?fn ?input =>
        eapply observed_not_none with (next := fn) (observed := Some (mdecl, idecl));
        [exact lookup|intro lookupEvidence]
      end
    end.
    cbn.
    apply verified_not_none.
    + apply negb_true_iff. exact (nonrecord ind ui args mdecl idecl eq_refl d).
    + intro witness. discriminate.
  - exfalso.
    match goal with neutral : normal_derivation _ (nj_whne _ (tInd _ _ _)) |- _ =>
      pose proof (PCUICDeepNormalDeterminism.whne_not_value_former _ _ neutral) as invalid;
      discriminate invalid
    end.
Qed.

Lemma normalize_term_neutral_typed_success
    (worker : normalization_worker (Σ := Σ)) Γ t A nA s
    (hA : deep_type_whnf Σ Γ A nA s)
    (head : computed_neutral (Σ := Σ) Γ t) :
  typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
  (match A with tProd _ _ _ _ _ => False | _ => True end) ->
  (forall i u args md id, A = tInd i u args ->
    declared_inductive Σ i md id -> eta_record id = false) ->
  worker (task_neutral Γ t s) = Some head ->
  normalize_term_neutral (sq wfΣ) worker Γ t A nA s hA <> None.
Proof.
  intros typed sorted nonproduct nonrecord neutral.
  pose proof (non_eta_type_complete Γ A nA s hA nonproduct nonrecord) as noneta.
  destruct (neutral_result_cache_constraints wfΣ hNorm hInj hComparison
    Γ t A nA s hA head typed sorted) as [sorts types].
  destruct head as [n T S nT hn hT]. cbn in sorts, types.
  unfold normalize_term_neutral.
  destruct (non_eta_type (sq wfΣ) A) as [[nonproduct' nonrecord']|]; [|contradiction].
  rw neutral.
  apply verified_not_none; [exact sorts|].
  intro sortWitness.
  apply verified_not_none; [exact types|].
  intro typeWitness. discriminate.
Qed.
End NeutralResultCompleteness.

Section NeutralHeadCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hInj : Property1 Σ) (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma transport_option_not_none {I : Type} (P : I -> Type) x y
    (same : x = y) (input : option (P y)) :
  input <> None -> eq_rect_r (fun i => option (P i)) input same <> None.
Proof. destruct same. exact (fun success => success). Qed.

(** Dispatching a neutral term at a non-eta type adds no recursive calls
    beyond the neutral computation itself. *)
Lemma normalize_term_head_neutral_typed_success
    (worker : normalization_worker (Σ := Σ)) Γ t A nA s
    (hA : deep_type_whnf Σ Γ A nA s) (normal : whnf Σ Γ t)
    (result : computed_neutral (Σ := Σ) Γ t) :
  whne Σ Γ t ->
  typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
  (match A with tProd _ _ _ _ _ => False | _ => True end) ->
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
    lazymatch goal with |- ?F ?witness <> None =>
      let abstracted := eval pattern (eta_record idecl) at 1 in F in
      lazymatch abstracted with ?fn ?input =>
        eapply observed_not_none with (next := fn) (observed := false);
        [exact (nonrecord i u args mdecl idecl eq_refl d)|intro eta]
      end
    end.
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
      lazymatch goal with |- ?F ?witness <> None =>
        let abstracted := eval pattern (decompose_app term) at 1 in F in
        lazymatch abstracted with ?fn ?input =>
          eapply observed_not_none with (next := fn) (observed := (head, arguments));
          [exact parts|intro same]
        end
      end
    end.
    all: cbn beta iota zeta.
    all: apply (@transport_option_not_none term
      (fun t0 => {n : normal_form & deep_normal_whnf Σ Γ t0 n
        (tInd i u args) (nfInd i (normal_instance u) nargs) s}) _ _ same).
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
Qed.
End NeutralHeadCompleteness.

Section ComputationalTypeTerms.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ).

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
  - eapply dn_type_ind; [exact d|exact c|exact valid| |exact cert].
    eapply (normal_sort_eqb_trans Σ requested s _);
      [apply normal_sort_eqb_sym; exact equal|eassumption].
  - eapply dn_type_neutral;
      [exact valid|exact e|exact cert1|exact cert2|].
    eapply (normal_sort_eqb_trans Σ requested s _);
      [apply normal_sort_eqb_sym; exact equal|exact e0].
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

(** A type's computational certificate also certifies its normal form as
    a term at its sort. Source typing supplies the inferred sort's validity
    in the neutral case. No normalization-existence hypothesis is used. *)
Lemma computational_type_whnf_as_sort_term Γ A n s
    (cert : deep_type_whnf Σ Γ A n s) r :
  typing Σ Γ A (tSort r) ->
  deep_normal_whnf Σ Γ A n (tSort s) (nfSort s) (Sort.super s).
Proof.
  intro typed.
  pose proof (computed_type_sort_wf _ cert) as sorted.
  pose (target := dn_type_sort Σ Γ s (Sort.super s) sorted
    (wf_sort_super sorted) (normal_sort_eqb_refl Σ (Sort.super s))).
  depelim cert.
  - exact (dn_normal_sort Σ Γ s0 s (Sort.super s) w target e).
  - eapply dn_normal_prod; eassumption.
  - eapply dn_normal_ind; eassumption.
  - destruct (PCUICComputationalNormalCertification.ComputationalCertification.computational_derivation_certification
      wfΣ hInj cert2 (tSort r) typed) as [inferred [inferredSort certified]].
    pose proof (conv_boundary_Sort_wf inferredSort) as valid.
    pose (inferredType := dn_type_sort Σ Γ s' S valid
      (typing_wf_sort wfΣ inferredSort) e).
    assert (sorts : normal_sort_eqb Σ (Sort.super s) S = true).
    { eapply (normal_sort_eqb_trans Σ (Sort.super s) (Sort.super s') S).
      - apply normal_sort_eqb_spec, compare_sort_super'.
        apply normal_sort_eqb_spec. exact e0.
      - apply normal_sort_eqb_sym. exact e. }
    eapply dn_normal_neutral;
      [exact sorts|exact target|exact I| |exact cert2|
       exact (lift_computed_type Γ _ _ _ inferredType)|].
    + intros ind u args md id impossible. discriminate impossible.
    + exact e0.
Defined.

Lemma computational_type_as_sort_term Γ A n s
    (cert : deep_type Σ Γ A n s) r :
  typing Σ Γ A (tSort r) ->
  deep_normal Σ Γ A n (tSort s) (nfSort s) (Sort.super s).
Proof.
  intro typed. depelim cert.
  pose proof (PCUICComputationalNormalCertification.ComputationalCertification.computation_type_red_sound
    wfΣ hInj cert1 typed) as [headTyped conversion].
  pose proof (computational_type_whnf_as_sort_term _ _ _ _ cert2 r headTyped)
    as headTerm.
  depelim cert1.
  eapply dn_normal_red.
  - exact (dn_red_type Σ Γ (tSort s) (tSort s) (Sort.super s)
      (dn_red_refl Σ Γ (tSort s)) (dn_whnf_sort Σ Γ s)).
  - exact (dn_red_term Σ Γ A A' (tSort s) (Sort.super s) cert1_1 cert1_2).
  - exact headTerm.
  - destruct s; reflexivity.
Defined.
End ComputationalTypeTerms.
