(* Distributed under the terms of the MIT license. *)
(** * Completeness of annotation search components *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping
  PCUICWfUniverses PCUICClosedTyp PCUICConversionChain PCUICCtxInst.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComplete PCUICComputationalNormalComparison
  PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView
  TemplateBidirectional TemplateAnnotationSearch.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Local Abbreviation whnf := PCUICDeepNormal.whnf.
Local Abbreviation whred := PCUICDeepNormal.whred.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section HeadCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (normalize : normalization_function (Σ := Σ)).

Lemma normalize_assigned_head_whnf {Γ t A} (ht : typing Σ Γ t A) :
  whnf Σ Γ (normalize_assigned_head wfΣ normalize ht).π1.
Proof.
  unfold normalize_assigned_head.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) ht) as [s hA].
  cbn.
  match goal with
  | |- context [normal_head ?h ?nonproof] => destruct (normal_head h nonproof) as [u [red normal]]
  end.
  exact normal.
Qed.

Lemma certified_type_head_whnf fuel {Γ t A} (ht : typing Σ Γ t A) :
  whnf Σ Γ (certified_type_head wfΣ normalize fuel ht).π1.
Proof.
  unfold certified_type_head.
  destruct (reduce_head (Σ := Σ) fuel Γ A) as [u red].
  destruct u; cbn; try apply normalize_assigned_head_whnf.
  - apply PCUICDeepNormal.dn_whnf_sort.
  - apply PCUICDeepNormal.dn_whnf_prod.
  - apply PCUICDeepNormal.dn_whnf_ind.
Qed.
End HeadCompleteness.

Section ConversionChains.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** Conversion-only type changes let a heterogeneous uniqueness chain be
    compared at any assigned sort of its first endpoint. *)
Lemma chain_conversion_at_sort {Γ A B s} (ch : Chain Σ Γ A B)
    (hA : typing Σ Γ A (tSort s)) : cumulSpec0 typing Σ Γ Conv A B (tSort s).
Proof.
  induction ch as [A|A B C [r conv] tail ih] in hA |- *.
  - now apply cumul_Refl.
  - pose proof (hAr := (cumul_typing wfΣ Γ Conv A B (tSort r) conv).1).
    pose proof (conv' := retype_conv_at_sorts wfΣ hAr hA Conv A B conv).
    eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) hA)|exact conv'|].
    apply ih. exact (cumul_typing wfΣ Γ Conv A B (tSort s) conv').2.
Qed.
End ConversionChains.

Section SortCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (normalize : normalization_function (Σ := Σ)).

(** Every weak-head type inferred for a term known to inhabit a universe is
    itself a universe. Conversion chains can pass through different sorts. *)
Lemma inferred_sort_head {Γ t A s X}
    (ht : typing Σ Γ t A) (hs : typing Σ Γ t (tSort s))
    (red : whred Σ Γ A X) (normal : whnf Σ Γ X) :
    {sx : sort & (X = tSort sx) * compare_sort Σ Conv s sx}.
Proof.
  pose proof (hX := transport_reduced_type wfΣ hInj ht red).
  pose proof (hS := type_Sort Σ Γ s (typing_wf_local hs) (typing_wf_sort wfΣ hs)).
  assert (start : sort_reach (Σ := Σ) Γ s (tSort s)).
  { exists s, (Sort.super s). split; [split|reflexivity].
    - exact hS.
    - now apply cumul_Refl. }
  destruct (chain_sort_reach wfΣ hNorm hInj start (typing_unique wfΣ Γ t _ _ hs hX))
    as [mid [r [[hXs conv] equal]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hX) as [rX hXX].
  pose proof (cnormal := ComputationalCertification.computational_derivation_certification wfΣ hInj normal _ hXX).
  destruct (whnf_conv_sort wfΣ hInj cnormal (cumul_Sym typing Σ Γ Conv X (tSort mid) (tSort r) conv))
    as [sx [head equal']].
  exists sx. split; [exact head|]. etransitivity; eassumption.
Qed.
Lemma certified_reader_sort_complete fuel {Γ t s} reading correct
    (nonempty : {T & reading = Some T}) (hs : typing Σ Γ t (tSort s)) :
    {result & (certified_reader_sort wfΣ hInj normalize fuel (Γ := Γ) (t := t) reading correct = Some result) *
      compare_sort Σ Conv s result.π1}.
Proof.
  destruct nonempty as [T ->].
  unfold certified_reader_sort.
  pose proof (normal := certified_type_head_whnf wfΣ normalize fuel (correct T eq_refl)).
  destruct (certified_type_head wfΣ normalize fuel (correct T eq_refl)) as [X red] eqn:head.
  cbn in normal.
  destruct (inferred_sort_head (correct T eq_refl) hs red normal) as [sx [shape equal]].
  subst X. eexists. split; [reflexivity|exact equal].
Qed.

(** Sort reading succeeds for every well-typed assigned type; a different
    syntactic universe presentation is accepted through sort comparison. *)
Theorem computed_assigned_sort_complete fuel {Γ t A s}
    (ht : typing Σ Γ t A) (hA : typing Σ Γ A (tSort s)) :
    {result & (computed_assigned_sort wfΣ hInj normalize fuel ht = Some result) *
      compare_sort Σ Conv s result.π1}.
Proof.
  unfold computed_assigned_sort. apply certified_reader_sort_complete; [|exact hA].
  destruct (principal_type_complete wfΣ hA) as [T [lookup typed]].
  now exists T.
Qed.
End SortCompleteness.




Lemma when_verified_complete {X : Type} {property : X -> Type} test next (enabled : test = true)
    (complete : forall valid, {result : X & (next valid = Some result) * property result}) :
    {result : X & (when_verified test next = Some result) * property result}.
Proof. destruct test; [exact (complete eq_refl)|discriminate enabled]. Qed.

Lemma when_verified_success {X : Type} test next (enabled : test = true)
    (complete : forall valid, {result : X & next valid = Some result}) :
    {result : X & when_verified test next = Some result}.
Proof. destruct test; [exact (complete eq_refl)|discriminate enabled]. Qed.

Section HeadAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (normalize : normalization_function (Σ := Σ)).

(** Uniqueness aligns the two assigned types at the declared type's sort.
    Property 1 then identifies their weak-head constructors. *)
Lemma inferred_type_head_agreement {Γ t I E X}
    (inferred : typing Σ Γ t I) (assigned : typing Σ Γ t E)
    (red : whred Σ Γ I X) (normal : whnf Σ Γ X)
    (expected_normal : whnf Σ Γ E) : deep_type_ctor_agree Σ Γ Conv E X.
Proof.
  pose proof (hX := transport_reduced_type wfΣ hInj inferred red).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) assigned) as [s hE].
  pose proof (conv := chain_conversion_at_sort wfΣ
    (typing_unique wfΣ Γ t E X assigned hX) hE).
  pose proof (hXs := (cumul_typing wfΣ Γ Conv E X (tSort s) conv).2).
  exact (hInj Γ Conv E X s s s
    (ComputationalCertification.computational_derivation_certification wfΣ hInj expected_normal _ hE)
    (ComputationalCertification.computational_derivation_certification wfΣ hInj normal _ hXs)
    hE hXs conv).
Qed.

(** A function's inferred head is a product even if its initially inferred
    type differs from the product supplied by declarative typing. *)
Lemma inferred_product_head {Γ t I na sA sB A B X}
    (inferred : typing Σ Γ t I)
    (assigned : typing Σ Γ t (tProd na sA sB A B))
    (red : whred Σ Γ I X) (normal : whnf Σ Γ X) :
    {na' & {sA' & {sB' & {A' & {B' & X = tProd na' sA' sB' A' B'}}}}}.
Proof.
  pose proof (agreement := inferred_type_head_agreement inferred assigned red normal
    (PCUICDeepNormal.dn_whnf_prod Σ Γ na sA sB A B)).
  destruct (deep_product_agreement_left agreement) as [na' [sA' [sB' [A' [B' [shape rest]]]]]].
  now exists na', sA', sB', A', B'.
Qed.

Theorem expose_product_complete fuel {Γ raw na sA sB A B}
    (inferred : inferred_term (Σ := Σ) Γ raw)
    (assigned : typing Σ Γ inferred.π1 (tProd na sA sB A B)) :
    {result & expose_product wfΣ hInj normalize fuel inferred = Some result}.
Proof.
  destruct inferred as [t [I [ht readback]]]. cbn in assigned |- *.
  unfold expose_product.
  pose proof (normal := certified_type_head_whnf wfΣ normalize fuel ht).
  destruct (certified_type_head wfΣ normalize fuel ht) as [X red]. cbn in normal.
  destruct (inferred_product_head ht assigned red normal) as [na' [sA' [sB' [A' [B' shape]]]]].
  subst X. eexists. reflexivity.
Qed.

Theorem expose_sort_complete fuel {Γ raw s}
    (inferred : inferred_term (Σ := Σ) Γ raw)
    (assigned : typing Σ Γ inferred.π1 (tSort s)) :
    {result & (expose_sort wfΣ hInj normalize fuel inferred = Some result) *
      (result.π1 = inferred.π1)}.
Proof.
  destruct inferred as [t [I [ht readback]]]. cbn in assigned |- *.
  unfold expose_sort.
  pose proof (normal := certified_type_head_whnf wfΣ normalize fuel ht).
  destruct (certified_type_head wfΣ normalize fuel ht) as [X red]. cbn in normal.
  pose proof (agreement := inferred_type_head_agreement ht assigned red normal
    (PCUICDeepNormal.dn_whnf_sort Σ Γ s)).
  depelim agreement.
  - eexists. split; reflexivity.
  - exfalso. now eapply deep_whne_not_sort.
Qed.
End HeadAgreement.

Section CheckingCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat).

(** A check cannot reject an inferred term that also inhabits the expected
    type. Its annotations are retained through type conversion. *)
Theorem check_inferred_complete {Γ raw A s}
    (expected : typing Σ Γ A (tSort s)) (inferred : inferred_term (Σ := Σ) Γ raw)
    (assigned : typing Σ Γ inferred.π1 A) :
    {result & (check_inferred wfΣ hInj hNorm hApp normalize conversion_budget head_fuel expected inferred = Some result) *
      (result.π1 = inferred.π1)}.
Proof.
  destruct inferred as [t [I [ht readback]]].
  cbn in assigned |- *.
  pose proof (cAI := chain_conversion_at_sort wfΣ (typing_unique wfΣ Γ t A I assigned ht) expected).
  pose proof (hI := (cumul_typing wfΣ Γ Conv A I (tSort s) cAI).2).
  pose proof (cIA := cumul_Sym typing Σ Γ Conv A I (tSort s) cAI).
  unfold check_inferred.
  destruct (Classes.eq_dec I A) as [same|different].
  - eexists. split; reflexivity.
  - destruct (computed_assigned_sort wfΣ hInj normalize head_fuel ht) as [[sI hI']|] eqn:sorted.
    + assert (equal : normal_sort_eqb Σ sI s = true).
      { apply normal_sort_eqb_spec. exact (sort_of_type_unique wfΣ hNorm hInj hI' hI). }
      apply when_verified_complete; [exact equal|]. intro sorts.
      destruct (isconv_term_view wfΣ hInj hNorm hApp conversion_budget normalize
        (align_type_sort wfΣ hI' (typing_wf_sort wfΣ expected) sorts) expected)
        as [conv|error no].
      * eexists. split; reflexivity.
      * exfalso. exact (no cIA).
    + destruct (computed_assigned_sort_complete wfΣ hInj hNorm normalize head_fuel ht hI)
        as [result [success comparable]].
      rw sorted in success. discriminate success.
Qed.
End CheckingCompleteness.

Section MetadataCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat).

Lemma check_metadata_inferred_complete {Γ t A s}
    (expected : typing Σ Γ A (tSort s)) (inferred : metadata_result (Σ := Σ) Γ t)
    (assigned : typing Σ Γ t A) :
    {result & check_metadata_inferred wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      expected inferred = Some result}.
Proof.
  destruct inferred as [I ht]. unfold check_metadata_inferred.
  destruct (check_inferred_complete wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    expected (existT _ t (existT _ I (ht, TemplateBidirectional.adapt_refl _))) assigned)
    as [result [success same]].
  rw success. destruct result as [t' [ht' readback]]. cbn in same.
  destruct (Classes.eq_dec t' t) as [equal|different].
  - eexists. reflexivity.
  - contradiction.
Qed.

Context (validate : forall Γ, wf_local Σ Γ -> forall t, option (metadata_result (Σ := Σ) Γ t)).

Lemma sort_metadata_complete {Γ t s} (hw : wf_local Σ Γ)
    (assigned : typing Σ Γ t (tSort s))
    (validated : {result & validate Γ hw t = Some result}) :
    {result & (sort_metadata wfΣ hInj normalize head_fuel validate Γ hw t = Some result) *
      compare_sort Σ Conv s result.π1}.
Proof.
  destruct validated as [[I ht] success]. unfold sort_metadata. rw success.
  pose proof (normal := certified_type_head_whnf wfΣ normalize head_fuel ht).
  destruct (certified_type_head wfΣ normalize head_fuel ht) as [X red]. cbn in normal.
  destruct (inferred_sort_head wfΣ hInj hNorm ht assigned red normal) as [sx [shape equal]].
  subst X. eexists. split; [reflexivity|exact equal].
Qed.

Lemma sort_metadata_at_complete {Γ t s} (hw : wf_local Σ Γ)
    (assigned : typing Σ Γ t (tSort s))
    (validated : {result & validate Γ hw t = Some result}) :
    {result & sort_metadata_at wfΣ hInj normalize head_fuel validate Γ hw t s = Some result}.
Proof.
  destruct (sort_metadata_complete hw assigned validated) as [[s' ht] [success equal]].
  unfold sort_metadata_at. rw success.
  destruct (Classes.eq_dec s' s) as [same|different].
  - eexists. reflexivity.
  - destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [valid|invalid].
    + apply when_verified_success.
      * apply normal_sort_eqb_spec. now symmetry.
      * intro verified. eexists. reflexivity.
    + exfalso. exact (invalid (typing_wf_sort wfΣ assigned)).
Qed.

Lemma check_metadata_complete {Γ t A s} (hw : wf_local Σ Γ)
    (expected : typing Σ Γ A (tSort s)) (assigned : typing Σ Γ t A)
    (type_validated : {result & validate Γ hw A = Some result})
    (term_validated : {result & validate Γ hw t = Some result}) :
    {result & check_metadata wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      validate Γ hw t A = Some result}.
Proof.
  destruct (sort_metadata_complete hw expected type_validated) as [[s' hA] [success equal]].
  destruct term_validated as [inferred checked]. unfold check_metadata. rw success checked.
  exact (check_metadata_inferred_complete hA inferred assigned).
Qed.
End MetadataCompleteness.

Section TelescopeCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat).
Context (validate : forall Γ, wf_local Σ Γ -> forall t, option (metadata_result (Σ := Σ) Γ t)).
Definition validation_available Γ t : Type :=
  forall hw : wf_local Σ Γ, {result & validate Γ hw t = Some result}.
Definition judgment_validation_ready Γ (j : judgment) : Type :=
  validation_available Γ j.(j_typ) *
    option_default (validation_available Γ) j.(j_term) unit.

(** Context checking adds no completeness assumption beyond the checks of
    the types and bodies of its declarations. *)
Lemma validate_context_complete Γ (hwΓ : wf_local Σ Γ) Δ
    (hw : wf_local Σ (Γ ,,, Δ))
    (ready : All_local_rel judgment_validation_ready Γ Δ) :
    {result & validate_context wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      validate Γ hwΓ Δ = Some result}.
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in hw, ready |- *.
  - eexists. reflexivity.
  - destruct (All_local_rel_tip ready) as [tail [type_ready body_ready]].
    destruct (All_local_env_tip hw) as [hwΔ [hb [s [hA [equal rel]]]]].
    cbn in equal, rel. subst s.
    destruct (ih hwΔ tail) as [checked success]. cbn [validate_context]. rw success.
    destruct (sort_metadata_at_complete wfΣ hInj hNorm normalize head_fuel validate checked hA
      (type_ready checked)) as [sorted sorting]. rw sorting.
    destruct (Classes.eq_dec (relevance_of_sort sd) (binder_relevance na)) as [same|different];
      [|contradiction].
    destruct (body_ready checked) as [inferred accepted]. rw accepted.
    destruct (check_metadata_inferred_complete wfΣ hInj hNorm hApp normalize conversion_budget
      head_fuel sorted inferred hb) as [body success_body]. rw success_body.
    eexists. reflexivity.
  - destruct (All_local_rel_tip ready) as [tail [type_ready unused_ready]].
    destruct (All_local_env_tip hw) as [hwΔ [unused [s [hA [equal rel]]]]].
    cbn in equal, rel. subst s.
    destruct (ih hwΔ tail) as [checked success]. cbn [validate_context]. rw success.
    destruct (sort_metadata_at_complete wfΣ hInj hNorm normalize head_fuel validate checked hA
      (type_ready checked)) as [sorted sorting]. rw sorting.
    destruct (Classes.eq_dec (relevance_of_sort sd) (binder_relevance na)) as [same|different];
      [|contradiction].
    eexists. reflexivity.
Qed.

(** A telescope walk succeeds with one unit of fuel per declaration,
    including declarations of local definitions. *)
Lemma validate_arguments_complete Γ (hwΓ : wf_local Σ Γ) Δ args
    (typed : ctx_inst (typing Σ) Γ args Δ) fuel
    (enough : #|Δ| <= fuel) (hwΔ : wf_local Σ (Γ ,,, List.rev Δ))
    (ready : All (validation_available Γ) args) :
    {result & validate_arguments wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      validate fuel Γ hwΓ Δ hwΔ args = Some result}.
Proof.
  induction typed as [|na sd A a args Δ ha tail ih|na sd b A args Δ tail ih]
    in fuel, enough, hwΔ, ready |- *.
  - destruct fuel; eexists; reflexivity.
  - depelim ready.
    destruct fuel as [|fuel]; [cbn in enough; lia|]. cbn [validate_arguments vass vdef].
    destruct (v hwΓ) as [inferred accepted]. rw accepted.
    pose (hA := unlift_TypUniv (All_local_env_tip (telescope_head hwΔ)).2).
    destruct (check_metadata_inferred_complete wfΣ hInj hNorm hApp normalize conversion_budget
      head_fuel hA inferred ha) as [argument success].
    rw success.
    assert (bound : #|subst_telescope [a] 0 Δ| <= fuel).
    { rw PCUICCtxInst.subst_telescope_length. cbn in enough. lia. }
    destruct (ih fuel bound (telescope_argument_context wfΣ hwΔ argument) ready)
      as [result succeeded].
    rw succeeded. eexists. reflexivity.
  - destruct fuel as [|fuel]; [cbn in enough; lia|]. cbn [validate_arguments vass vdef].
    assert (bound : #|subst_telescope [b] 0 Δ| <= fuel).
    { rw PCUICCtxInst.subst_telescope_length. cbn in enough. lia. }
    destruct (ih fuel bound (telescope_definition_context wfΣ hwΔ) ready)
      as [result succeeded].
    rw succeeded. eexists. reflexivity.
Qed.
End TelescopeCompleteness.

Section RecursiveMetadataCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat).
Context (validate : forall Γ, wf_local Σ Γ -> forall t, option (metadata_result (Σ := Σ) Γ t)).

Definition definition_validation_ready Γ Ξ (d : def sort term) : Type :=
  validation_available validate Γ d.(dtype) *
    (validation_available validate (Γ ,,, Ξ) (lift0 #|Ξ| d.(dtype)) *
      validation_available validate (Γ ,,, Ξ) d.(dbody)).

Lemma validate_definitions_complete Γ (hwΓ : wf_local Σ Γ) Ξ
    (hwΞ : wf_local Σ (Γ ,,, Ξ)) ds
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (bodies : All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) ds)
    (ready : All (definition_validation_ready Γ Ξ) ds) :
    {result & validate_definitions wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      validate Γ hwΓ Ξ hwΞ ds = Some result}.
Proof.
  induction ds as [|d ds ih].
  - eexists. reflexivity.
  - depelim types. depelim bodies. depelim ready.
    match goal with
    | type_info : on_def_type _ _ d, body_info : on_def_body _ _ _ d,
      available : definition_validation_ready _ _ d |- _ =>
      destruct type_info as [unused [sd [hA [equal rel]]]];
      pose proof (hb := unlift_TermTyp body_info);
      destruct available as [type_ready [lift_ready body_ready]]
    end.
    cbn in equal, rel. subst sd.
    pose proof (hA' := weakening Σ Γ Ξ _ _ wfΣ hwΞ hA).
    cbn in hA'.
    destruct (sort_metadata_at_complete wfΣ hInj hNorm normalize head_fuel validate hwΓ hA
      (type_ready hwΓ)) as [sorted sorting].
    cbn [validate_definitions]. rw sorting.
    destruct (Classes.eq_dec (relevance_of_sort (dsort d)) (binder_relevance (dname d)))
      as [same|different]; [|contradiction].
    destruct (sort_metadata_at_complete wfΣ hInj hNorm normalize head_fuel validate hwΞ hA'
      (lift_ready hwΞ)) as [lifted lift_sorted]. rw lift_sorted.
    destruct (body_ready hwΞ) as [inferred accepted]. rw accepted.
    destruct (check_metadata_inferred_complete wfΣ hInj hNorm hApp normalize conversion_budget
      head_fuel lifted inferred hb) as [checked check_success]. rw check_success.
    destruct (ih types bodies ready) as [[types' bodies'] success]. rw success.
    eexists. reflexivity.
Qed.

Definition branch_validation_ready Γ ci p md id ptm i cd br : Type :=
  let cbty := case_branch_type ci.(ci_ind) md id p br ptm i cd in
  All_local_rel (judgment_validation_ready validate) Γ cbty.1 *
    (validation_available validate (Γ ,,, cbty.1) cbty.2 *
      validation_available validate (Γ ,,, cbty.1) br.(bbody)).

Lemma validate_branches_complete Γ (hwΓ : wf_local Σ Γ) ci p ps md id ptm i cds brs
    (typed : All2i (metadata_branch_condition (Σ := Σ) Γ ci p ps md id ptm) i cds brs)
    (ready : All2i (branch_validation_ready Γ ci p md id ptm) i cds brs) :
    {result & validate_branches wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      validate Γ hwΓ ci p ps md id ptm i cds brs = Some result}.
Proof.
  induction typed as [i|i cd br cds brs condition typed ih] in ready |- *.
  - eexists. reflexivity.
  - destruct condition as [names [hw [hb hT]]].
    depelim ready.
    match goal with available : branch_validation_ready _ _ _ _ _ _ _ _ _ |- _ =>
      destruct available as [context_ready [type_ready body_ready]]
    end.
    cbn [validate_branches].
    destruct (context_names_dec (bcontext br) (cstr_branch_context ci md cd))
      as [equal|different]; [|contradiction].
    destruct (validate_context_complete wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      validate Γ hwΓ _ hw context_ready) as [checked context_success]. rw context_success.
    destruct (sort_metadata_at_complete wfΣ hInj hNorm normalize head_fuel validate checked hT
      (type_ready checked)) as [sorted sorting]. rw sorting.
    destruct (body_ready checked) as [inferred accepted]. rw accepted.
    destruct (check_metadata_inferred_complete wfΣ hInj hNorm hApp normalize conversion_budget
      head_fuel sorted inferred hb) as [body success_body]. rw success_body.
    destruct (ih ready) as [tail success]. rw success.
    eexists. reflexivity.
Qed.
End RecursiveMetadataCompleteness.

Section SearchCheckingCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (guard_decision : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

(** Once inference has recovered a term at the expected type, checking
    cannot fail. The result keeps exactly the annotations inference chose. *)
Theorem checking_after_inference_complete fuel {Γ raw A s} (hw : wf_local Σ Γ)
    (expected : typing Σ Γ A (tSort s)) inferred
    (inference : infer_template wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      guard_decision fuel Γ hw raw = Some inferred)
    (assigned : typing Σ Γ inferred.π1 A) :
    {result & (check_template wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      guard_decision fuel hw raw expected = Some result) * (result.π1 = inferred.π1)}.
Proof.
  unfold check_template. rw inference.
  exact (check_inferred_complete wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    expected inferred assigned).
Qed.
End SearchCheckingCompleteness.

(** Guard compatibility concerns only the syntactic changes allowed during
    elaboration. It neither supplies typing nor assumes search success. *)
Definition template_declaration_adaptation (d d' : Ast.Env.context_decl) : Type :=
  (TemplateBasicAst.decl_name d = TemplateBasicAst.decl_name d') *
  (template_adaptation (TemplateBasicAst.decl_type d) (TemplateBasicAst.decl_type d') *
    match TemplateBasicAst.decl_body d, TemplateBasicAst.decl_body d' with
    | Some b, Some b' => template_adaptation b b'
    | None, None => unit
    | _, _ => Empty_set
    end).

Definition template_context_adaptation := All2 template_declaration_adaptation.

Lemma template_context_adaptation_refl Γ :
    template_context_adaptation (PCUICToTemplate.trans_local Γ) (PCUICToTemplate.trans_local Γ).
Proof.
  induction Γ as [|[na [b|] A sd] Γ ih]; cbn [PCUICToTemplate.trans_local PCUICToTemplate.trans_decl].
  - constructor.
  - constructor; [|exact ih]. repeat split; try reflexivity; apply adapt_refl.
  - constructor; [|exact ih]. repeat split; try reflexivity; apply adapt_refl.
Qed.

Definition template_guard_compatibility {cf : checker_flags} (Σ : global_env_ext)
    (source_guard : FixCoFix -> Ast.Env.context -> list (TemplateBasicAst.def Ast.term) -> Type) : Type :=
  forall kind rawΓ Γ raw ds,
    template_context_adaptation rawΓ (PCUICToTemplate.trans_local Γ) ->
    All2 definition_readback raw (map translate_definition ds) ->
    source_guard kind rawΓ raw -> guard kind Σ Γ ds.

Lemma compatible_guard_decision_complete {cf : checker_flags} {Σ : global_env_ext}
    source_guard (compatible : template_guard_compatibility Σ source_guard)
    (decide : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
    kind rawΓ Γ raw ds
    (contexts : template_context_adaptation rawΓ (PCUICToTemplate.trans_local Γ))
    (definitions : All2 definition_readback raw (map translate_definition ds))
    (guarded : source_guard kind rawΓ raw) :
    {certificate & decide kind Γ ds = left certificate}.
Proof.
  destruct (decide kind Γ ds) as [certificate|rejected].
  - exists certificate. reflexivity.
  - exfalso. exact (rejected (compatible kind rawΓ Γ raw ds contexts definitions guarded)).
Qed.
