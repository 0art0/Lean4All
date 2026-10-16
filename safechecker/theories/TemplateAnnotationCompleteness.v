(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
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
From MetaRocq.SafeChecker Require Import PCUICSafeConversionComplete
  TemplateBidirectional TemplateAnnotationSearch.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Local Abbreviation whnf := PCUICDeepNormal.whnf.
Local Abbreviation whred := PCUICDeepNormal.whred.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section HeadCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (normalize : annotated_head_exposure (Σ)).

(** Exposure now carries its own weak-head certificate: the result is the
    form together with the proof that it is one, so there is nothing left to
    prove about its shape. *)
Lemma expose_type_head_whnf fuel Γ A hA u e :
  expose_type_head (sq wfΣ) (sq hInj) normalize fuel Γ A hA
    = Some (existT _ u e) -> ∥ TypingCertificates.whnf Σ Γ u ∥.
Proof. intros _. exact (map_squash snd e). Qed.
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
  (normalize : annotated_head_exposure (Σ)).

(** The exposure certificate of a type that is already weak-head normal. *)
Lemma exposure_refl Γ A :
  forall s, typing Σ Γ A (tSort s) ->
    typing Σ Γ A (tSort s) * cumulSpec0 typing Σ Γ Conv A A (tSort s).
Proof. intros s hA. exact (hA, cumul_Refl typing Σ Γ Conv A (tSort s) hA). Qed.

(** Retype a term along an exposure of its type. *)
Lemma exposed_transport_cert {Γ t A X} (ht : typing Σ Γ t A)
    (convs : forall s, typing Σ Γ A (tSort s) ->
      typing Σ Γ X (tSort s) * cumulSpec0 typing Σ Γ Conv A X (tSort s)) :
    typing Σ Γ t X.
Proof.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) ht) as [s hA].
  destruct (convs s hA) as [hX conv].
  eapply type_Cumul; [exact ht|exact hX|exact conv].
Qed.

(** Every weak-head type inferred for a term known to inhabit a universe is
    itself a universe. Conversion chains can pass through different sorts. *)
Lemma inferred_sort_head {Γ t A s X}
    (ht : typing Σ Γ t A) (hs : typing Σ Γ t (tSort s))
    (convs : forall s, typing Σ Γ A (tSort s) ->
      typing Σ Γ X (tSort s) * cumulSpec0 typing Σ Γ Conv A X (tSort s))
    (normal : TypingCertificates.whnf Σ Γ X) :
    {sx : sort & (X = tSort sx) * compare_sort Σ Conv s sx}.
Proof.
  pose proof (hX := exposed_transport_cert ht convs).
  pose proof (hS := type_Sort Σ Γ s (typing_wf_local hs) (typing_wf_sort wfΣ hs)).
  assert (start : sort_reach (Σ := Σ) Γ s (tSort s)).
  { exists s, (Sort.super s). split; [split|reflexivity].
    - exact hS.
    - now apply cumul_Refl. }
  destruct (chain_sort_reach wfΣ hNorm hInj start (typing_unique wfΣ Γ t _ _ hs hX))
    as [mid [r [[hXs conv] equal]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hX) as [rX hXX].
  destruct (whnf_conv_sort wfΣ hInj normal (cumul_Sym typing Σ Γ Conv X (tSort mid) (tSort r) conv))
    as [sx [head equal']].
  exists sx. split; [exact head|]. etransitivity; eassumption.
Qed.

(** Optional data can be read without inspecting the proof built from its
    lookup equality. *)
Lemma from_some_some {X Y : Type} reading next (value : X)
    (found : reading = Some value)
    (complete : forall proof, {result : Y & next value proof = Some result}) :
    {result : Y & from_some reading next = Some result}.
Proof.
  destruct reading as [present|]; [|discriminate found].
  injection found as equal. subst present. exact (complete eq_refl).
Qed.

Lemma from_some_prop {X Y : Type} reading next (value : X)
    (found : reading = Some value)
    (complete : forall proof, exists result : Y, next value proof = Some result) :
    exists result : Y, from_some reading next = Some result.
Proof.
  destruct reading as [present|]; [|discriminate found].
  injection found as equal. subst present. exact (complete eq_refl).
Qed.

(** The principal type of a type reduces to a sort. The head evaluator
    obtains this form without recursively reading a tower of assigned types. *)
Theorem read_type_sort_total fuel :
    SortReaderComplete (sq wfΣ) (sq hInj) normalize fuel.
Proof.
  intros Γ A hA. apply answers.
  destruct hA as [[s sorted]].
  destruct (principal_type_complete wfΣ sorted) as [T [reading typed]].
  unfold read_type_sort.
  eapply from_some_prop; [exact reading|]. intro proof. cbn.
  destruct (reduce_head (Σ := Σ) fuel Γ T) as [u red].
  destruct u; cbn; try (eexists; reflexivity).
  all: match goal with
  | |- context [normalize ?ctx ?ty ?h] =>
    destruct (normalize ctx ty h) as [head exposed]
  end.
  all: destruct exposed as [[convs normal]].
  all: destruct (inferred_sort_head typed sorted convs normal) as [sx [equal comparison]].
  all: subst head; cbn; eexists; reflexivity.
Qed.

Theorem read_type_sort_complete fuel {Γ A} (hA : is_type (Σ := Σ) Γ A) T s
    (reads : principal_type Σ Γ A = Some T)
    (shallow : (reduce_head (Σ := Σ) (S fuel) Γ T).π1 = tSort s) :
    {result & read_type_sort (sq wfΣ) (sq hInj) normalize (S fuel) Γ A hA
      = Some result}.
Proof.
  unfold read_type_sort.
  eapply from_some_some; [exact reads|]. intro proof. cbn -[reduce_head].
  destruct (reduce_head (Σ := Σ) (S fuel) Γ T) as [u red].
  cbn in shallow. subst u. cbn. eexists. reflexivity.
Qed.

Theorem computed_assigned_sort_complete fuel {Γ t A} (ht : typing Σ Γ t A) T s
    (reads : principal_type Σ Γ A = Some T)
    (shallow : (reduce_head (Σ := Σ) (S fuel) Γ T).π1 = tSort s) :
    {result & computed_assigned_sort (sq wfΣ) (sq hInj) normalize (S fuel)
      (sq ht) = Some result}.
Proof.
  unfold computed_assigned_sort.
  exact (read_type_sort_complete fuel _ T s reads shallow).
Qed.
End SortCompleteness.




(** The propositional twins of the option-threading helpers: a completeness
    statement is a proposition, so the continuation returns one. *)
Lemma when_verified_prop {X : Type} {property : X -> Prop} test next
    (enabled : test = true)
    (complete : forall valid,
      exists result : X, (next valid = Some result) /\ property result) :
    exists result : X, (when_verified test next = Some result) /\ property result.
Proof. destruct test; [exact (complete eq_refl)|discriminate enabled]. Qed.

Lemma when_verified_prop_success {X : Type} test next (enabled : test = true)
    (complete : forall valid, exists result : X, next valid = Some result) :
    exists result : X, when_verified test next = Some result.
Proof. destruct test; [exact (complete eq_refl)|discriminate enabled]. Qed.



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
  (hInj : Property1 Σ) (normalize : annotated_head_exposure (Σ)).

(** Uniqueness aligns the two assigned types at the declared type's sort.
    Property 1 then identifies their weak-head constructors. *)
Lemma inferred_type_head_agreement {Γ t I E X}
    (inferred : typing Σ Γ t I) (assigned : typing Σ Γ t E)
    (convs : forall s, typing Σ Γ I (tSort s) ->
      typing Σ Γ X (tSort s) * cumulSpec0 typing Σ Γ Conv I X (tSort s))
    (normal : TypingCertificates.whnf Σ Γ X)
    (expected_normal : TypingCertificates.whnf Σ Γ E) : deep_type_ctor_agree Σ Γ Conv E X.
Proof.
  pose proof (hX := exposed_transport_cert wfΣ inferred convs).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) assigned) as [s hE].
  pose proof (conv := chain_conversion_at_sort wfΣ
    (typing_unique wfΣ Γ t E X assigned hX) hE).
  pose proof (hXs := (cumul_typing wfΣ Γ Conv E X (tSort s) conv).2).
  exact (hInj Γ Conv E X s s s expected_normal normal hE hXs conv).
Qed.

(** A function's inferred head is a product even if its initially inferred
    type differs from the product supplied by declarative typing. *)
Lemma inferred_product_head {Γ t I na sA sB A B X}
    (inferred : typing Σ Γ t I)
    (assigned : typing Σ Γ t (tProd na sA sB A B))
    (convs : forall s, typing Σ Γ I (tSort s) ->
      typing Σ Γ X (tSort s) * cumulSpec0 typing Σ Γ Conv I X (tSort s))
    (normal : TypingCertificates.whnf Σ Γ X) :
    {na' & {sA' & {sB' & {A' & {B' & X = tProd na' sA' sB' A' B'}}}}}.
Proof.
  pose proof (agreement := inferred_type_head_agreement inferred assigned convs normal
    (TypingCertificates.dn_whnf_prod Σ Γ na sA sB A B)).
  destruct (deep_product_agreement_left agreement) as [na' [sA' [sB' [A' [B' [shape rest]]]]]].
  now exists na', sA', sB', A', B'.
Qed.

(** The inferred term is given as its parts: the record's certificates are
    propositions now, and so is this conclusion, which is what lets the proof
    open them.  The exposure is a hypothesis, for any certificate it runs on,
    since by proof irrelevance there is only one. *)
Theorem expose_product_complete fuel {Γ raw t I na sA sB A B}
    (hpf : ∥ typing Σ Γ t I * template_adaptation raw (trans t) ∥)
    (assigned : ∥ typing Σ Γ t (tProd na sA sB A B) ∥) u e
    (runs : expose_type_head (sq wfΣ) (sq hInj) normalize fuel Γ I
      (is_type_of_typing (sq wfΣ) (map_squash fst hpf))
      = Some (existT _ u e)) :
    exists result, expose_product (sq wfΣ) (sq hInj) normalize fuel
      (existT _ t (existT _ I hpf)) = Some result.
Proof.
  (* the certificates are copied before they are opened: the originals occur
     in the statement, and casing them there would change it *)
  pose proof (parts := hpf). destruct parts as [[ht readback]].
  pose proof (exposure := e). destruct exposure as [[convs normal]].
  pose proof (inhabits := assigned). destruct inhabits as [hpr].
  unfold expose_product, expose_product_head. rw runs.
  destruct (inferred_product_head ht hpr convs normal)
    as [na' [sA' [sB' [A' [B' shape]]]]].
  subst u. cbn. eexists. reflexivity.
Qed.

Theorem expose_sort_complete fuel {Γ raw t I s}
    (hpf : ∥ typing Σ Γ t I * template_adaptation raw (trans t) ∥)
    (assigned : ∥ typing Σ Γ t (tSort s) ∥) u e
    (runs : expose_type_head (sq wfΣ) (sq hInj) normalize fuel Γ I
      (is_type_of_typing (sq wfΣ) (map_squash fst hpf))
      = Some (existT _ u e)) :
    exists result, (expose_sort (sq wfΣ) (sq hInj) normalize fuel
      (existT _ t (existT _ I hpf)) = Some result) /\
      (result.π1 = t).
Proof.
  pose proof (parts := hpf). destruct parts as [[ht readback]].
  pose proof (exposure := e). destruct exposure as [[convs normal]].
  pose proof (inhabits := assigned). destruct inhabits as [hs].
  unfold expose_sort. rw runs.
  pose proof (agreement := inferred_type_head_agreement ht hs convs normal
    (TypingCertificates.dn_whnf_sort Σ Γ s)).
  depelim agreement.
  - eexists. split; reflexivity.
  - exfalso. now eapply deep_whne_not_sort.
Qed.
End HeadAgreement.

Section CheckingCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotated_head_exposure (Σ))
  (head_fuel : nat).
Let reads := read_type_sort_total wfΣ hInj hNorm normalize head_fuel.

(** A check cannot reject an inferred term that also inhabits the expected
    type, and the annotations inference chose are retained through type
    conversion.

    The sort of the inferred type is read by the total head evaluator. *)
Theorem check_inferred_complete {Γ raw t I A s}
    (hA : ∥ typing Σ Γ A (tSort s) ∥)
    (hpf : ∥ typing Σ Γ t I * template_adaptation raw (trans t) ∥)
    (assigned : ∥ typing Σ Γ t A ∥) :
    exists result, (check_inferred (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
        head_fuel hA
        (existT _ t (existT _ I hpf)) = Some result) /\
      (result.π1 = t).
Proof.
  destruct (reads Γ I (is_type_of_typing (sq wfΣ) (map_squash fst hpf)))
    as [[sI hI'] sorted].
  pose proof (parts := hpf). destruct parts as [[ht readback]].
  pose proof (sorting := hA). destruct sorting as [expected].
  pose proof (inhabits := assigned). destruct inhabits as [assigned0].
  pose proof (read := hI'). destruct read as [hI'0].
  pose proof (cAI := chain_conversion_at_sort wfΣ
    (typing_unique wfΣ Γ t A I assigned0 ht) expected).
  pose proof (hI := (cumul_typing wfΣ Γ Conv A I (tSort s) cAI).2).
  pose proof (cIA := cumul_Sym typing Σ Γ Conv A I (tSort s) cAI).
  unfold check_inferred.
  destruct (Classes.eq_dec I A) as [same|different].
  - eexists. split; reflexivity.
  - change (computed_assigned_sort (sq wfΣ) (sq hInj) normalize head_fuel
      (map_squash fst hpf) = Some (existT _ sI hI')) in sorted.
    rw sorted.
    assert (equal : normal_sort_eqb Σ sI s = true).
    { apply normal_sort_eqb_spec. exact (sort_of_type_unique wfΣ hNorm hInj hI'0 hI). }
    apply when_verified_prop; [exact equal|]. intro sorts.
    destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [hs|invalid];
      [|exfalso; exact (invalid (typing_wf_sort wfΣ expected))].
    destruct (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      (align_type_sort (sq wfΣ) hI' hs sorts)
      hA (sort_of_sort (sq wfΣ) hA)) as [conv|error no].
    + eexists. split; reflexivity.
    + exfalso. exact (no (sq cIA)).
Qed.
End CheckingCompleteness.

Section MetadataCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotated_head_exposure (Σ))
  (head_fuel : nat).
Let reads := read_type_sort_total wfΣ hInj hNorm normalize head_fuel.

Lemma check_metadata_inferred_complete {Γ t A s}
    (hA : ∥ typing Σ Γ A (tSort s) ∥) I (hI : ∥ typing Σ Γ t I ∥)
    (assigned : ∥ typing Σ Γ t A ∥) :
    exists result, check_metadata_inferred (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      normalize head_fuel hA (existT _ I hI) = Some result.
Proof.
  destruct (check_inferred_complete wfΣ hInj hNorm hComparison normalize
    head_fuel hA
    (map_squash (fun h => (h, TemplateBidirectional.adapt_refl (trans t))) hI)
    assigned) as [[t' hpf] [success same]]. cbn in same.
  unfold check_metadata_inferred. rw success.
  destruct (Classes.eq_dec t' t) as [equal|different]; [|contradiction].
  eexists. reflexivity.
Qed.

Context (validate : forall Γ, ∥ wf_local Σ Γ ∥ -> forall t,
  option (metadata_result (Σ := Σ) Γ t)).

(** Validation is available for a term when it answers for every certificate
    of the term's context.  The type in the answer is data, the derivation it
    carries is not, so whatever a step built on validation needs to know
    about that type it reads with the sort reader. *)
Definition validation_available Γ t : Type :=
  forall hw : ∥ wf_local Σ Γ ∥, exists result, validate Γ hw t = Some result.
Definition judgment_validation_ready Γ (j : judgment) : Type :=
  validation_available Γ j.(j_typ) *
    option_default (validation_available Γ) j.(j_term) unit.

(** The sort of a validated term, read through the exposure. *)
Lemma sort_metadata_complete {Γ t s} (hw : ∥ wf_local Σ Γ ∥)
    (assigned : ∥ typing Σ Γ t (tSort s) ∥)
    (answered : exists result, validate Γ hw t = Some result) :
    exists result, (sort_metadata (sq wfΣ) (sq hInj) normalize head_fuel validate
        Γ hw t = Some result) /\
      compare_sort Σ Conv s result.π1.
Proof.
  destruct answered as [[I hI] answer].
  destruct (exposure_of_reader (sq wfΣ) (sq hInj) normalize reads Γ I
    (is_type_of_typing (sq wfΣ) hI)) as [[u e] runs].
  pose proof (parts := hI). destruct parts as [ht].
  pose proof (exposure := e). destruct exposure as [[convs normal]].
  pose proof (inhabits := assigned). destruct inhabits as [hs].
  unfold sort_metadata. rw answer runs.
  destruct (inferred_sort_head wfΣ hInj hNorm ht hs convs normal)
    as [sx [shape equal]].
  subst u. cbn. eexists. split; [reflexivity|exact equal].
Qed.

Lemma sort_metadata_at_complete {Γ t s} (hw : ∥ wf_local Σ Γ ∥)
    (assigned : ∥ typing Σ Γ t (tSort s) ∥)
    (answered : exists result, validate Γ hw t = Some result) :
    exists result, sort_metadata_at (sq wfΣ) (sq hInj) normalize head_fuel validate
      Γ hw t s = Some result.
Proof.
  destruct (sort_metadata_complete hw assigned answered)
    as [[s' ht'] [success equal]].
  pose proof (inhabits := assigned). destruct inhabits as [hs].
  unfold sort_metadata_at. rw success.
  destruct (Classes.eq_dec s' s) as [same|different].
  - eexists. reflexivity.
  - destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [valid|invalid].
    + apply when_verified_prop_success.
      * apply normal_sort_eqb_spec. now symmetry.
      * intro verified. eexists. reflexivity.
    + exfalso. exact (invalid (typing_wf_sort wfΣ hs)).
Qed.

Lemma check_metadata_complete {Γ t A s} (hw : ∥ wf_local Σ Γ ∥)
    (expected : ∥ typing Σ Γ A (tSort s) ∥) (assigned : ∥ typing Σ Γ t A ∥)
    (type_answered : exists result, validate Γ hw A = Some result)
    (answered : exists result, validate Γ hw t = Some result) :
    exists result, check_metadata (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
      head_fuel validate Γ hw t A = Some result.
Proof.
  destruct (sort_metadata_complete hw expected type_answered)
    as [[s' hA] [success equal]].
  destruct answered as [[I hI] answer].
  (* the check runs at the sort the reader returned, which may present the
     universe differently from the declared one *)
  destruct (check_metadata_inferred_complete hA I hI assigned)
    as [result check_success].
  unfold check_metadata. rw success answer check_success.
  eexists. reflexivity.
Qed.

(** Context checking adds no completeness assumption beyond the checks of
    the types and bodies of its declarations. *)
Lemma validate_context_complete Γ (hwΓ : ∥ wf_local Σ Γ ∥) Δ
    (hw : wf_local Σ (Γ ,,, Δ))
    (ready : All_local_rel judgment_validation_ready Γ Δ) :
    exists result, validate_context (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
      head_fuel validate Γ hwΓ Δ = Some result.
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in hw, ready |- *.
  - eexists. reflexivity.
  - destruct (All_local_rel_tip ready) as [tail [type_ready body_ready]].
    destruct (All_local_env_tip hw) as [hwΔ [hb [s [hA [equal rel]]]]].
    cbn in equal, rel. subst s.
    destruct (ih hwΔ tail) as [checked success]. cbn [validate_context]. rw success.
    destruct (sort_metadata_at_complete checked (sq hA) (type_ready checked))
      as [sorted sorted_success]. rw sorted_success.
    destruct (Classes.eq_dec (relevance_of_sort sd) (binder_relevance na))
      as [same|different]; [|contradiction].
    destruct (body_ready checked) as [[I hI] answer]. rw answer.
    destruct (check_metadata_inferred_complete sorted I hI (sq hb))
      as [checked_body body_success]. rw body_success.
    eexists. reflexivity.
  - destruct (All_local_rel_tip ready) as [tail [type_ready unused_ready]].
    destruct (All_local_env_tip hw) as [hwΔ [unused [s [hA [equal rel]]]]].
    cbn in equal, rel. subst s.
    destruct (ih hwΔ tail) as [checked success]. cbn [validate_context]. rw success.
    destruct (sort_metadata_at_complete checked (sq hA) (type_ready checked))
      as [sorted sorted_success]. rw sorted_success.
    destruct (Classes.eq_dec (relevance_of_sort sd) (binder_relevance na))
      as [same|different]; [|contradiction].
    eexists. reflexivity.
Qed.

(** A telescope walk succeeds with one unit of fuel per declaration,
    including declarations of local definitions. *)
Lemma validate_arguments_complete Γ (hwΓ : ∥ wf_local Σ Γ ∥) Δ args
    (typed : ctx_inst (typing Σ) Γ args Δ) fuel
    (enough : #|Δ| <= fuel) (hwΔ : ∥ wf_local Σ (Γ ,,, List.rev Δ) ∥)
    (ready : All (validation_available Γ) args) :
    exists result, validate_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
      head_fuel validate fuel Γ hwΓ Δ hwΔ args = Some result.
Proof.
  induction typed as [|na sd A a args Δ ha tail ih|na sd b A args Δ tail ih]
    in fuel, enough, hwΔ, ready |- *.
  - destruct fuel; eexists; reflexivity.
  - depelim ready.
    destruct fuel as [|fuel]; [cbn in enough; lia|]. cbn [validate_arguments vass vdef].
    destruct (v hwΓ) as [[I hI] answer]. rw answer.
    destruct (check_metadata_inferred_complete
      (telescope_head_univ (sq wfΣ) hwΔ) I hI (sq ha))
      as [checked_argument argument_success]. rw argument_success.
    assert (bound : #|subst_telescope [a] 0 Δ| <= fuel).
    { rw PCUICCtxInst.subst_telescope_length. cbn in enough. lia. }
    destruct (ih fuel bound
      (telescope_argument_context_sq (sq wfΣ) hwΔ checked_argument) ready)
      as [result succeeded]. rw succeeded. eexists. reflexivity.
  - destruct fuel as [|fuel]; [cbn in enough; lia|]. cbn [validate_arguments vass vdef].
    assert (bound : #|subst_telescope [b] 0 Δ| <= fuel).
    { rw PCUICCtxInst.subst_telescope_length. cbn in enough. lia. }
    destruct (ih fuel bound (telescope_definition_context_sq (sq wfΣ) hwΔ) ready)
      as [result succeeded]. rw succeeded. eexists. reflexivity.
Qed.

(** ** Recursive definitions and case branches

    Each of these walks validates a type, a lifted copy of it and a body, so
    each of the three has to be available. *)
Definition definition_validation_ready Γ Ξ (d : def sort term) : Type :=
  validation_available Γ d.(dtype) *
    (validation_available (Γ ,,, Ξ) (lift0 #|Ξ| d.(dtype)) *
      validation_available (Γ ,,, Ξ) d.(dbody)).

Lemma validate_definitions_complete Γ (hwΓ : ∥ wf_local Σ Γ ∥) Ξ
    (hwΞ : ∥ wf_local Σ (Γ ,,, Ξ) ∥) ds
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (bodies : All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) ds)
    (ready : All (definition_validation_ready Γ Ξ) ds) :
    exists result, validate_definitions (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
      head_fuel validate Γ hwΓ Ξ hwΞ ds = Some result.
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
    pose proof (context := hwΞ). destruct context as [hwΞ0].
    pose proof (hA' := weakening Σ Γ Ξ _ _ wfΣ hwΞ0 hA). cbn in hA'.
    destruct (sort_metadata_at_complete hwΓ (sq hA) (type_ready hwΓ))
      as [sorted sorted_success].
    cbn [validate_definitions]. rw sorted_success.
    destruct (Classes.eq_dec (relevance_of_sort (dsort d)) (binder_relevance (dname d)))
      as [same|different]; [|contradiction].
    destruct (sort_metadata_at_complete hwΞ (sq hA') (lift_ready hwΞ))
      as [lifted lifted_success]. rw lifted_success.
    destruct (body_ready hwΞ) as [[I hI] answer]. rw answer.
    destruct (check_metadata_inferred_complete lifted I hI (sq hb))
      as [checked_body body_success]. rw body_success.
    destruct (ih types bodies ready) as [tail success]. rw success.
    eexists. reflexivity.
Qed.

Definition branch_validation_ready Γ ci p md id ptm i cd br : Type :=
  let cbty := case_branch_type ci.(ci_ind) md id p br ptm i cd in
  All_local_rel judgment_validation_ready Γ cbty.1 *
    (validation_available (Γ ,,, cbty.1) cbty.2 *
      validation_available (Γ ,,, cbty.1) br.(bbody)).

Lemma validate_branches_complete Γ (hwΓ : ∥ wf_local Σ Γ ∥) ci p ps md id ptm i cds brs
    (typed : All2i (metadata_branch_condition (Σ := Σ) Γ ci p ps md id ptm) i cds brs)
    (ready : All2i (branch_validation_ready Γ ci p md id ptm) i cds brs) :
    exists result, validate_branches (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
      head_fuel validate Γ hwΓ ci p ps md id ptm i cds brs
      = Some result.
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
    destruct (validate_context_complete Γ hwΓ _ hw context_ready)
      as [checked context_success]. rw context_success.
    destruct (sort_metadata_at_complete checked (sq hT) (type_ready checked))
      as [sorted sorted_success]. rw sorted_success.
    destruct (body_ready checked) as [[I hI] answer]. rw answer.
    destruct (check_metadata_inferred_complete sorted I hI (sq hb))
      as [checked_body body_success]. rw body_success.
    destruct (ih ready) as [tail success]. rw success.
    eexists. reflexivity.
Qed.
End MetadataCompleteness.

Section SearchCheckingCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotated_head_exposure (Σ))
  (head_fuel : nat)
  (guard_decision : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).
Let reads := read_type_sort_total wfΣ hInj hNorm normalize head_fuel.

(** Once inference has recovered a term at the expected type, checking
    succeeds and keeps exactly the annotations inference chose. *)
Theorem checking_after_inference_complete fuel {Γ raw A s t I} (hw : ∥ wf_local Σ Γ ∥)
    (hA : ∥ typing Σ Γ A (tSort s) ∥) hpf
    (inference : infer_template (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
      head_fuel guard_decision fuel Γ hw raw
      = Some (existT _ t (existT _ I hpf)))
    (assigned : ∥ typing Σ Γ t A ∥) :
    exists result, (check_template (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
      head_fuel guard_decision fuel hw raw hA = Some result) /\
      (result.π1 = t).
Proof.
  destruct (check_inferred_complete wfΣ hInj hNorm hComparison normalize
    head_fuel hA hpf assigned) as [result [success same]].
  unfold check_template. rw inference. exists result. now split.
Qed.
End SearchCheckingCompleteness.

(** ** Reading the arguments' types

    [read_argument_certificates] reads each argument's type with
    [principal_type], which answers for every well-typed term, so the reading
    cannot fail.  Nothing is assumed here. *)
Lemma read_argument_certificates_complete {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) Γ args :
    forall justified : All (fun a => ∥ ∑ A : term, typing Σ Γ a A ∥) args,
    {result & read_argument_certificates (sq wfΣ) Γ args justified = Some result}.
Proof.
  induction args as [|arg args ih]; intro justified; [eexists; reflexivity|].
  assert (answers : principal_type Σ Γ arg <> None).
  { destruct (All_hd justified) as [[A hA]].
    destruct (principal_type_complete wfΣ hA) as [T [found principal]].
    rw found. discriminate. }
  destruct (principal_type Σ Γ arg) as [T|] eqn:reading; [|contradiction].
  cbn [read_argument_certificates]. eapply from_some_some; [exact reading|].
  intro proof. destruct (ih (All_tl justified)) as [tail success]. rw success.
  eexists. reflexivity.
Qed.

Lemma argument_certificates_complete {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ args Δ} (typed : ∥ ctx_inst (typing Σ) Γ args Δ ∥) :
    {result & argument_certificates (sq wfΣ) typed = Some result}.
Proof. apply read_argument_certificates_complete. Qed.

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
