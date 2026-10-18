(* Distributed under the terms of the MIT license. *)
(** Normal-form bounds for types produced by the direct Template reader. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv
 PCUICWfUniverses PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormalFormEquality
 PCUICNormalRenaming PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound
 PCUICNormalComparisonInduction.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComplete.
From MetaRocq.SafeChecker Require Import PCUICNormalizationCertificateTypes
 PCUICNormalizationCompleteness TemplateConversionReaderPlan.
From MetaRocq.SafeChecker Require Export PCUICCertifiedComparisonOrder.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

(** Comparison preserves form size even when universe expressions differ. *)
Lemma normal_form_eqb_size phi n m :
  normal_form_eqb phi n m = true -> nf_size n = nf_size m.
Proof.
  induction n in m |- *; destruct m; cbn [normal_form_eqb nf_size];
    try discriminate; intro equal.
  all: repeat match goal with
    | H : andb _ _ = true |- _ => apply andb_prop in H; destruct H
    end.
  all: repeat match goal with
    | IH : forall m, normal_form_eqb ?phi ?n m = true -> nf_size ?n = nf_size m,
      H : normal_form_eqb ?phi ?n ?m = true |- _ => specialize (IH m H)
    end.
  all: lia.
Qed.

Lemma application_inferred_cache_smaller phi r sa sb nf nA nB narg nT :
  normal_form_eqb phi nT (nfProd r sa sb nA nB) = true ->
  nf_size nT < nf_size (nfApp r sa sb nf nA nB narg).
Proof.
  intro agrees. rw (normal_form_eqb_size _ _ _ agrees).
  pose proof (nf_size_pos nf). pose proof (nf_size_pos narg).
  cbn [nf_size]. lia.
Qed.

Lemma spine_inferred_cache_smaller phi r sa sb nA nB narg nargs nT :
  normal_form_eqb phi nT (nfProd r sa sb nA nB) = true ->
  nf_size nT < nf_size (nfCons (nfArg r sa sb nA nB narg) nargs).
Proof.
  intro agrees. rw (normal_form_eqb_size _ _ _ agrees).
  pose proof (nf_size_pos narg). pose proof (nf_size_pos nargs).
  cbn [nf_size]. lia.
Qed.

Lemma projection_inferred_cache_smaller phi i p u params s nc nT :
  normal_form_eqb phi nT (nfInd i u params) = true ->
  nf_size nT < nf_size (nfProj p u params s nc).
Proof.
  intro agrees. rw (normal_form_eqb_size _ _ _ agrees).
  pose proof (nf_size_pos nc). cbn [nf_size]. lia.
Qed.

Section CacheMeasures.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hInj : Property1 Σ) (hComparison : DeclarativeComparisonInjectivity Σ).

(** This is a decrease for the fresh certified cache itself, rather than an
    assumption about which certificate the normalization oracle chooses. *)
Lemma certified_application_cache_decreases Γ f T na sa sb A B nf nA nB narg
    (domain : TypingCertificates.deep_type Σ Γ A nA sa)
    (codomain : TypingCertificates.deep_type Σ (Γ ,, vass na sa A) B nB sb) :
  typing Σ Γ f T -> typing Σ Γ f (tProd na sa sb A B) ->
  {nT : normal_form &
    (TypingCertificates.deep_type Σ Γ T nT (Sort.sort_of_product sa sb) *
    (nf_size nT < nf_size (nfApp na.(binder_relevance) sa sb nf nA nB narg)))%type}.
Proof.
  intros inferred annotated.
  destruct (certified_inferred_product_cache wfΣ hNorm hInj hComparison
    Γ f T na sa sb A B nA nB domain codomain inferred annotated) as [nT [cache agrees]].
  exists nT. split; [exact cache|].
  exact (application_inferred_cache_smaller _ _ _ _ _ _ _ _ _ agrees).
Defined.

End CacheMeasures.

Section InferredQueries.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).

(** The reader's principal type may differ from an assigned type. Every
    query for it has the same normal-form size, regardless of the chosen
    certificate or the number of head reductions. *)
Lemma template_inferred_query_form Γ t T A nA s r
 (inferred : typing Σ Γ t T) (assigned : typing Σ Γ t A)
 (cache : C.deep_type Σ Γ A nA s)
 (query : template_type_query (Σ := Σ) Γ T r) :
 nf_size (query_form query) = nf_size nA.
Proof.
 apply (normal_form_eqb_size Σ).
 exact (certified_type_chain_agreement wfΣ hNorm hInj hComparison
   Γ T A (typing_unique wfΣ Γ t T A inferred assigned)
   _ _ _ _ (template_query_certificate query) cache).
Qed.

(** For a neutral application, reading the function's inferred type descends
    in form size even when its type differs from the stored product. *)
Lemma template_application_query_decreases Γ f T na sa sb A B nf nA nB narg r
 (domain : C.deep_type Σ Γ A nA sa)
 (codomain : C.deep_type Σ (Γ ,, vass na sa A) B nB sb)
 (inferred : typing Σ Γ f T) (assigned : typing Σ Γ f (tProd na sa sb A B))
 (query : template_type_query (Σ := Σ) Γ T r) :
 nf_size (query_form query) < nf_size (nfApp na.(binder_relevance) sa sb nf nA nB narg).
Proof.
 destruct (certified_application_cache_decreases wfΣ hNorm hInj hComparison Γ f T na sa sb A B nf nA nB narg
   domain codomain inferred assigned) as [nT [normal lower]].
 rw (template_inferred_query_form Γ f T T nT _ r inferred inferred normal query).
 exact lower.
Qed.

Lemma template_projection_query_decreases Γ c T p u params sr nu nparams s nc r
 (cache : C.deep_type Σ Γ (tInd p.(proj_ind) u params) (nfInd p.(proj_ind) nu nparams) sr)
 (inferred : typing Σ Γ c T) (assigned : typing Σ Γ c (tInd p.(proj_ind) u params))
 (query : template_type_query (Σ := Σ) Γ T r) :
 nf_size (query_form query) < nf_size (nfProj p nu nparams s nc).
Proof.
 rw (template_inferred_query_form Γ c T _ _ sr r inferred assigned cache query).
 pose proof (nf_size_pos nc). cbn [nf_size]. lia.
Qed.

Lemma template_spine_query_decreases Γ h T a args nA nB narg nargs T' r
 (cert : C.deep_spine Σ Γ h T (a :: args)
   (nfCons (nfArg a.(aa_name).(binder_relevance) a.(aa_sdom) a.(aa_scod) nA nB narg) nargs) T')
 (query : template_type_query (Σ := Σ) Γ T r) :
 nf_size (query_form query) <
   nf_size (nfCons (nfArg a.(aa_name).(binder_relevance) a.(aa_sdom) a.(aa_scod) nA nB narg) nargs).
Proof.
 depelim cert. injection H as -> -> -> ->.
 destruct (certified_inferred_product_cache wfΣ hNorm hInj hComparison
   _ _ _ _ _ _ _ _ _ _ cert1 cert2 t t0) as [incomingForm [normal agrees]].
 rw (template_inferred_query_form Γ h T T incomingForm _ r t t normal query).
 exact (spine_inferred_cache_smaller _ _ _ _ _ _ _ _ _ agrees).
Qed.

(** Selecting a later argument retains its domain certificate too. This
    includes proof arguments: erasure discards their values, not domains. *)
Lemma template_selected_argument_query_decreases Γ h T args nargs T' k a X r
 (spine : C.deep_spine Σ Γ h T args nargs T')
 (selected : nth_error args k = Some a)
 (inferred : typing Σ Γ a.(aa_arg) X)
 (query : template_type_query (Σ := Σ) Γ X r) :
 nf_size (query_form query) < nf_size nargs.
Proof.
 destruct (comparison_spine_selected_normal spine k a selected)
   as [nA [narg [domain [argument [smaller_domain smaller_argument]]]]].
 pose proof (C.normal_derivation_typing Σ _ argument) as assigned.
 rw (template_inferred_query_form Γ a.(aa_arg) X a.(aa_dom) nA a.(aa_sdom) r
   inferred assigned domain query).
 exact smaller_domain.
Qed.
End InferredQueries.

(** Form size controls inference on neutral forms; retained evidence controls
    reduction prefixes at an unchanged form. Certificate padding cannot
    invalidate a strict decrease in the first component. *)
Section QueryOrder.
Context {cf : checker_flags} {Σ : global_env_ext}.

Definition template_query_form_size (query : template_packed_query (Σ := Σ)) : nat :=
 let '(Γ; A; s; data) := query in nf_size (query_form data).
Definition template_query_certificate_size (query : template_packed_query (Σ := Σ)) : nat :=
 let '(Γ; A; s; data) := query in
   comparison_certificate_size (pack_comparison_certificate (template_query_certificate data)).

Definition template_query_lt (child parent : template_packed_query (Σ := Σ)) : Prop :=
 template_query_form_size child < template_query_form_size parent \/
 (template_query_form_size child = template_query_form_size parent /\
  template_query_certificate_size child < template_query_certificate_size parent).

Theorem template_query_lt_well_founded : well_founded template_query_lt.
Proof.
 assert (ranked : forall n m query,
   template_query_form_size query = n ->
   template_query_certificate_size query = m -> Acc template_query_lt query).
 { intro n. induction n as [n before_form] using lt_wf_ind.
   intro m. induction m as [m before_certificate] using lt_wf_ind.
   intros query form certificate. constructor.
   intros child [smaller_form|[same_form smaller_certificate]].
   - exact (before_form (template_query_form_size child) ltac:(lia)
       (template_query_certificate_size child) child eq_refl eq_refl).
   - exact (before_certificate (template_query_certificate_size child) ltac:(lia)
       child ltac:(lia) eq_refl). }
 intro query. exact (ranked _ _ query eq_refl eq_refl).
Qed.

Lemma template_query_form_decreases {Γ A s Δ B r}
 (child : template_type_query (Σ := Σ) Γ A s)
 (parent : template_type_query (Σ := Σ) Δ B r) :
 nf_size (query_form child) < nf_size (query_form parent) ->
 template_query_lt (template_pack_query child) (template_pack_query parent).
Proof. intro smaller. now left. Qed.

Lemma template_query_retained_decreases {Γ A s Δ B r}
 (child : template_type_query (Σ := Σ) Γ A s)
 (parent : template_type_query (Σ := Σ) Δ B r) :
 query_form child = query_form parent ->
 comparison_certificate_lt (pack_comparison_certificate (template_query_certificate child))
   (pack_comparison_certificate (template_query_certificate parent)) ->
 template_query_lt (template_pack_query child) (template_pack_query parent).
Proof. intros same smaller. right. split; [now cbn; rw same|exact smaller]. Qed.
End QueryOrder.

Section ReaderQueryDescent.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma template_application_reader_query_lt Γ f a T na sa sb A B nf nA nB narg r s
 (domain : C.deep_type Σ Γ A nA sa)
 (codomain : C.deep_type Σ (Γ ,, vass na sa A) B nB sb)
 (inferred : typing Σ Γ f T) (assigned : typing Σ Γ f (tProd na sa sb A B))
 (child : template_type_query (Σ := Σ) Γ T r)
 (parent : template_type_query (Σ := Σ) Γ (tApp na sa sb A B f a) s)
 (form : query_form parent = nfApp na.(binder_relevance) sa sb nf nA nB narg) :
 template_query_lt (template_pack_query child) (template_pack_query parent).
Proof.
 apply template_query_form_decreases. rw form.
 exact (template_application_query_decreases wfΣ hNorm hInj hComparison
   Γ f T na sa sb A B nf nA nB narg r domain codomain inferred assigned child).
Qed.

Lemma template_projection_reader_query_lt Γ c T p u params sr nu nparams s nc r S
 (cache : C.deep_type Σ Γ (tInd p.(proj_ind) u params) (nfInd p.(proj_ind) nu nparams) sr)
 (inferred : typing Σ Γ c T) (assigned : typing Σ Γ c (tInd p.(proj_ind) u params))
 (child : template_type_query (Σ := Σ) Γ T r)
 (parent : template_type_query (Σ := Σ) Γ (tProj p u params s c) S)
 (form : query_form parent = nfProj p nu nparams s nc) :
 template_query_lt (template_pack_query child) (template_pack_query parent).
Proof.
 apply template_query_form_decreases. rw form.
 exact (template_projection_query_decreases wfΣ hNorm hInj hComparison
   Γ c T p u params sr nu nparams s nc r cache inferred assigned child).
Qed.

Lemma template_fix_argument_reader_query_lt Γ ds idx (decl : def sort term) args nds nargs A k a X r s
 (spine : C.deep_spine Σ Γ (tFix ds idx) decl.(dtype) args nargs A)
 (selected : nth_error args k = Some a)
 (inferred : typing Σ Γ a.(aa_arg) X)
 (child : template_type_query (Σ := Σ) Γ X r)
 (parent : template_type_query (Σ := Σ) Γ (mkApps (tFix ds idx) args) s)
 (form : query_form parent = nfFix idx nds nargs) :
 template_query_lt (template_pack_query child) (template_pack_query parent).
Proof.
 apply template_query_form_decreases. rw form.
 pose proof (template_selected_argument_query_decreases wfΣ hNorm hInj hComparison
   Γ (tFix ds idx) decl.(dtype) args nargs A k a X r spine selected inferred child).
 cbn [nf_size]. lia.
Qed.
End ReaderQueryDescent.
