(* Distributed under the terms of the MIT license. *)
(** Completeness of constant checking from PCUIC declaration typing. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICConversionBoundary.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICCertifiedNormalizationFuel TemplateBidirectional
  TemplateAnnotationSearch TemplateAnnotationCompleteness TemplateMetadataCompleteness
  TemplateElaborationCompleteness TemplateTypingCompleteness TemplateFixpointCompleteness
  TemplateEnvWalk TemplateEnvCheck.
From MetaRocq.Template Require Ast.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Conversion certificates retained for transport of later declarations. *)
Definition constant_semantic_agreement {cf : checker_flags} (Σ : global_env_ext)
    (source recovered : constant_body) : Prop :=
  exists s, ∥ cumulSpec0 typing Σ [] Conv source.(cst_type) recovered.(cst_type)
      (tSort s) ∥ /\
    match source.(cst_body), recovered.(cst_body) with
    | Some b, Some b' => ∥ cumulSpec0 typing Σ [] Conv b b' recovered.(cst_type) ∥
    | None, None => True
    | _, _ => False
    end.

Section Completeness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (conversion_budget head_fuel : nat)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (rec_compat : annotation_recursive_compatibility (Σ := Σ)).
Local Definition normalize := normalization_from_deep_normalization (sq wfΣ) (sq hNorm)
  (sq hInj) (sq hComparison) guards.
Local Definition settings : validation_settings Σ :=
  {| validation_environment := wfΣ; validation_injectivity := hInj;
     validation_normalization := hNorm; validation_comparison_injectivity := hComparison;
     validation_normalizer := normalize; validation_conversion_budget := conversion_budget;
     validation_head_fuel := head_fuel; validation_guard := guards |}.
Local Abbreviation check := (check_constant (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
  guards conversion_budget head_fuel).

Lemma source_inference_complete {t A} (typed : typing Σ [] t A) :
  eventually (fun fuel =>
    {result : inferred_term (Σ := Σ) [] (trans t) &
      (infer_template (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
        conversion_budget head_fuel guards fuel [] (sq localenv_nil) (trans t) = Some result) *
      ∥ cumulSpec0 typing Σ [] Conv t result.π1 A ∥}).
Proof.
  destruct (typed_erasure_inference_complete settings rec_compat typed) as [bound complete].
  exists bound. intros fuel enough. exact (complete fuel enough [] (sq (cumul_ctx_pb_refl localenv_nil)) _).
Qed.

Lemma reconstructed_constant_relevance {A A' s s' r}
    (comparison : ∥ cumulSpec0 typing Σ [] Conv A A' (tSort s) ∥)
    (sorted : ∥ typing Σ [] A' (tSort s') ∥) (rel : isSortRel s r) :
  relevance_of_sort s' = r.
Proof.
  destruct comparison as [comparison0]. destruct sorted as [sorted0].
  exact (reconstructed_domain_relevance wfΣ hInj hNorm comparison0 sorted0 rel).
Qed.

Theorem check_constant_complete_with_agreement d
    (typed : on_constant_decl (lift_typing typing) Σ d) :
  eventually (fun fuel =>
    {result : checked_constant (Σ := Σ) (trans_constant_body d) &
      (check fuel (trans_constant_body d) = Some result) *
        constant_semantic_agreement Σ d result.π1}).
Proof.
  destruct d as [A [b|] u rel];
    destruct typed as [body [s [type_sorted [unused relevant]]]]; cbn in *.
  - destruct (eventually_pair _ _ (source_inference_complete type_sorted)
      (source_inference_complete body)) as [bound complete].
    exists bound. intros fuel enough.
    destruct (complete fuel enough) as [[inferredT [foundT types]] [inferredb [foundb bodies]]].
    destruct (answered (expose_reconstructed_sort wfΣ hInj hNorm normalize head_fuel inferredT types))
      as [[A' [s' hA']] [exposed [comparison sorts]]].
    pose proof (relevance := reconstructed_constant_relevance comparison (map_squash fst hA') relevant).
    assert (body_at_new_type : ∥ cumulSpec0 typing Σ [] Conv b inferredb.π1 A' ∥).
    { destruct bodies as [bodies0]. destruct comparison as [comparison0]. apply sq.
      eapply cumul_Cumul; [exact bodies0| |exact comparison0].
      exact (cumul_typing wfΣ [] Conv A A' (tSort s) comparison0).2. }
    destruct (answered (check_reconstructed_term wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel (map_squash fst hA') inferredb body_at_new_type))
      as [checkedb [checkedb_run agreement]].
    unfold check_constant. cbn [trans_constant_body]. rw foundT exposed.
    cbn -[Classes.eq_dec check_template].
    destruct (Classes.eq_dec (relevance_of_sort s') rel) as [same|different]; [|contradiction].
    unfold check_template. rw foundb checkedb_run. destruct checkedb as [b' hb']. cbn in agreement.
    eexists. split; [reflexivity|]. exists s. split; [exact comparison|exact agreement].
  - destruct (source_inference_complete type_sorted) as [bound complete].
    exists bound. intros fuel enough. destruct (complete fuel enough) as [inferredT [foundT types]].
    destruct (answered (expose_reconstructed_sort wfΣ hInj hNorm normalize head_fuel inferredT types))
      as [[A' [s' hA']] [exposed [comparison sorts]]].
    pose proof (relevance := reconstructed_constant_relevance comparison (map_squash fst hA') relevant).
    unfold check_constant. cbn [trans_constant_body]. rw foundT exposed.
    cbn -[Classes.eq_dec].
    destruct (Classes.eq_dec (relevance_of_sort s') rel) as [same|different]; [|contradiction].
    eexists. split; [reflexivity|]. exists s. split; [exact comparison|exact Logic.I].
Qed.
Theorem check_constant_complete d
    (typed : on_constant_decl (lift_typing typing) Σ d) :
  eventually (fun fuel =>
    {result : checked_constant (Σ := Σ) (trans_constant_body d) &
      check fuel (trans_constant_body d) = Some result}).
Proof.
  destruct (check_constant_complete_with_agreement d typed) as [bound complete].
  exists bound. intros fuel enough.
  destruct (complete fuel enough) as [result [found agreement]].
  exists result. exact found.
Qed.

End Completeness.
