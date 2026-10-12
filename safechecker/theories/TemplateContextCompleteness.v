(* Distributed under the terms of the MIT license. *)
(** Context recovery has one fuel bound for every converted base context.
    Parameters, indices and constructor arguments can therefore be checked
    under the annotations recovered for their preceding declarations. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICConversionBoundary.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICCertifiedNormalizationFuel TemplateBidirectional TemplateAnnotationSearch
  TemplateAnnotationCompleteness TemplateMetadataCompleteness TemplateElaborationCompleteness
  TemplateTypingCompleteness TemplateFixpointCompleteness TemplateEnvWalk TemplateEnvCheck.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma context_readback_assumptions Δ Δ'
    (read : context_adaptation template_adaptation (trans_local Δ) (trans_local Δ')) :
  context_assumptions Δ = context_assumptions Δ'.
Proof.
  unfold context_adaptation, trans_local in read.
  induction Δ as [|[na [b|] A s] Δ ih] in Δ', read |- *;
    destruct Δ' as [|[na' [b'|] A' s'] Δ']; depelim read;
    cbn in *;
    try (destruct d as [_ [bad _]]; contradiction); try reflexivity.
  all: cbn; now rw (ih _ read).
Qed.

Section Completeness.
Context {cf : checker_flags} {Σ : global_env_ext} (w : wf Σ)
  (inj : Property1 Σ) (norm : TypingCertificates.DeepNormalizationIn Σ)
  (comparison : DeclarativeComparisonInjectivity Σ) (budget head : nat)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (rec_compat : annotation_recursive_compatibility (Σ := Σ)).
Local Definition normalize := normalization_from_deep_normalization (sq w) (sq norm)
  (sq inj) (sq comparison) guards.
Local Definition settings : validation_settings Σ :=
  {| validation_environment := w; validation_injectivity := inj;
     validation_normalization := norm; validation_comparison_injectivity := comparison;
     validation_normalizer := normalize; validation_conversion_budget := budget;
     validation_head_fuel := head; validation_guard := guards |}.
Local Abbreviation check := (check_context_rel (sq w) (sq inj) (sq norm)
  (sq comparison) guards budget head).

Definition uniform_context_reconstruction Γ Δ : Type :=
  eventually (fun fuel => forall Γ', ∥ conv_ctx Σ Γ' Γ ∥ -> forall hwΓ',
    {result : checked_context_rel (Σ := Σ) Γ' (trans_local Δ) &
      (check fuel Γ' hwΓ' (trans_local Δ) = Some result) *
      ∥ conv_ctx Σ (Γ' ,,, result.π1) (Γ ,,, Δ) ∥}).

Theorem check_context_rel_complete {Γ Δ}
    (typed : All_local_rel (lift_typing typing Σ) Γ Δ) :
  uniform_context_reconstruction Γ Δ.
Proof.
  induction typed as [|Δ na sd A tail ih available|Δ na sd b A tail ih available].
  - exists 0. intros fuel enough Γ' contexts hwΓ'.
    eexists. split; [reflexivity|exact contexts].
  - destruct available as [unused [s [sorted [same relevance]]]].
    cbn in same. subst s.
    destruct ih as [tail_bound tails].
    destruct (typed_erasure_inference_complete settings rec_compat sorted)
      as [type_bound types].
    exists (Nat.max tail_bound type_bound). intros fuel enough Γ' contexts hwΓ'.
    destruct (tails fuel ltac:(lia) Γ' contexts hwΓ') as [[Δ' hΔ'] [found_tail new_contexts]].
    destruct (types fuel ltac:(lia) (Γ' ,,, Δ') new_contexts (map_squash fst hΔ'))
      as [inferred [found_type subjects]].
    destruct (answered (expose_reconstructed_sort w inj norm normalize head inferred subjects))
      as [[A' [s' hA']] [exposed [domains sorts]]].
    assert (new_relevance : relevance_of_sort s' = na.(binder_relevance)).
    { destruct domains as [domains0]. destruct hA' as [[sorted' readA']].
      exact (reconstructed_domain_relevance w inj norm domains0 sorted' relevance). }
    cbn [check_context_rel trans_local trans_decl snoc List.map vass vdef]. rw found_tail found_type exposed.
    cbn -[Classes.eq_dec check_template].
    destruct (Classes.eq_dec (relevance_of_sort s') na.(binder_relevance)) as [yes|no];
      [|contradiction].
    eexists. split; [reflexivity|].
    exact (sq3 (fun c d h => recovered_assumption_context w inj norm (na := na) c d h)
      new_contexts domains (map_squash fst hA')).
  - destruct available as [body [s [sorted [same relevance]]]].
    cbn in same. subst s.
    destruct ih as [tail_bound tails].
    destruct (typed_erasure_inference_complete settings rec_compat sorted)
      as [type_bound types].
    destruct (typed_erasure_inference_complete settings rec_compat body)
      as [body_bound bodies].
    exists (Nat.max tail_bound (Nat.max type_bound body_bound)).
    intros fuel enough Γ' contexts hwΓ'.
    destruct (tails fuel ltac:(lia) Γ' contexts hwΓ') as [[Δ' hΔ'] [found_tail new_contexts]].
    destruct (types fuel ltac:(lia) (Γ' ,,, Δ') new_contexts (map_squash fst hΔ'))
      as [inferred [found_type subjects]].
    destruct (answered (expose_reconstructed_sort w inj norm normalize head inferred subjects))
      as [[A' [s' hA']] [exposed [domains sorts]]].
    assert (new_relevance : relevance_of_sort s' = na.(binder_relevance)).
    { destruct domains as [domains0]. destruct hA' as [[sorted' readA']].
      exact (reconstructed_domain_relevance w inj norm domains0 sorted' relevance). }
    destruct (bodies fuel ltac:(lia) (Γ' ,,, Δ') new_contexts (map_squash fst hΔ'))
      as [inferred_body [found_body values]].
    destruct (answered (check_reconstructed_cast w inj norm comparison normalize budget head
      (map_squash fst hA') domains inferred_body values))
      as [[b' hb'] [checked agreement]].
    cbn [check_context_rel trans_local trans_decl snoc List.map vass vdef]. rw found_tail found_type exposed.
    cbn -[Classes.eq_dec check_template].
    destruct (Classes.eq_dec (relevance_of_sort s') na.(binder_relevance)) as [yes|no];
      [|contradiction].
    unfold check_template. rw found_body checked.
    eexists. split; [reflexivity|].
    exact (sq4 (fun c d v h => recovered_definition_context w inj norm (na := na) c d v h)
      new_contexts domains agreement (map_squash fst hA')).
Qed.

Theorem check_context_complete {Δ} (typed : wf_local Σ Δ) :
  eventually (fun fuel =>
    {result : ∑ Δ', ∥ on_context (lift_typing typing) Σ Δ' *
      context_adaptation template_adaptation (trans_local Δ) (trans_local Δ') ∥ &
      (check_context (sq w) (sq inj) (sq norm) (sq comparison) guards budget head
        fuel (trans_local Δ) = Some result) * ∥ conv_ctx Σ result.π1 Δ ∥}).
Proof.
  destruct (check_context_rel_complete (All_local_rel_local _ _ typed)) as [bound complete].
  exists bound. intros fuel enough.
  destruct (complete fuel enough [] (sq (cumul_ctx_pb_refl localenv_nil)) (sq localenv_nil))
    as [[Δ' hΔ'] [found contexts]].
  unfold check_context. rw found. eexists. split; [reflexivity|].
  cbn in contexts |- *. unfold app_context in contexts. now rw !app_nil_r in contexts.
Qed.

End Completeness.
