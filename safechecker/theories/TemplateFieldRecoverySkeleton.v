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
From MetaRocq.SafeChecker Require Import TemplateAnnotatedTypingCompleteness PCUICGuardAnnotationInterface
  TemplateBidirectional TemplateAnnotationSearch
  TemplateAnnotationCompleteness TemplateMetadataCompleteness TemplateElaborationCompleteness
  TemplateTypingCompleteness TemplateFixpointCompleteness TemplateEnvWalk TemplateEnvCheck
  TemplateContextCompleteness TemplateRecoverySkeleton TemplateRecoverySkeletonCompleteness
  TemplateGlobalHeadCompleteness TemplateGlobalApplicationCompleteness
  TemplateRecoveryOccurrence PCUICPositivityAnnotations TemplateIndCheck TemplateBlockReadback.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Completeness.
Context {cf : checker_flags} {Σ : global_env_ext} (w : wf Σ)
  (inj : Property1 Σ) (norm : TypingCertificates.DeepNormalizationIn Σ)
  (comparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (guard_annotations : @GuardAnnotationInvariant cf).
Local Definition normalize := principal_head_exposure (sq w) (sq inj) (sq norm) (sq comparison).
Local Definition settings : validation_settings Σ :=
  {| validation_environment := w; validation_injectivity := inj;
     validation_normalization := norm; validation_comparison_injectivity := comparison;
     validation_normalizer := normalize; validation_guard := guards |}.
Local Abbreviation check := (check_context_rel (sq w) (sq inj) (sq norm)
  (sq comparison) guards).

Definition uniform_context_skeleton_reconstruction Γ Δ : Type :=
  eventually (fun fuel => forall Γ', ∥ conv_ctx Σ Γ' Γ ∥ -> forall hwΓ',
    {result : checked_context_rel (Σ := Σ) Γ' (trans_local Δ) &
      (check fuel Γ' hwΓ' (trans_local Δ) = Some result) *
      (∥ conv_ctx Σ (Γ' ,,, result.π1) (Γ ,,, Δ) ∥ *
       same_annotation_fields Δ result.π1)}).

Theorem check_context_rel_skeleton_complete {Γ Δ}
    (typed : All_local_rel (lift_typing typing Σ) Γ Δ) :
  uniform_context_skeleton_reconstruction Γ Δ.
Proof.
  induction typed as [|Δ na sd A tail ih available|Δ na sd b A tail ih available].
  - exists 0. intros fuel enough Γ' contexts hwΓ'.
    eexists. split; [reflexivity|]. split; [exact contexts|constructor].
  - destruct available as [unused [s [sorted [same relevance]]]].
    cbn in same. subst s.
    destruct ih as [tail_bound tails].
    destruct (typed_erasure_inference_complete_guard settings guard_annotations sorted)
      as [type_bound types].
    destruct (typed_recovery_skeleton_guard settings guard_annotations _ _ _ sorted)
      as [type_shape_bound type_shapes].
    exists (Nat.max tail_bound (Nat.max type_bound type_shape_bound)). intros fuel enough Γ' contexts hwΓ'.
    destruct (tails fuel ltac:(lia) Γ' contexts hwΓ') as [[Δ' hΔ'] [found_tail [new_contexts tail_shapes]]].
    destruct (types fuel ltac:(lia) (Γ' ,,, Δ') new_contexts (map_squash fst hΔ'))
      as [inferred [found_type subjects]].
    destruct (answered (expose_reconstructed_sort w inj norm normalize inferred subjects))
      as [[A' [s' hA']] [exposed [domains sorts]]].
    assert (new_relevance : relevance_of_sort s' = na.(binder_relevance)).
    { destruct domains as [domains0]. destruct hA' as [[sorted' readA']].
      exact (reconstructed_domain_relevance w inj norm domains0 sorted' relevance). }
    cbn [check_context_rel trans_local trans_decl snoc List.map vass vdef]. rw found_tail found_type exposed.
    cbn -[Classes.eq_dec check_template].
    destruct (Classes.eq_dec (relevance_of_sort s') na.(binder_relevance)) as [yes|no];
      [|contradiction].
    eexists. split; [reflexivity|]. split.
    + exact (sq3 (fun c d h => recovered_assumption_context w inj norm (na := na) c d h)
      new_contexts domains (map_squash fst hA')).
    + constructor; [|exact tail_shapes]. split; [reflexivity|]. split; [reflexivity|].
      pose proof (retained := expose_sort_retains_subject w normalize inferred
        (existT _ A' (existT _ s' hA')) exposed).
      cbn in retained. rw retained.
      exact (type_shapes fuel ltac:(lia) _ new_contexts _ inferred found_type).
  - destruct available as [body [s [sorted [same relevance]]]].
    cbn in same. subst s.
    destruct ih as [tail_bound tails].
    destruct (typed_erasure_inference_complete_guard settings guard_annotations sorted)
      as [type_bound types].
    destruct (typed_recovery_skeleton_guard settings guard_annotations _ _ _ sorted)
      as [type_shape_bound type_shapes].
    destruct (typed_erasure_inference_complete_guard settings guard_annotations body)
      as [body_bound bodies].
    destruct (typed_recovery_skeleton_guard settings guard_annotations _ _ _ body)
      as [body_shape_bound body_shapes].
    exists (Nat.max tail_bound (Nat.max type_bound (Nat.max body_bound
      (Nat.max type_shape_bound body_shape_bound)))).
    intros fuel enough Γ' contexts hwΓ'.
    destruct (tails fuel ltac:(lia) Γ' contexts hwΓ') as [[Δ' hΔ'] [found_tail [new_contexts tail_shapes]]].
    destruct (types fuel ltac:(lia) (Γ' ,,, Δ') new_contexts (map_squash fst hΔ'))
      as [inferred [found_type subjects]].
    destruct (answered (expose_reconstructed_sort w inj norm normalize inferred subjects))
      as [[A' [s' hA']] [exposed [domains sorts]]].
    assert (new_relevance : relevance_of_sort s' = na.(binder_relevance)).
    { destruct domains as [domains0]. destruct hA' as [[sorted' readA']].
      exact (reconstructed_domain_relevance w inj norm domains0 sorted' relevance). }
    destruct (bodies fuel ltac:(lia) (Γ' ,,, Δ') new_contexts (map_squash fst hΔ'))
      as [inferred_body [found_body values]].
    destruct (answered (check_reconstructed_cast w inj norm comparison normalize
      (map_squash fst hA') domains inferred_body values))
      as [[b' hb'] [checked agreement]].
    cbn [check_context_rel trans_local trans_decl snoc List.map vass vdef]. rw found_tail found_type exposed.
    cbn -[Classes.eq_dec check_template].
    destruct (Classes.eq_dec (relevance_of_sort s') na.(binder_relevance)) as [yes|no];
      [|contradiction].
    unfold check_template. rw found_body checked.
    eexists. split; [reflexivity|]. split.
    + exact (sq4 (fun c d v h => recovered_definition_context w inj norm (na := na) c d v h)
      new_contexts domains agreement (map_squash fst hA')).
    + constructor; [|exact tail_shapes]. split; [reflexivity|]. split.
      * cbn. f_equal.
        pose proof (retained := check_inferred_retains_subject w inj norm comparison normalize
          (map_squash fst hA') inferred_body (existT _ b' hb') checked).
        cbn in retained. rw retained.
        exact (body_shapes fuel ltac:(lia) _ new_contexts _ inferred_body found_body).
      * pose proof (retained := expose_sort_retains_subject w normalize inferred
          (existT _ A' (existT _ s' hA')) exposed).
        cbn in retained. rw retained.
        exact (type_shapes fuel ltac:(lia) _ new_contexts _ inferred found_type).
Qed.

Theorem check_context_skeleton_complete {Δ} (typed : wf_local Σ Δ) :
  eventually (fun fuel =>
    {result : ∑ Δ', ∥ on_context (lift_typing typing) Σ Δ' *
      context_adaptation template_adaptation (trans_local Δ) (trans_local Δ') ∥ &
      (check_context (sq w) (sq inj) (sq norm) (sq comparison) guards
        fuel (trans_local Δ) = Some result) *
        (∥ conv_ctx Σ result.π1 Δ ∥ * same_annotation_fields Δ result.π1)}).
Proof.
  destruct (check_context_rel_skeleton_complete (All_local_rel_local _ _ typed)) as [bound complete].
  exists bound. intros fuel enough.
  destruct (complete fuel enough [] (sq (cumul_ctx_pb_refl localenv_nil)) (sq localenv_nil))
    as [[Δ' hΔ'] [found [contexts shapes]]].
  unfold check_context. rw found. eexists. split; [reflexivity|].
  split; [|exact shapes].
  cbn in contexts |- *. unfold app_context in contexts. now rw !app_nil_r in contexts.
Qed.

Lemma checked_template_subject fuel Γ hw raw A s (sorted : ∥ typing Σ Γ A (tSort s) ∥)
    (result : checked_term (Σ := Σ) Γ raw A)
    (found : check_template (sq w) (sq inj) (sq norm) (sq comparison) normalize
      guards fuel hw raw sorted = Some result) :
  inferred_argument_subject (infer_template (sq w) (sq inj) (sq norm) (sq comparison)
    normalize guards fuel) Γ hw raw result.π1.
Proof.
  unfold check_template in found.
  destruct (infer_template (sq w) (sq inj) (sq norm) (sq comparison)
    normalize guards fuel Γ hw raw) as [inferred|] eqn:accepted; [|discriminate found].
  exists inferred. split; [exact accepted|].
  symmetry. exact (check_inferred_retains_subject w inj norm comparison normalize
    sorted inferred result found).
Qed.

Lemma checked_telescope_subjects fuel Γ hw Δ ss hss Ξ hΞ raws result
    (found : check_ctx_inst (sq w) (sq inj) (sq norm) (sq comparison) guards
      fuel Γ hw Δ ss hss Ξ hΞ raws = Some result) :
  All2 (inferred_argument_subject (infer_template (sq w) (sq inj) (sq norm) (sq comparison)
    normalize guards fuel) Γ hw) raws result.π1.
Proof.
  induction Ξ as [|[na [b|] A sd] Ξ ih] in Δ, ss, hss, hΞ, raws, result, found |- *.
  - destruct raws; [|discriminate found]. cbn [check_ctx_inst] in found.
    injection found as equal. subst result. constructor.
  - cbn [check_ctx_inst] in found.
    match type of found with
    | context [check_ctx_inst _ _ _ _ _ _ _ _ ?Δ ?ss ?hs Ξ ?hΞ raws] =>
      destruct (check_ctx_inst (sq w) (sq inj) (sq norm) (sq comparison) guards
        fuel Γ hw Δ ss hs Ξ hΞ raws) as [[args certificate]|] eqn:accepted;
        [pose proof (subjects := ih Δ ss hs hΞ raws _ accepted)|discriminate found]
    end.
    injection found as equal. subst result. exact subjects.
  - destruct raws as [|raw raws]; cbn [check_ctx_inst] in found; [discriminate found|].
    match type of found with
    | context [check_template ?w ?inj ?norm ?comparison ?normalize ?guards ?fuel hw raw ?sorted] =>
      destruct (check_template w inj norm comparison normalize guards fuel hw raw sorted) as [[arg certificate]|] eqn:accepted;
        [pose proof (subject := checked_template_subject fuel Γ hw raw _ _ sorted
          (existT _ arg certificate) accepted)|discriminate found]
    end.
    match type of found with
    | context [check_ctx_inst _ _ _ _ _ _ _ _ ?Δ ?ss ?hs Ξ ?hΞ raws] =>
      destruct (check_ctx_inst (sq w) (sq inj) (sq norm) (sq comparison) guards
        fuel Γ hw Δ ss hs Ξ hΞ raws) as [[args certificate']|] eqn:tail_found;
        [pose proof (subjects := ih Δ ss hs hΞ raws _ tail_found)|discriminate found]
    end.
    injection found as equal. subst result. constructor; assumption.
Qed.

Theorem check_ctx_inst_skeleton {Γ args Ξ} (typed : ctx_inst (typing Σ) Γ args Ξ) :
  eventually (fun fuel => forall Γ', ∥ conv_ctx Σ Γ' Γ ∥ -> forall hw Δ ss hss Ξ' hΞ' raws result,
    raws = map trans args ->
    check_ctx_inst (sq w) (sq inj) (sq norm) (sq comparison) guards
      fuel Γ' hw Δ ss hss Ξ' hΞ' raws = Some result ->
    map annotation_skeleton args = map annotation_skeleton result.π1).
Proof.
  assert (inputs : All (fun a => forall Γ T, typing Σ Γ a T ->
      uniform_recovery_skeleton settings Γ a) args).
  { clear typed. induction args as [|a args ih]; [constructor|].
    constructor; [|exact ih].
    intros Γ0 T typed_a.
    exact (typed_recovery_skeleton_guard settings guard_annotations a Γ0 T typed_a). }
  pose proof (shapes := arguments_uniform_skeleton settings Γ args Ξ typed inputs).
  destruct (eventually_all _ args shapes) as [bound ready].
  exists bound. intros fuel enough Γ' contexts hw Δ ss hss Ξ' hΞ' raws result same_raw found.
  pose proof (subjects := checked_telescope_subjects fuel Γ' hw Δ ss hss Ξ' hΞ' raws result found).
  destruct result as [values certificate]. cbn in subjects |- *.
  rw same_raw in subjects.
  exact (actual_argument_skeletons settings fuel Γ Γ' contexts hw args values
    (ready fuel enough) subjects).
Qed.

Corollary named_constructor_arguments_skeleton_complete params kn ninds u constructor
    (typed : wf_local Σ (params ,,, constructor.(cstr_args))) :
  let raw := trans_constructor_body kn ninds #|params| u constructor in
  eventually (fun fuel => forall params', ∥ conv_ctx Σ params' params ∥ -> forall hwparams',
    {result : checked_context_rel (Σ := Σ) params'
      (name_block_context kn ninds #|params'| u raw.(Ast.Env.cstr_args)) &
      (check fuel params' hwparams'
        (name_block_context kn ninds #|params'| u raw.(Ast.Env.cstr_args)) = Some result) *
      (∥ conv_ctx Σ (params' ,,, result.π1) (params ,,, constructor.(cstr_args)) ∥ *
       same_annotation_fields constructor.(cstr_args) result.π1)}).
Proof.
  intro raw.
  destruct (check_context_rel_skeleton_complete (All_local_env_app_inv typed).2)
    as [bound complete].
  exists bound. intros fuel enough params' contexts hwparams'.
  assert (lengths : #|params'| = #|params|).
  { destruct contexts as [contexts0]. exact (All2_fold_length contexts0). }
  rw lengths (proj1 (translated_constructor_naming kn ninds #|params| u constructor)).
  exact (complete fuel enough params' contexts hwparams').
Qed.

End Completeness.
