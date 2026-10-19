(* Distributed under the terms of the MIT license. *)
(** Type comparisons retain independent sorting judgments. Unlike a value
    request, they need not admit a common type before comparison accepts. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICWfUniverses PCUICEquality.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionContexts
  TemplateConversionCorrectness TemplateConversionCompleteness TemplateConversionPositiveSoundness
  TemplateConversionComparisonProgress TemplateConversionOriginProgress
  TemplateMetadataCompleteness TemplateFixpointCompleteness PCUICSafeConversionComplete
  PCUICConversionCongruence PCUICCertifiedComparisonOrder.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Requests.
Context {cf : checker_flags} {Σ : global_env_ext}.

Record template_type_origin := {
  types_left : view_problem (Σ := Σ);
  types_right : view_problem (Σ := Σ);
  types_left_sort : sort;
  types_right_sort : sort;
  types_left_kind : types_left.(problem_kind) = CompareValue;
  types_right_kind : types_right.(problem_kind) = CompareValue;
  types_left_shape : types_left.(problem_type) = tSort types_left_sort;
  types_right_shape : types_right.(problem_type) = tSort types_right_sort;
  types_contexts : ∥ conv_ctx Σ types_left.(problem_context) types_right.(problem_context) ∥
}.

Inductive template_simulation_request :=
| simulation_value (p : origin_view_problem (Σ := Σ))
| simulation_types (p : template_type_origin).

Definition simulation_left (p : template_simulation_request) : view_problem (Σ := Σ) :=
  match p with simulation_value q => q.(origin_request) | simulation_types q => q.(types_left) end.
Definition simulation_right (p : template_simulation_request) : view_problem (Σ := Σ) :=
  match p with simulation_value q => origin_problem q.(request_origin) | simulation_types q => q.(types_right) end.

Definition template_simulation_represents p certificates : Prop :=
  exists left right, certificates = [left; right] /\
    view_problem_represents (simulation_left p) left /\
    view_problem_represents (simulation_right p) right.
Definition template_simulation_supported p :=
  ∥ {certificates & template_simulation_represents p certificates} ∥.
Definition template_simulation_lt := supported_retained_forest_request_lt template_simulation_represents.
Lemma template_simulation_well_founded : well_founded template_simulation_lt.
Proof. exact (supported_retained_forest_request_well_founded template_simulation_represents). Qed.

Lemma template_simulation_origin_lower child parent : origin_forest_lt child parent ->
  template_simulation_lt (simulation_value child) (simulation_value parent).
Proof. exact (fun lower => lower). Qed.

Lemma template_simulation_components_lower child parent
  (supported : template_simulation_supported parent)
  (left : view_problem_retained_lt (simulation_left child) (simulation_left parent))
  (right : view_problem_retained_lt (simulation_right child) (simulation_right parent)) :
  template_simulation_lt child parent.
Proof.
  split; [exact supported|]. intros certificates [l [r [-> [hl hr]]]].
  destruct left as [_ left], right as [_ right].
  destruct (left l hl) as [l' [hl' smallerL]].
  destruct (right r hr) as [r' [hr' smallerR]].
  exists [l';r']. split; [exists l',r'; repeat split; assumption|].
  unfold comparison_forest_lt, comparison_certificate_lt in *.
  cbn [comparison_forest_size]. lia.
Qed.

Definition template_simulation_run declarations p fuel : option bool :=
  match p with
  | simulation_value q => template_origin_run declarations q fuel
  | simulation_types q => template_compare_types
      (template_compare_with fuel (template_compare_worker declarations (template_constraint_universes Σ) fuel))
      (trans_local q.(types_left).(problem_context))
      (trans q.(types_left).(problem_left)) (trans q.(types_right).(problem_left))
  end.
Definition template_simulation_progress declarations p : Type :=
  eventually (fun fuel => ∑ answer, template_simulation_run declarations p fuel = Some answer).
End Requests.

Section Typing.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Definition template_type_self Γ A s (typed : ∥ typing Σ Γ A (tSort s) ∥) : view_problem (Σ := Σ).
Proof.
  refine {| problem_context := Γ; problem_left := A; problem_right := A;
    problem_type := tSort s; problem_sort := Sort.super s; problem_kind := CompareValue;
    problem_left_typed := typed; problem_right_typed := typed; problem_type_sorted := _ |}.
  destruct typed as [typed]. exact (sq (type_Sort Σ Γ s (typing_wf_local typed) (typing_wf_sort wfΣ typed))).
Defined.

Lemma template_type_origin_left (p : template_type_origin (Σ := Σ)) :
  ∥ typing Σ p.(types_left).(problem_context) p.(types_left).(problem_left) (tSort p.(types_left_sort)) ∥.
Proof. pose proof p.(types_left).(problem_left_typed) as typed. now rw p.(types_left_shape) in typed. Qed.
Lemma template_type_origin_right (p : template_type_origin (Σ := Σ)) :
  ∥ typing Σ p.(types_right).(problem_context) p.(types_right).(problem_left) (tSort p.(types_right_sort)) ∥.
Proof. pose proof p.(types_right).(problem_left_typed) as typed. now rw p.(types_right_shape) in typed. Qed.
Lemma template_type_origin_right_common (p : template_type_origin (Σ := Σ)) :
  ∥ typing Σ p.(types_left).(problem_context) p.(types_right).(problem_left) (tSort p.(types_right_sort)) ∥.
Proof.
  pose proof (template_type_origin_left p) as [left].
  pose proof (template_type_origin_right p) as [right].
  pose proof p.(types_contexts) as [contexts]. apply sq.
  exact (context_conversion_typing (wfΣ := wfΣ) contexts (typing_wf_local left) right).
Qed.
End Typing.

Section Decisions.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (compatible : annotation_recursive_compatibility (Σ := Σ))
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Definition template_type_origin_conversion (p : template_type_origin (Σ := Σ)) : Prop :=
  ∥ cumulSpec0 typing Σ p.(types_left).(problem_context) Conv p.(types_left).(problem_left)
    p.(types_right).(problem_left) (tSort p.(types_left_sort)) ∥.

(** This decision is used only in the simulation proof. Sort agreement makes
    the request a usual annotated comparison; disagreement refutes conversion
    by uniqueness of the right type's sort. *)
Definition template_type_origin_decide (p : template_type_origin (Σ := Σ)) :
  conversion_result (template_type_origin_conversion p).
Proof.
  pose proof (template_type_origin_left p) as left.
  pose proof (template_type_origin_right_common wfΣ p) as right.
  assert (ws : wf_sort Σ p.(types_left_sort)).
  { destruct left as [left]. exact (typing_wf_sort wfΣ left). }
  destruct (normal_sort_eqb Σ p.(types_left_sort) p.(types_right_sort)) eqn:sorts.
  - apply normal_sort_eqb_spec in sorts.
    exact (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) left
      (retarget_sort (sq wfΣ) right sorts ws) (sort_of_sort_typing (typing_context left) ws)).
  - refine (ConvError (shape_rejection_error p.(types_left).(problem_left) p.(types_right).(problem_left)) _).
    intros [converted]. destruct right as [right].
    pose proof (same := sort_of_type_unique wfΣ hNorm hInj (cumul_typing wfΣ _ Conv _ _ _ converted).2 right).
    apply normal_sort_eqb_spec in same. rw sorts in same. discriminate same.
Defined.

Lemma template_type_origin_verdict p fuel answer
  (computed : template_simulation_run declarations (simulation_types p) fuel = Some answer) :
  answer = true <-> template_type_origin_conversion p.
Proof.
  pose proof (template_type_origin_left p) as [left].
  pose proof (template_type_origin_right_common wfΣ p) as [right].
  change (template_compare_types
    (template_compare_with fuel (template_compare_worker declarations universes fuel))
    (trans_local p.(types_left).(problem_context))
    (trans p.(types_left).(problem_left)) (trans p.(types_right).(problem_left)) = Some answer) in computed.
  rw (template_compare_types_at_sort declarations universes fuel _ p.(types_left_sort)) in computed.
  split.
  - intro accepted. subst answer.
    destruct (template_conversion_positive_sound wfΣ hInj hNorm hComparison guards compatible translated fuel)
      as [heads readers sorts terms types neutrals typed].
    exact (types _ _ _ _ _ left right computed).
  - intros [converted].
    destruct (template_conversion_complete_on_return wfΣ hInj hNorm hComparison guards compatible translated fuel)
      as [heads terms neutrals typed].
    exact (terms _ _ _ _ _ _ (type_Sort Σ _ _ (typing_wf_local left) (typing_wf_sort wfΣ left))
      left (cumul_typing wfΣ _ Conv _ _ _ converted).2 converted computed).
Qed.

Lemma template_type_origin_agreement p
  (terminates : template_simulation_progress declarations (simulation_types p)) :
  eventually (fun fuel => template_simulation_run declarations (simulation_types p) fuel =
    Some (conversion_answer (template_type_origin_decide p))).
Proof.
  destruct terminates as [bound complete]. exists bound. intros fuel enough.
  destruct (complete fuel enough) as [answer computed].
  pose proof (verdict := template_type_origin_verdict p fuel answer computed).
  destruct (template_type_origin_decide p) as [yes|error no].
  - change (template_simulation_run declarations (simulation_types p) fuel = Some true). rw - ((proj2 verdict) yes). exact computed.
  - destruct answer; [|exact computed]. exfalso. exact (no ((proj1 verdict) eq_refl)).
Qed.

Lemma template_sorted_problem_nonproof (p : view_problem (Σ := Σ)) s
  (shape : p.(problem_type) = tSort s) : Sort.is_sprop p.(problem_sort) = false.
Proof.
  pose proof p.(problem_left_typed) as [typed].
  pose proof p.(problem_type_sorted) as [sorted]. rw shape in typed, sorted.
  pose proof (canonical := type_Sort Σ _ s (typing_wf_local typed) (typing_wf_sort wfΣ typed)).
  rw (sort_is_prop_unique wfΣ hNorm hInj sorted canonical). now destruct s.
Qed.

Lemma template_type_product_select (parent child : template_type_origin (Σ := Σ))
  na sa sb dom cod nb sa' sb' dom' cod'
  (left_shape : parent.(types_left).(problem_left) = tProd na sa sb dom cod)
  (right_shape : parent.(types_right).(problem_left) = tProd nb sa' sb' dom' cod')
  (supported : template_simulation_supported (simulation_types parent))
  (left : product_request_component parent.(types_left).(problem_context) na sa sb dom cod child.(types_left))
  (right : product_request_component parent.(types_right).(problem_context) nb sa' sb' dom' cod' child.(types_right)) :
  template_simulation_lt (simulation_types child) (simulation_types parent).
Proof.
  assert (left_supported : view_problem_supported parent.(types_left)).
  { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ l hl)). }
  assert (right_supported : view_problem_supported parent.(types_right)).
  { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ r hr)). }
  apply (template_simulation_components_lower _ _ supported).
  - unshelve eapply (retained_product_component_lower (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      parent.(types_left) na sa sb dom cod parent.(types_left_sort) parent.(types_left_kind)
      parent.(types_left_shape) (template_sorted_problem_nonproof _ _ parent.(types_left_shape))
      _ left_supported child.(types_left) left).
    rw left_shape. exact (sq (C.dn_red_refl Σ _ _)).
  - unshelve eapply (retained_product_component_lower (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      parent.(types_right) nb sa' sb' dom' cod' parent.(types_right_sort) parent.(types_right_kind)
      parent.(types_right_shape) (template_sorted_problem_nonproof _ _ parent.(types_right_shape))
      _ right_supported child.(types_right) right).
    rw right_shape. exact (sq (C.dn_red_refl Σ _ _)).
Qed.

(** No compatibility of the cached domain or codomain sorts is assumed.
    Each domain is compared at its own sorting judgment. Acceptance alone
    justifies moving the right binder for the subsequent codomain call. *)
Theorem template_type_products_simulation (parent : template_type_origin (Σ := Σ))
  na sa sb dom cod nb sa' sb' dom' cod'
  (left_shape : parent.(types_left).(problem_left) = tProd na sa sb dom cod)
  (right_shape : parent.(types_right).(problem_left) = tProd nb sa' sb' dom' cod')
  (supported : template_simulation_supported (simulation_types parent))
  (earlier : forall child, template_simulation_lt child (simulation_types parent) ->
    template_simulation_progress declarations child) :
  eventually (fun fuel => template_simulation_run declarations (simulation_types parent) fuel =
    Some (conversion_answer (template_type_origin_decide parent))).
Proof.
  apply template_type_origin_agreement.
  destruct (Classes.eq_dec na.(binder_relevance) nb.(binder_relevance)) as [annots|different].
  2: {
    unfold template_simulation_progress, template_simulation_run. rw left_shape right_shape.
    eapply (template_product_relevance_mismatch_progress declarations Σ _ Sort.type0
      (trans (tProd na sa sb dom cod)) (trans (tProd nb sa' sb' dom' cod')) na nb
      (trans dom) (trans dom') (trans cod) (trans cod') different).
    all: exists 1; intros [|fuel] enough; [lia|reflexivity]. }
  pose proof parent.(types_left).(problem_left_typed) as ht. rw left_shape in ht.
  pose proof parent.(types_right).(problem_left_typed) as hu. rw right_shape in hu.
  pose (qDL := template_type_self wfΣ _ dom sa (prod_domain (sq wfΣ) ht)).
  pose (qDR := template_type_self wfΣ _ dom' sa' (prod_domain (sq wfΣ) hu)).
  pose (domain_request := {| types_left := qDL; types_right := qDR;
    types_left_sort := sa; types_right_sort := sa'; types_left_kind := eq_refl;
    types_right_kind := eq_refl; types_left_shape := eq_refl; types_right_shape := eq_refl;
    types_contexts := parent.(types_contexts) |}).
  pose (lower := template_type_product_select parent domain_request na sa sb dom cod nb sa' sb' dom' cod'
    left_shape right_shape supported (or_introl eq_refl) (or_introl eq_refl)).
  pose proof (domain_progress := template_type_origin_agreement domain_request (earlier _ lower)).
  unfold template_simulation_progress, template_simulation_run. rw left_shape right_shape.
  eapply template_dependent_product_progress; [exact annots|exact domain_progress|].
  intro accepted. destruct (template_type_origin_decide domain_request) as [domains|error rejected];
    [|discriminate accepted].
  assert (right_common : ∥ typing Σ parent.(types_left).(problem_context) dom' (tSort sa) ∥).
  { destruct domains as [converted]. exact (sq (cumul_typing wfΣ _ Conv _ _ _ converted).2). }
  assert (sortsA : compare_sort Σ Conv sa sa').
  { destruct right_common as [at_left].
    pose proof (template_type_origin_right_common wfΣ domain_request) as [at_right].
    exact (sort_of_type_unique wfΣ hNorm hInj at_left at_right). }
  pose (qCL := template_type_self wfΣ _ cod sb (prod_codomain (sq wfΣ) ht)).
  pose (qCR := template_type_self wfΣ _ cod' sb' (prod_codomain (sq wfΣ) hu)).
  pose (body_contexts := origin_contexts_vass parent.(types_left).(problem_context)
    parent.(types_right).(problem_context) na nb sa sa' dom dom' parent.(types_contexts)
    annots sortsA domains right_common).
  pose (body_request := {| types_left := qCL; types_right := qCR;
    types_left_sort := sb; types_right_sort := sb'; types_left_kind := eq_refl;
    types_right_kind := eq_refl; types_left_shape := eq_refl; types_right_shape := eq_refl;
    types_contexts := body_contexts |}).
  pose (body_lower := template_type_product_select parent body_request na sa sb dom cod nb sa' sb' dom' cod'
    left_shape right_shape supported (or_intror eq_refl) (or_intror eq_refl)).
  destruct (earlier _ body_lower) as [bound complete]. exists bound. intros fuel enough.
  destruct (complete fuel enough) as [answer computed]. exists answer.
  rw - (trans_local_assumption na sa dom parent.(types_left).(problem_context)). exact computed.
Qed.
End Decisions.

