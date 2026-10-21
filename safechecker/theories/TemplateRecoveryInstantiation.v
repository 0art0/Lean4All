(* Distributed under the terms of the MIT license. *)
(** Positivity of actual recovered terms, uniformly over converted contexts. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require Import TemplateAnnotatedTypingCompleteness PCUICGuardAnnotationInterface
  TemplateBidirectional TemplateAnnotationSearch
  TemplateMetadataCompleteness TemplateElaborationCompleteness TemplateTypingCompleteness
  TemplateFixpointCompleteness TemplateRecoveryBinders TemplateRecoverySkeleton
  TemplateRecoverySkeletonCompleteness PCUICPositivityAnnotations.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Recovery.
Context {cf : checker_flags} {Σ : global_env_ext} (settings : validation_settings Σ)
  (kn : kername) (md : mutual_inductive_body) (i : nat)
  (guard_annotations : @GuardAnnotationInvariant cf).
Local Abbreviation search := (infer_template (sq settings.(validation_environment))
  (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
  (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
  settings.(validation_guard)).

(** A shared fuel bound gives inference and computational structure preservation.
    Positivity, including its reduction rules, transports across that structure. *)
Theorem constructor_recovery_uniform_positive Γ t T
    (typed : typing Σ Γ t T) (positive : positive_cstr Σ kn md i Γ t) :
  eventually (fun fuel => forall Γ', ∥ conv_ctx Σ Γ' Γ ∥ -> forall hw,
    {result : inferred_term (Σ := Σ) Γ' (trans t) &
      (search fuel Γ' hw (trans t) = Some result) *
      (∥ cumulSpec0 typing Σ Γ' Conv t result.π1 T ∥ * positive_cstr Σ kn md i Γ' result.π1)}).
Proof.
  destruct (typed_erasure_inference_complete_guard settings guard_annotations typed)
    as [inference_bound inferences].
  destruct (typed_recovery_skeleton_guard settings guard_annotations t Γ T typed)
    as [shape_bound shapes].
  exists (Nat.max inference_bound shape_bound). intros fuel enough Γ' contexts hw.
  destruct (inferences fuel ltac:(lia) Γ' contexts hw) as [result [found compared]].
  exists result. split; [exact found|]. split; [exact compared|].
  exact (positive_constructor_annotation_transport Σ kn md i Γ t positive Γ' result.π1
    (shapes fuel ltac:(lia) Γ' contexts hw result found)
    (recovered_subject_closed settings Γ' _ result)).
Qed.

Theorem argument_recovery_uniform_positive Γ t T
    (typed : typing Σ Γ t T) (positive : positive_cstr_arg Σ kn md Γ t) :
  eventually (fun fuel => forall Γ', ∥ conv_ctx Σ Γ' Γ ∥ -> forall hw,
    {result : inferred_term (Σ := Σ) Γ' (trans t) &
      (search fuel Γ' hw (trans t) = Some result) *
      (∥ cumulSpec0 typing Σ Γ' Conv t result.π1 T ∥ * positive_cstr_arg Σ kn md Γ' result.π1)}).
Proof.
  destruct (typed_erasure_inference_complete_guard settings guard_annotations typed)
    as [inference_bound inferences].
  destruct (typed_recovery_skeleton_guard settings guard_annotations t Γ T typed)
    as [shape_bound shapes].
  exists (Nat.max inference_bound shape_bound). intros fuel enough Γ' contexts hw.
  destruct (inferences fuel ltac:(lia) Γ' contexts hw) as [result [found compared]].
  exists result. split; [exact found|]. split; [exact compared|].
  exact (positive_argument_annotation_transport Σ kn md Γ t positive Γ' result.π1
    (shapes fuel ltac:(lia) Γ' contexts hw result found)
    (recovered_subject_closed settings Γ' _ result)).
Qed.
End Recovery.
