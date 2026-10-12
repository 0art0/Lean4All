(* Distributed under the terms of the MIT license. *)
(** Public searches without a fixed inference fuel. A successful search
    returns the bounded checker's certificates. Invalid or unsupported input
    may have no value; finite fuel exhaustion is never a rejection result. *)
From Partial Require Import Util Partial.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import FuelSearch TemplateBidirectional
  TemplateAnnotationSearch TemplateAnnotationRecovery TemplateMetadataCompleteness
  TemplateFixpointCompleteness TemplateEnvWalk TemplateEnvCheck TemplateIndCheck.
From MetaRocq.Template Require Ast.
From Stdlib Require Import ssreflect ssrbool.
Arguments existT [A]%_type_scope P%_function_scope x _.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** These resources contain no inference fuel. Conversion and shallow-head
    budgets control optimizations whose fallbacks are already complete. *)
Record environment_resources {cf : checker_flags} := {
  env_inj : forall Σ : global_env_ext, ∥ wf Σ ∥ -> ∥ Property1 Σ ∥;
  env_norm : forall Σ : global_env_ext, ∥ wf Σ ∥ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥;
  env_comparison_injectivity : forall Σ : global_env_ext, ∥ wf Σ ∥ ->
    ∥ DeclarativeComparisonInjectivity Σ ∥;
  env_guard : forall (Σ : global_env_ext) kind Γ ds,
    {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds};
  env_budget : nat;
  env_head : nat
}.
Arguments environment_resources : clear implicits.

Definition resources_at_fuel {cf} (res : environment_resources cf) fuel : elaboration_resources cf :=
  {| res_inj := res.(env_inj); res_norm := res.(env_norm);
     res_comparison_injectivity := res.(env_comparison_injectivity);
     res_guard := res.(env_guard); res_budget := res.(env_budget);
     res_head := res.(env_head); res_fuel := fuel |}.

Definition resources_without_fuel {cf} (res : elaboration_resources cf) : environment_resources cf :=
  {| env_inj := res.(res_inj); env_norm := res.(res_norm);
     env_comparison_injectivity := res.(res_comparison_injectivity);
     env_guard := res.(res_guard); env_budget := res.(res_budget); env_head := res.(res_head) |}.

Definition check_template_environment {cf} (res : environment_resources cf)
    (raw : Ast.Env.global_env) : partial (checked_global_env template_adaptation block_readback raw) :=
  search_fuel (fun fuel => check_template_environment_bounded (resources_at_fuel res fuel) raw).

Theorem check_template_environment_run {cf} (res : environment_resources cf) raw
    (h : defined (check_template_environment res raw)) :
  exists fuel, check_template_environment_bounded (resources_at_fuel res fuel) raw =
    Some (value (check_template_environment res raw) h).
Proof. exact (search_fuel_run _ h). Qed.

Theorem check_template_environment_defined {cf} (res : environment_resources cf) raw fuel result :
  check_template_environment_bounded (resources_at_fuel res fuel) raw = Some result ->
  defined (check_template_environment res raw).
Proof. exact (search_fuel_defined_at _ fuel result). Qed.

Theorem check_template_environment_sound {cf} (res : environment_resources cf) raw
    (h : defined (check_template_environment res raw)) :
  ∥ wf (value (check_template_environment res raw) h).π1 ∥.
Proof.
  destruct (check_template_environment_run res raw h) as [fuel found].
  exact (check_template_environment_bounded_sound (resources_at_fuel res fuel) raw _ found).
Qed.

Section Terms.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (conversion_budget head_fuel : nat)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Definition infer_template_annotations_unbounded Γ (hwΓ : ∥ wf_local Σ Γ ∥) raw :
    partial (inferred_term (Σ := Σ) Γ raw) :=
  search_fuel (fun fuel => infer_template_annotations wfΣ hInj hNorm hComparison
    conversion_budget head_fuel guards fuel Γ hwΓ raw).

Definition check_template_annotations_unbounded {Γ} (hwΓ : ∥ wf_local Σ Γ ∥) raw {A s}
    (expected : ∥ typing Σ Γ A (tSort s) ∥) : partial (checked_term (Σ := Σ) Γ raw A) :=
  search_fuel (fun fuel => check_template_annotations wfΣ hInj hNorm hComparison
    conversion_budget head_fuel guards fuel hwΓ raw expected).

Context (rec_compat : annotation_recursive_compatibility (Σ := Σ)).

Theorem infer_typed_template_unbounded_complete {Γ t A} (typed : typing Σ Γ t A)
    (hwΓ : ∥ wf_local Σ Γ ∥) :
  defined (infer_template_annotations_unbounded Γ hwΓ (trans t)).
Proof.
  destruct (infer_typed_template_annotations_complete wfΣ hInj hNorm hComparison
    conversion_budget head_fuel guards rec_compat typed hwΓ) as [bound complete].
  destruct (complete bound (Nat.le_refl bound)) as [result [found agreement]].
  exact (search_fuel_defined_at _ bound result found).
Qed.

Theorem check_typed_template_unbounded_complete {Γ t A s} (typed : typing Σ Γ t A)
    (hwΓ : ∥ wf_local Σ Γ ∥) (expected : ∥ typing Σ Γ A (tSort s) ∥) :
  defined (check_template_annotations_unbounded hwΓ (trans t) expected).
Proof.
  destruct (typed_annotation_recovery_complete wfΣ hInj hNorm hComparison
    conversion_budget head_fuel guards rec_compat typed hwΓ expected) as [bound complete].
  destruct (complete bound (Nat.le_refl bound)) as [result [found agreement]].
  exact (search_fuel_defined_at _ bound result found).
Qed.
End Terms.
