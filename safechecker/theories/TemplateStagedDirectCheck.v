(* Distributed under the terms of the MIT license. *)
(** Direct structural checking while a mutual block has only checked arities.
    Pending signatures support type formation; completed declarations alone
    support constructors, projections and elimination. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICComputationalNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
  TemplateStagedEnvironment TemplateStagedConversion TemplateDirectConversionModel
  TemplateBidirectional TemplateDirectCheck TemplateDirectCheckCasts TemplateDirectCheckRecursive
  TemplateDirectCheckCompleteness TemplateDirectCheckAcceptanceHelpers.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition template_direct_infer_staged ds universes valid_sort valid_instance guard raw Γ :=
  @template_direct_infer_terms (staged_completed_view ds) universes
    (staged_direct_signatures ds) (staged_split_backend ds universes)
    valid_sort valid_instance guard raw Γ.

Inductive staged_direct_certificate {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (ds : template_staged_declarations)
    (levels : LevelSet.t) (constraints : UnivConstraintSet.t) (retro : MetaRocq.Common.Environment.Retroknowledge.t)
    (valid_sort : sort -> bool)
    (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
    (Γ : Ast.Env.context) : Prop :=
| certify_staged_direct_context {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} :
    ∥ wf Σ ∥ -> ∥ Property1 Σ ∥ -> ∥ DeclarativeNeutralInjectivity Σ ∥ -> ∥ RetroknowledgeWellformed Σ ∥ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥ ->
    ∥ DeclarativeComparisonInjectivity Σ ∥ ->
    ∥ staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds ∥ ->
    levels = global_ext_levels Σ -> constraints = Σ -> retro = Σ.1.(PCUICEnvironment.retroknowledge) ->
    (forall s, valid_sort s = true <-> wf_sort Σ s) ->
    direct_recursive_guard_spec (Σ := Σ) guard ->
    ∥ ∑ Δ, wf_local Σ Δ * (trans_local Δ = Γ) ∥ ->
    staged_direct_certificate ds levels constraints retro valid_sort guard Γ.

Definition staged_direct_domain {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} ds levels constraints retro valid_sort guard raw Γ
    (certificate : staged_direct_certificate ds levels constraints retro valid_sort guard Γ) :
    defined (template_direct_infer_staged ds (template_environment_universes constraints retro (staged_quot_names_of ds))
      valid_sort (direct_instanceb levels constraints) guard raw Γ).
Proof.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts guarded [context]].
  destruct context as [Δ [wfΔ erased]]. subst Γ levels constraints retro.
  try rw (staged_quot_names_translated _ _ translated).
  exact (template_direct_model_infer_terms_total
    (staged_direct_check_model wfΣ hInj hHeads hNorm hComparison ds translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts
    (direct_instanceb_spec _ _) guard guarded raw Δ wfΔ).
Qed.

Definition infer_template_direct_staged {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} ds levels constraints retro valid_sort guard raw Γ
    (certificate : staged_direct_certificate ds levels constraints retro valid_sort guard Γ) : option Ast.term :=
  value (template_direct_infer_staged ds (template_environment_universes constraints retro (staged_quot_names_of ds))
    valid_sort (direct_instanceb levels constraints) guard raw Γ)
    (staged_direct_domain ds levels constraints retro valid_sort guard raw Γ certificate).

Theorem infer_template_direct_staged_sound {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} ds levels constraints retro valid_sort guard raw Γ certificate A :
  infer_template_direct_staged ds levels constraints retro valid_sort guard raw Γ certificate = Some A ->
  ∥ ∑ (cf : checker_flags) (Σ : global_env_ext) Δ t T,
      All_local_env (lift_typing1 (@typing cf gc Σ)) Δ * (trans_local Δ = Γ) * @typing cf gc Σ Δ t T *
      template_adaptation raw (trans t) * (trans T = A) ∥.
Proof.
  intro accepted. pose proof (computed := proj2 (hasdef_equiv _ _ _) accepted). clear accepted.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts guarded [context]].
  destruct context as [Δ [wfΔ erased]]. subst Γ levels constraints retro.
  revert computed. try rw (staged_quot_names_translated _ _ translated). intro computed.
  destruct (template_direct_model_infer_terms_sound
    (staged_direct_check_model wfΣ hInj hHeads hNorm hComparison ds translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts
    (direct_instanceb_spec _ _) guard guarded raw Δ A wfΔ computed) as [[t [T [[typed adapted] erasedT]]]].
  apply sq. exists cf, Σ, Δ, t, T. repeat split; assumption || reflexivity.
Qed.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) {hretroW : RetroknowledgeWellformed Σ}
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) ds
  (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds)
  (valid_sort : sort -> bool) (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (sound_guard : direct_recursive_guard_spec (Σ := Σ) guard)
  (complete_guard : direct_recursive_guard_complete (Σ := Σ) guard).

Local Definition staged_direct_settings : direct_complete_settings Σ := {|
  direct_complete_model := staged_direct_check_model wfΣ hInj hHeads hNorm hComparison ds translated;
  direct_complete_sort := valid_sort;
  direct_complete_instance := direct_instanceb (global_ext_levels Σ) Σ;
  direct_complete_sorts := sorts;
  direct_complete_instances := direct_instanceb_spec _ _;
  direct_complete_guard := guard;
  direct_complete_guard_sound := sound_guard;
  direct_complete_guard_total := complete_guard |}.

Theorem template_direct_infer_staged_complete Γ t A (typed : typing Σ Γ t A) :
  exists T, template_direct_infer_staged ds (template_universes Σ)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) guard (trans t) (trans_local Γ) ↦ Some (trans T) /\
    ∥ typing Σ Γ t T ∥.
Proof.
  destruct (template_direct_infer_terms_complete staged_direct_settings typed)
    as [view [T [inferred computed]]].
  exists T. split; assumption.
Qed.

Theorem infer_template_direct_staged_complete Γ t A certificate (typed : typing Σ Γ t A) :
  exists T, infer_template_direct_staged ds (global_ext_levels Σ) Σ Σ.1.(PCUICEnvironment.retroknowledge) valid_sort guard
    (trans t) (trans_local Γ) certificate = Some (trans T) /\ ∥ typing Σ Γ t T ∥.
Proof.
  destruct (template_direct_infer_staged_complete _ _ _ typed) as [T [computed inferred]].
  exists T. split; [|exact inferred].
  unfold infer_template_direct_staged. match goal with |- value _ ?d = _ => generalize d end. rw (staged_quot_names_translated _ _ translated). intro h.
  exact (proj1 (hasdef_equiv _ _ _) computed).
Qed.
(** State the inferred type's agreement explicitly, in addition to its typing
    witness. These annotated terms and their sorts remain under squash. *)
Theorem infer_template_direct_staged_type_agreement Γ t A certificate (typed : typing Σ Γ t A) :
  exists T, infer_template_direct_staged ds (global_ext_levels Σ) Σ Σ.1.(PCUICEnvironment.retroknowledge) valid_sort guard
    (trans t) (trans_local Γ) certificate = Some (trans T) /\
    ∥ ∑ s, typing Σ Γ t T * typing Σ Γ T (tSort s) *
      cumulSpec0 typing Σ Γ Conv T A (tSort s) ∥.
Proof.
  destruct (infer_template_direct_staged_complete _ _ _ certificate typed)
    as [T [computed [inferred]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [s sorted].
  exists T. split; [exact computed|].
  apply sq. exists s. split; [now split|].
  exact (ComputationalSoundness.typing_types_comparison wfΣ inferred typed sorted).
Qed.
End Completeness.
