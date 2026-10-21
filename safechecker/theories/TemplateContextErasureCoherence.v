(* Distributed under the terms of the MIT license. *)
(** Two well-formed annotations of the same Template context are convertible.
    A common successful reconstruction supplies all declaration comparisons,
    including the recorded sorts and definition values. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction
  PCUICNormalInjectivity PCUICNormalCertificate.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateContextCompleteness
  TemplateEnvCheck PCUICGuardAnnotationInterface PCUICCaseCacheRepair.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Coherence.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (compatible : @GuardAnnotationInvariant cf).

Theorem typed_context_erasure_conversion {Γ Δ}
    (left_typed : wf_local Σ Γ) (right_typed : wf_local Σ Δ)
    (erased : trans_local Γ = trans_local Δ) :
  ∥ conv_ctx Σ Γ Δ ∥.
Proof.
  destruct (check_context_complete wfΣ hInj hNorm hComparison guards compatible left_typed)
    as [left_bound left_complete].
  destruct (check_context_complete wfΣ hInj hNorm hComparison guards compatible right_typed)
    as [right_bound right_complete].
  pose (fuel := Nat.max left_bound right_bound).
  destruct (left_complete fuel (Nat.le_max_l _ _)) as [left [found_left left_conv]].
  destruct (right_complete fuel (Nat.le_max_r _ _)) as [right [found_right right_conv]].
  pose (subject := fun raw => option_map (fun result => result.π1)
    (check_context (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards fuel raw)).
  assert (left_subject : subject (trans_local Γ) = Some left.π1).
  { unfold subject. now rw found_left. }
  assert (right_subject : subject (trans_local Δ) = Some right.π1).
  { unfold subject. now rw found_right. }
  pose proof (eq_trans (eq_sym left_subject)
    (eq_trans (f_equal subject erased) right_subject)) as common.
  injection common as same. rw -same in right_conv.
  destruct left_conv as [left_conv], right_conv as [right_conv].
  destruct left.π2 as [[common_typed readback]].
  apply sq. eapply (conv_ctx_trans (wfΣ := wfΣ));
    [exact left_typed|exact common_typed| |exact right_conv].
  exact (conv_ctx_sym (wfΣ := wfΣ) common_typed left_typed left_conv).
Qed.

Corollary typing_in_equal_erasure_context {Γ Δ t A}
    (right_typed : wf_local Σ Δ)
    (erased : trans_local Γ = trans_local Δ)
    (typed : typing Σ Γ t A) :
  ∥ typing Σ Δ t A ∥.
Proof.
  destruct (typed_context_erasure_conversion right_typed (typing_wf_local typed) (eq_sym erased))
    as [contexts].
  apply sq. exact (context_conversion_typing (wfΣ := wfΣ) contexts right_typed typed).
Qed.
End Coherence.

Definition repair_local_case_caches Σ (Γ : context) : context :=
  map_context (repair_case_caches Σ) Γ.

Lemma repair_local_case_caches_readback Σ Γ :
  trans_local (repair_local_case_caches Σ Γ) = trans_local Γ.
Proof.
  unfold repair_local_case_caches, map_context, trans_local. rw map_map.
  apply map_ext. intros [na [body|] A s]; unfold trans_decl, map_decl; cbn;
    now rw !repair_case_caches_readback.
Qed.
