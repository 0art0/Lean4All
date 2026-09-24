(* Distributed under the terms of the MIT license. *)
(** Certified comparison of supplied normal forms; normalization remains an input. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICTypeJoin PCUICRecordEta
  PCUICCumulTypingCore PCUICCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormalFormEquality
  PCUICNormal PCUICNormalSound PCUICNormalDet PCUICNormalCumulTyping PCUICNormalRecord
  PCUICAlgoConv PCUICAlgoConvCompleteness PCUICAlgoConvInversion
  PCUICDeepNormalize PCUICDeepTypeJoin.
From MetaRocq.SafeChecker Require Import PCUICConversionFragment.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Comparison.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {norm : DeepNormalizationIn Σ}.
Context (boundary : CumulTypingStatement Σ) (hTypeComplete : DeepTypeComparisonComplete Σ).

Lemma normalized_conversion_complete {Γ pb t u A n m nA nB s s'} :
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ u m A nB s' ->
  cumulSpec0 typing Σ Γ pb t u A -> normal_form_eqb Σ n m = true.
Proof using wfΣ hTypeComplete.
  exact (normal_comparison_complete_of_types hTypeComplete Γ pb t u A n m nA nB s s').
Qed.

Context (hIndLF : ind_telescope_let_free Σ) (hCtorLF : ctor_args_let_free Σ).
Let hParams : @ctor_param_telescope cf Σ :=
  deep_ctor_param_telescope (ind_params_let_free_of_telescope hIndLF).
Let hProjs : @record_proj_telescope cf Σ := deep_record_proj_telescope hIndLF hCtorLF.

Lemma normalized_conversion_sound {Γ pb t u A n m nA nB s s'} :
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ u m A nB s' ->
  normal_form_eqb Σ n m = true -> cumulSpec0 typing Σ Γ pb t u A.
Proof using wfΣ norm boundary hIndLF hCtorLF.
  intros ht hu he.
  destruct (deep_normal_typing Γ t n A nA s ht) as [hAs htA].
  pose proof (hc := (normal_derivation_to_conv boundary
    (sort_coherence_deep (wfΣ := wfΣ)) hIndLF hCtorLF hParams hProjs _ ht).2
    _ _ _ _ _ _ (ctx_move_refl (typing_wf_local htA)) hu he
    (cumul_Refl typing Σ Γ Conv A (tSort s) hAs)).
  exact (cumulSpec0_change_pb _ _ _ _ _ _ _ hc pb).
Qed.

Definition conversion_verdict Γ pb t u A : Type :=
  { answer : bool | if answer then ∥ cumulSpec0 typing Σ Γ pb t u A ∥
                    else cumulSpec0 typing Σ Γ pb t u A -> False }.

Definition compare_normalization_witnesses {Γ pb t u A n m nA nB s s'}
  (ht : deep_normal Σ Γ t n A nA s) (hu : deep_normal Σ Γ u m A nB s') :
  conversion_verdict Γ pb t u A.
Proof.
  refine (@exist bool _ (normal_form_eqb Σ n m) _).
  destruct (normal_form_eqb Σ n m) eqn:he.
  - constructor. exact (normalized_conversion_sound ht hu he).
  - intro hc. pose proof (normalized_conversion_complete ht hu hc). congruence.
Defined.

Lemma compare_normalization_witnesses_answer {Γ pb t u A n m nA nB s s'}
  (ht : deep_normal Σ Γ t n A nA s) (hu : deep_normal Σ Γ u m A nB s') :
  proj1_sig (compare_normalization_witnesses (pb := pb) ht hu) = normal_form_eqb Σ n m.
Proof. reflexivity. Qed.

(** Comparison of two typed terms: normalize both with [deep_normalize] and
    decide with [deep_conv_dec]. The sort of the common type comes from
    validity, so no sorting is asked of the caller. *)
Definition compare_typed_terms Γ pb t u A
  (ht : typing Σ Γ t A) (hu : typing Σ Γ u A) : conversion_verdict Γ pb t u A.
Proof.
  destruct (deep_conv_dec (wfΣ := wfΣ) boundary hIndLF hCtorLF hTypeComplete (pb := pb) ht hu) as [hc|hn].
  - exact (exist true (sq hc)).
  - exact (exist false hn).
Defined.

Lemma compare_typed_terms_answer Γ pb t u A
  (ht : typing Σ Γ t A) (hu : typing Σ Γ u A) :
  proj1_sig (compare_typed_terms Γ pb t u A ht hu)
  = normal_form_eqb Σ (deep_nf ht) (deep_nf hu).
Proof.
  unfold compare_typed_terms.
  rewrite <- (deep_conv_dec_answer (wfΣ := wfΣ) boundary hIndLF hCtorLF hTypeComplete (pb := pb) ht hu).
  destruct (deep_conv_dec boundary hIndLF hCtorLF hTypeComplete ht hu); reflexivity.
Qed.
End Comparison.

Section CheckedEnvironment.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {norm : DeepNormalizationIn Σ}.
Context (boundary : CumulTypingStatement Σ) (hTypeComplete : DeepTypeComparisonComplete Σ).

(** [None] reports unsupported declaration telescopes, not non-conversion. *)
Definition check_normalized_conversion {Γ pb t u A n m nA nB s s'}
  (ht : deep_normal Σ Γ t n A nA s) (hu : deep_normal Σ Γ u m A nB s') :
  option (conversion_verdict (Σ := Σ) Γ pb t u A).
Proof.
  destruct (check_conversion_telescopes Σ.1) eqn:h.
  - exact (Some (compare_normalization_witnesses (wfΣ := wfΣ) boundary hTypeComplete
      (check_conversion_telescopes_sound h).1 (check_conversion_telescopes_sound h).2 ht hu)).
  - exact None.
Defined.

Lemma check_normalized_conversion_answer {Γ pb t u A n m nA nB s s'}
  (ht : deep_normal Σ Γ t n A nA s) (hu : deep_normal Σ Γ u m A nB s') :
  option_map (@proj1_sig _ _) (check_normalized_conversion (pb := pb) ht hu) =
  if check_conversion_telescopes Σ.1 then Some (normal_form_eqb Σ n m) else None.
Proof.
  unfold check_normalized_conversion.
  generalize (@check_conversion_telescopes_sound cf Σ).
  generalize (check_conversion_telescopes Σ.1).
  intros b certify. destruct b; reflexivity.
Qed.
End CheckedEnvironment.
