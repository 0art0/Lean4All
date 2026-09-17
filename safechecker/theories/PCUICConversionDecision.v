(* Distributed under the terms of the MIT license. *)
(** Certified comparison of supplied normal forms; normalization remains an input. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICTypeJoin PCUICRecordEta PCUICCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormalFormEquality
  PCUICNormal PCUICNormalSound PCUICNormalDet PCUICNormalCumulTyping PCUICNormalRecord
  PCUICAlgoConvHybrid PCUICAlgoConvHybridCompleteness PCUICAlgoConvHybridInversion.
From MetaRocq.SafeChecker Require Import PCUICConversionFragment.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Comparison.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {norm : DeepNormalizationIn Σ}.

Lemma normalized_conversion_complete {Γ pb t u A n m nA nB s s'} :
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ u m A nB s' ->
  cumulSpec0 typing Σ Γ pb t u A -> normal_form_eqb Σ n m = true.
Proof using wfΣ norm.
  intros ht hu hc.
  pose proof (hA := (deep_normal_typing Γ t n A nA s ht).1).
  pose proof (hc' := cumulSpec0_change_pb _ _ _ _ _ _ _ hc Conv).
  destruct (deep_conv_normalization_in Γ t u A s hc' hA)
    as [nT [nt [nu [dt [du he]]]]].
  exact (normal_form_eqb_trans _ _ _ _ (deep_normal_unique ht dt).1
    (normal_form_eqb_trans _ _ _ _ he (deep_normal_unique du hu).1)).
Qed.

Context (hIndLF : ind_telescope_let_free Σ) (hCtorLF : ctor_args_let_free Σ).
Let boundary : CumulTypingStatement Σ := deep_cumulSpec0_typing.
Let hParams : @ctor_param_telescope cf Σ :=
  deep_ctor_param_telescope (ind_params_let_free_of_telescope hIndLF).
Let hProjs : @record_proj_telescope cf Σ := deep_record_proj_telescope hIndLF hCtorLF.

Lemma normalized_conversion_sound {Γ pb t u A n m nA nB s s'} :
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ u m A nB s' ->
  normal_form_eqb Σ n m = true -> cumulSpec0 typing Σ Γ pb t u A.
Proof using wfΣ norm hIndLF hCtorLF.
  intros ht hu he.
  destruct (deep_normal_typing Γ t n A nA s ht) as [hAs htA].
  pose proof (hc := (normal_derivation_to_conv boundary hIndLF hCtorLF hParams hProjs _ ht).2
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

(** This wrapper requires the computational fields of [DeepNormalizationIn]. *)
Definition compare_typed_terms Γ pb t u A s
  (ht : typing Σ Γ t A) (hu : typing Σ Γ u A) (hA : typing Σ Γ A (tSort s)) :
  conversion_verdict Γ pb t u A.
Proof.
  destruct (deep_normalization_in Γ t A s ht hA) as [nA [n hn]].
  destruct (deep_normalization_in Γ u A s hu hA) as [nB [m hm]].
  exact (compare_normalization_witnesses hn hm).
Defined.
End Comparison.

Section CheckedEnvironment.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {norm : DeepNormalizationIn Σ}.

(** [None] reports unsupported declaration telescopes, not non-conversion. *)
Definition check_normalized_conversion {Γ pb t u A n m nA nB s s'}
  (ht : deep_normal Σ Γ t n A nA s) (hu : deep_normal Σ Γ u m A nB s') :
  option (conversion_verdict (Σ := Σ) Γ pb t u A).
Proof.
  destruct (check_conversion_telescopes Σ.1) eqn:h.
  - exact (Some (compare_normalization_witnesses (wfΣ := wfΣ)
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
