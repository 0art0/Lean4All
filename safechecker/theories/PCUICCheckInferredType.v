(* Distributed under the terms of the MIT license. *)
(** Type checking after inference, using supplied normalization witnesses. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICTypeJoin PCUICRecordEta
  PCUICCumulTyping PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormalFormEquality
  PCUICNormal PCUICNormalSound PCUICNormalDet PCUICNormalCumulTyping PCUICNormalRecord
  PCUICAlgoConvCompleteness PCUICAlgoConvInversion PCUICDeepTypeJoin.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section TypeChecking.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {norm : DeepNormalizationIn Σ}.

Lemma normalized_types_complete {Γ A B nA nB sA sB S} :
  deep_type Σ Γ A nA sA -> deep_type Σ Γ B nB sB ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S) -> normal_form_eqb Σ nA nB = true.
Proof using wfΣ norm.
  intros hA hB hc.
  pose proof (hAS := (cumulSpec0_typing Σ wfΣ norm _ _ _ _ _ hc).1).
  pose proof (hS := type_Sort Σ Γ S (typing_wf_local hAS) (typing_wf_sort wfΣ hAS)).
  destruct (deep_conv_normalization_in Γ A B _ _ hc hS)
    as [nS [n [m [hn [hm he]]]]].
  pose proof (eA := (deep_type_unique hA (deep_normal_sort_type hn)).1).
  pose proof (eB := (deep_type_unique (deep_normal_sort_type hm) hB).1).
  exact (normal_form_eqb_trans _ _ _ _ eA (normal_form_eqb_trans _ _ _ _ he eB)).
Qed.

Context (hIndLF : ind_telescope_let_free Σ) (hCtorLF : ctor_args_let_free Σ).
Let boundary : CumulTypingStatement Σ := cumulSpec0_typing Σ wfΣ norm.
Let hParams : @ctor_param_telescope cf Σ :=
  deep_ctor_param_telescope (ind_params_let_free_of_telescope hIndLF).
Let hProjs : @record_proj_telescope cf Σ := deep_record_proj_telescope hIndLF hCtorLF.
Let hInj := deep_type_ctor_inj boundary hIndLF hCtorLF hParams hProjs.

Definition typing_verdict Γ t B : Type :=
  { answer : bool | if answer then ∥ typing Σ Γ t B ∥ else typing Σ Γ t B -> False }.

Definition check_inferred_type_from_normals {Γ t A B nA nB sA sB}
  (ht : typing Σ Γ t A)
  (hA : deep_type Σ Γ A nA sA) (hB : deep_type Σ Γ B nB sB) :
  typing_verdict Γ t B.
Proof.
  refine (@exist bool _ (normal_form_eqb Σ nA nB) _).
  destruct (normal_form_eqb Σ nA nB) eqn:he.
  - pose proof (hc := normal_derivation_to_conv boundary hIndLF hCtorLF hParams hProjs _ hA
      _ _ _ _ (ctx_move_refl (typing_wf_local ht)) hB he).
    constructor. eapply type_Cumul; [exact ht| |exact hc].
    exact (boundary _ _ _ _ _ hc).2.
  - intro htB.
    destruct (deep_type_agree (wfΣ := wfΣ) irrelevant_case_test_consistent hInj boundary hIndLF
      Γ t t A B A ht htB (cumul_Refl typing Σ Γ Conv t A ht)) as [S hc].
    pose proof (normalized_types_complete hA hB hc). congruence.
Defined.

Lemma check_inferred_type_from_normals_answer {Γ t A B nA nB sA sB}
  (ht : typing Σ Γ t A)
  (hA : deep_type Σ Γ A nA sA) (hB : deep_type Σ Γ B nB sB) :
  proj1_sig (check_inferred_type_from_normals ht hA hB) = normal_form_eqb Σ nA nB.
Proof. reflexivity. Qed.

(** Type inference and a computational normalizer remain caller dependencies. *)
Definition check_inferred_type Γ t A B sA sB
  (ht : typing Σ Γ t A) (hA : typing Σ Γ A (tSort sA)) (hB : typing Σ Γ B (tSort sB)) :
  typing_verdict Γ t B.
Proof.
  destruct (deep_type_normalization_in Γ A sA hA) as [nA dnA].
  destruct (deep_type_normalization_in Γ B sB hB) as [nB dnB].
  exact (check_inferred_type_from_normals ht dnA dnB).
Defined.
End TypeChecking.
