(* Distributed under the terms of the MIT license. *)
(** Deep normalization as a function on well typed terms.

   [DeepNormalizationIn] supplies, for a term typed at a type whose sort is
   known, a normal form of the term and one of its type. Validity supplies
   the sort, so [deep_normalize] needs a typing derivation and nothing else.
   Uniqueness of normal forms makes the result independent of the derivation,
   the binary normalization field makes convertible terms normalize to
   comparator-equal forms, and [normal_derivation_to_conv] turns equal
   normal forms back into a conversion, so comparing the computed normal
   forms decides conversion under the two let-free telescope restrictions. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICValidityFull PCUICTypeJoin PCUICRecordEta PCUICCumulTypingCore
  PCUICCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms
  PCUICNormalFormEquality PCUICNormal PCUICNormalSound PCUICNormalDet
  PCUICNormalCumulTyping PCUICNormalRecord PCUICAlgoConv
  PCUICAlgoConvCompleteness PCUICAlgoConvInversion.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section DeepNormalize.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {norm : DeepNormalizationIn Σ}.

(* ========================================================================== *)
(** * Types                                                                   *)
(* ========================================================================== *)

(** The normal form of a type, from its sorting. *)
Definition deep_type_nf {Γ A s} (hA : typing Σ Γ A (tSort s)) : normal_form :=
  (deep_type_normalization_in Γ A s hA).π1.

Lemma deep_type_nf_spec {Γ A s} (hA : typing Σ Γ A (tSort s)) :
  deep_type Σ Γ A (deep_type_nf hA) s.
Proof. exact (deep_type_normalization_in Γ A s hA).π2. Qed.

(** The normal form depends neither on the sorting derivation nor on the
    sort it names. *)
Lemma deep_type_nf_unique {Γ A s s'}
    (hA : typing Σ Γ A (tSort s)) (hA' : typing Σ Γ A (tSort s')) :
  normal_form_eqb Σ (deep_type_nf hA) (deep_type_nf hA') = true.
Proof using wfΣ.
  exact (deep_type_unique (deep_type_nf_spec hA) (deep_type_nf_spec hA')).1.
Qed.

(* ========================================================================== *)
(** * Terms                                                                   *)
(* ========================================================================== *)

(** The normal form of a well typed term and the normal form of its type.
    The sort of the type comes from validity. *)
Definition deep_normalize {Γ t A} (ht : typing Σ Γ t A) : normal_form × normal_form :=
  let sA := validity_sort_full ht in
  let r := deep_normalization_in Γ t A sA.π1 ht sA.π2 in
  (r.π2.π1, r.π1).

Definition deep_nf {Γ t A} (ht : typing Σ Γ t A) : normal_form :=
  (deep_normalize ht).1.

Definition deep_nf_type {Γ t A} (ht : typing Σ Γ t A) : normal_form :=
  (deep_normalize ht).2.

Lemma deep_normalize_spec {Γ t A} (ht : typing Σ Γ t A) :
  ∑ s, deep_normal Σ Γ t (deep_nf ht) A (deep_nf_type ht) s.
Proof using wfΣ.
  exists (validity_sort_full ht).π1.
  exact (deep_normalization_in Γ t A (validity_sort_full ht).π1 ht
           (validity_sort_full ht).π2).π2.π2.
Qed.

(** Both normal forms are independent of the typing derivation. *)
Lemma deep_nf_unique {Γ t A} (ht ht' : typing Σ Γ t A) :
  normal_form_eqb Σ (deep_nf ht) (deep_nf ht') = true
  × normal_form_eqb Σ (deep_nf_type ht) (deep_nf_type ht') = true.
Proof using wfΣ.
  destruct (deep_normalize_spec ht) as [s h].
  destruct (deep_normalize_spec ht') as [s' h'].
  destruct (deep_normal_unique h h') as [e1 [e2 _]].
  exact (e1, e2).
Qed.

(** The normal form of the type agrees with the normal form computed from
    the type's own sorting. *)
Lemma deep_nf_type_agree {Γ t A s} (ht : typing Σ Γ t A) (hA : typing Σ Γ A (tSort s)) :
  normal_form_eqb Σ (deep_nf_type ht) (deep_type_nf hA) = true.
Proof using wfΣ.
  destruct (deep_normalize_spec ht) as [s' h].
  exact (deep_type_unique (deep_normal_boundary _ _ _ _ _ _ _ h)
           (deep_type_nf_spec hA)).1.
Qed.

(* ========================================================================== *)
(** * Conversion through normal forms                                         *)
(* ========================================================================== *)

(** Convertible terms have comparator-equal normal forms, by the binary
    normalization field and uniqueness. *)
Lemma deep_nf_complete {Γ pb t u A} (ht : typing Σ Γ t A) (hu : typing Σ Γ u A) :
  cumulSpec0 typing Σ Γ pb t u A ->
  normal_form_eqb Σ (deep_nf ht) (deep_nf hu) = true.
Proof using wfΣ.
  intro hc.
  destruct (deep_normalize_spec ht) as [s dt0].
  destruct (deep_normalize_spec hu) as [s' du0].
  pose proof (hA := (deep_normal_typing Γ t _ A _ s dt0).1).
  pose proof (hc' := cumulSpec0_change_pb _ _ _ _ _ _ _ hc Conv).
  destruct (deep_conv_normalization_in Γ t u A s hc' hA)
    as [nT [nt [nu [dt [du he]]]]].
  exact (normal_form_eqb_trans _ _ _ _ (deep_normal_unique dt0 dt).1
           (normal_form_eqb_trans _ _ _ _ he (deep_normal_unique du du0).1)).
Qed.

Section Sound.
Context (hIndLF : ind_telescope_let_free Σ) (hCtorLF : ctor_args_let_free Σ).
Let boundary : CumulTypingStatement Σ := cumulSpec0_typing Σ wfΣ norm.
Let hParams : @ctor_param_telescope cf Σ :=
  deep_ctor_param_telescope (ind_params_let_free_of_telescope hIndLF).
Let hProjs : @record_proj_telescope cf Σ :=
  deep_record_proj_telescope hIndLF hCtorLF.

(** Terms with comparator-equal normal forms are convertible, by
    [normal_derivation_to_conv]. *)
Lemma deep_nf_sound {Γ pb t u A} (ht : typing Σ Γ t A) (hu : typing Σ Γ u A) :
  normal_form_eqb Σ (deep_nf ht) (deep_nf hu) = true ->
  cumulSpec0 typing Σ Γ pb t u A.
Proof using wfΣ norm hIndLF hCtorLF.
  intro he.
  destruct (deep_normalize_spec ht) as [s dt].
  destruct (deep_normalize_spec hu) as [s' du].
  destruct (deep_normal_typing Γ t _ A _ s dt) as [hAs htA].
  pose proof (hc := (normal_derivation_to_conv boundary hIndLF hCtorLF hParams hProjs _ dt).2
    _ _ _ _ _ _ (ctx_move_refl (typing_wf_local htA)) du he
    (cumul_Refl typing Σ Γ Conv A (tSort s) hAs)).
  exact (cumulSpec0_change_pb _ _ _ _ _ _ _ hc pb).
Qed.

(** Conversion is decided by comparing the computed normal forms. *)
Definition deep_conv_dec {Γ pb t u A} (ht : typing Σ Γ t A) (hu : typing Σ Γ u A) :
  cumulSpec0 typing Σ Γ pb t u A + (cumulSpec0 typing Σ Γ pb t u A -> False).
Proof.
  destruct (normal_form_eqb Σ (deep_nf ht) (deep_nf hu)) eqn:he.
  - left. exact (deep_nf_sound ht hu he).
  - right. intro hc. pose proof (deep_nf_complete ht hu hc). congruence.
Defined.

Lemma deep_conv_dec_answer {Γ pb t u A} (ht : typing Σ Γ t A) (hu : typing Σ Γ u A) :
  (if deep_conv_dec (pb := pb) ht hu then true else false)
  = normal_form_eqb Σ (deep_nf ht) (deep_nf hu).
Proof using Type.
  unfold deep_conv_dec.
  generalize (@deep_nf_sound Γ pb t u A ht hu).
  generalize (@deep_nf_complete Γ pb t u A ht hu).
  destruct (normal_form_eqb Σ (deep_nf ht) (deep_nf hu)); reflexivity.
Qed.

End Sound.

End DeepNormalize.
