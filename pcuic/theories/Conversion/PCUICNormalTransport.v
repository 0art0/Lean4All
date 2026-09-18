(* Distributed under the terms of the MIT license. *)
(** Transport of deep derivations along weak-head reduction of the subject.

   A term and its weak-head reducts have the same deep normal form: the
   derivation starts by reducing to the weak-head normal form, which is unique.
   The closure lemma ([COMPLETENESS_PLAN.md], section 3.2) measures only the
   left derivation, and moves the right-hand side freely along reductions
   with these lemmas. The reduct or the expansion is typed by the caller (it
   is an instance of a typed source), so no subject reduction is used: the
   conversion decoration of the new reduction phase comes from
   [deep_whred_typed_sound]. *)

From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICCumulTypingCore PCUICConvStatements.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal
  PCUICNormalReduction PCUICNormalDet PCUICNormalReductionSound.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Transport.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {norm : DeepNormalizationIn Σ}.
Context (boundary : CumulTypingStatement Σ).

Local Abbreviation hTest := (irrelevant_case_test_consistent (Σ := Σ)).

(** A reduct of [t] reduces to the weak-head normal form of [t]. *)
Lemma whred_to_whnf {Γ t t0 v} :
  whred Σ Γ t t0 -> whred Σ Γ t v -> whnf Σ Γ v -> whred Σ Γ t0 v.
Proof using wfΣ.
  intros r0 rv wv. destruct (whred_prefix r0 rv) as [r|r]; [exact r|].
  unfold whred in r. depelim r; [apply whred_refl|].
  exfalso. exact (deep_whnf_nostep_det wv r1).
Qed.

(** The reduction phase of a type, moved to another subject with the same
    weak-head normal form. *)
Lemma red_type_move {Γ A A0 A' s} :
  typing Σ Γ A0 (tSort s) -> whred Σ Γ A0 A' ->
  normal_derivation Σ (nj_red_type Γ A A' s) ->
  normal_derivation Σ (nj_red_type Γ A0 A' s).
Proof using wfΣ norm boundary.
  intros h0 r0 h. depelim h.
  pose proof (cumulSpec0_typing_of_boundary Σ wfΣ boundary _ _ _ _ _ c).2 as hA'.
  apply dn_red_type; [exact h0|exact r0|exact h2|].
  exact (deep_whred_typed_sound hTest Γ A0 A' (tSort s) h0 hA' r0).
Qed.

Lemma deep_type_reduct {Γ A A0 n s} :
  typing Σ Γ A0 (tSort s) -> whred Σ Γ A A0 -> deep_type Σ Γ A n s -> deep_type Σ Γ A0 n s.
Proof using wfΣ norm boundary.
  unfold deep_type. intros h0 r h. depelim h.
  eapply dn_type_red; [|exact h2].
  pose proof h1 as h1'. depelim h1'.
  exact (red_type_move h0 (whred_to_whnf r h1'1 h1'2) h1).
Qed.

Lemma deep_type_expand {Γ A A0 n s} :
  typing Σ Γ A (tSort s) -> whred Σ Γ A A0 -> deep_type Σ Γ A0 n s -> deep_type Σ Γ A n s.
Proof using wfΣ norm boundary.
  unfold deep_type. intros hA r h. depelim h.
  eapply dn_type_red; [|exact h2].
  pose proof h1 as h1'. depelim h1'.
  exact (red_type_move hA (whred_trans r h1'1) h1).
Qed.

(** The same for a term at a type. The type is unchanged. *)
Lemma red_term_move {Γ t t0 t' A s} :
  typing Σ Γ t0 A -> whred Σ Γ t0 t' ->
  normal_derivation Σ (nj_red_term Γ t t' A s) ->
  normal_derivation Σ (nj_red_term Γ t0 t' A s).
Proof using wfΣ norm boundary.
  intros h0 r0 h. depelim h.
  pose proof (cumulSpec0_typing_of_boundary Σ wfΣ boundary _ _ _ _ _ c).2 as ht'.
  apply dn_red_term; [eassumption|exact h0|exact r0|eassumption|].
  exact (deep_whred_typed_sound hTest Γ t0 t' A h0 ht' r0).
Qed.

Lemma deep_normal_move {Γ t t0 n A nA s} :
  typing Σ Γ t0 A ->
  (forall t', whred Σ Γ t t' -> whnf Σ Γ t' -> whred Σ Γ t0 t') ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ t0 n A nA s.
Proof using wfΣ norm boundary.
  unfold deep_normal. intros h0 hr h. depelim h.
  - apply dn_normal_irrel; [exact h0|exact h].
  - eapply dn_normal_red; [exact h1| |exact h3|exact e].
    pose proof h1 as h1'. depelim h1'.
    pose proof h2 as h2'. depelim h2'.
    assert (h0' : typing Σ Γ t0 A').
    { pose proof (cumulSpec0_typing_of_boundary Σ wfΣ boundary _ _ _ _ _ c).2 as hA'.
      eapply type_Cumul; [exact h0|exact hA'|exact c]. }
    exact (red_term_move h0' (hr _ h2'1 h2'2) h2).
Qed.

Lemma deep_normal_reduct {Γ t t0 n A nA s} :
  typing Σ Γ t0 A -> whred Σ Γ t t0 -> deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ t0 n A nA s.
Proof using wfΣ norm boundary.
  intros h0 r. apply (deep_normal_move h0). intros t' rt wt. exact (whred_to_whnf r rt wt).
Qed.

Lemma deep_normal_expand {Γ t t0 n A nA s} :
  typing Σ Γ t A -> whred Σ Γ t t0 -> deep_normal Σ Γ t0 n A nA s -> deep_normal Σ Γ t n A nA s.
Proof using wfΣ norm boundary.
  intros h r. apply (deep_normal_move h). intros t' rt _. exact (whred_trans r rt).
Qed.

End Transport.
