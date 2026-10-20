(* Distributed under the terms of the MIT license. *)
(** Positivity through a change of the values substituted for local
    definitions.

    Positivity reduces, so the new values must keep the skeletons of the old:
    any change of computational structure can change what a field reduces
    to. Recovery reconstructs only caches, which the skeleton erases. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICClosed PCUICTyping.
From MetaRocq.SafeChecker Require Import PCUICPositivityPreservation PCUICFreshAbsence
  PCUICPositivityAnnotations.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Substitution.
Context {cf : checker_flags} (Σ : global_env_ext).

Lemma change_substitution_closed kn (Δ Γ : context) (t : term) (σ τ : list term)
    (source_closed : closedn #|Δ| t)
    (source_length : #|Δ| = (#|Γ| + #|σ|)%nat)
    (value_count : #|σ| = #|τ|)
    (target_values : forallb (no_block_occ kn Γ) τ) :
  closedn #|Γ| (subst0 τ t).
Proof.
  apply closedn_subst0.
  - eapply forallb_impl; [|exact target_values]. intros v _.
    unfold no_block_occ. now move/andP=> [cv _].
  - now rw -value_count -source_length.
Qed.

(** Replacing values with the same skeletons preserves positivity of the same
    open constructor telescope. The values may carry different annotations. *)
Theorem positive_constructor_change_substitution kn md i (Δ Γ : context) (t : term) (σ τ : list term)
    (source_closed : closedn #|Δ| t)
    (source_length : #|Δ| = (#|Γ| + #|σ|)%nat)
    (value_count : #|σ| = #|τ|)
    (values : map annotation_skeleton σ = map annotation_skeleton τ)
    (target_values : forallb (no_block_occ kn Γ) τ)
    (positive : positive_cstr Σ kn md i Γ (subst0 σ t)) :
  positive_cstr Σ kn md i Γ (subst0 τ t).
Proof.
  eapply positive_constructor_annotation_transport; [exact positive| |].
  - apply same_annotations_subst; [exact values|reflexivity].
  - eapply change_substitution_closed; eassumption.
Qed.

Theorem positive_argument_change_substitution kn md (Δ Γ : context) (t : term) (σ τ : list term)
    (source_closed : closedn #|Δ| t)
    (source_length : #|Δ| = (#|Γ| + #|σ|)%nat)
    (value_count : #|σ| = #|τ|)
    (values : map annotation_skeleton σ = map annotation_skeleton τ)
    (target_values : forallb (no_block_occ kn Γ) τ)
    (positive : positive_cstr_arg Σ kn md Γ (subst0 σ t)) :
  positive_cstr_arg Σ kn md Γ (subst0 τ t).
Proof.
  eapply positive_argument_annotation_transport; [exact positive| |].
  - apply same_annotations_subst; [exact values|reflexivity].
  - eapply change_substitution_closed; eassumption.
Qed.
End Substitution.
