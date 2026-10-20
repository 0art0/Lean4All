(* Distributed under the terms of the MIT license. *)
(** Positivity when a substituted local value is replaced by another.

    Positivity reduces, so whether a value can be replaced depends on the
    computational structure it contributes, not only on whether it mentions
    the recursive block: [x I] is positive under [x := fun X => X] and not
    under [x := fun X => X -> False]. A replacement is therefore stated as the
    property that it preserves positivity of the terms it is substituted
    into. Values with the same skeleton satisfy it
    ([skeleton_value_replacement]); the two replacements recovery performs
    that are not of this kind are open statements
    ([TemplatePositivityOpenStatements]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICClosed PCUICTyping.
From MetaRocq.SafeChecker Require Import PCUICPositivityPreservation PCUICPositivitySubstitution PCUICPositivityAnnotations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma no_ind_occ_change_substitution kn σ τ
    (values : All2 (fun b b' => no_ind_occ kn b = no_ind_occ kn b') σ τ) t k :
  no_ind_occ kn (subst σ k t) = no_ind_occ kn (subst τ k t).
Proof.
  induction t in k |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold test_predicate, test_branch, test_def, map_def in *;
    cbn in *; solve_all; try easy.
  1: {
    destruct (Nat.leb k n); [|reflexivity].
    destruct (nth_error σ (n - k)) as [b|] eqn:source.
    - destruct (All2_nth_error_Some _ _ values source) as [b' [target same]].
      rw target. unfold lift0. rw !no_ind_occ_lift. exact same.
    - assert (target : nth_error τ (n - k) = None).
      { apply nth_error_None. apply nth_error_None in source. now rw -(All2_length values). }
      now rw target.
  }
  all: repeat progress (f_equal; solve_all).
Qed.

Section Replacement.
Context {cf : checker_flags} (Σ : global_env_ext).

(** Replacing [b] by [b'] at any depth of any term keeps positive arguments
    and positive constructor types positive. *)
Definition positive_value_replacement kn md i (b b' : term) : Type :=
  (no_ind_occ kn b = no_ind_occ kn b') *
  ((forall t k Γ Γ', closedn #|Γ'| (subst [b'] k t) ->
      positive_cstr_arg Σ kn md Γ (subst [b] k t) ->
      positive_cstr_arg Σ kn md Γ' (subst [b'] k t)) *
   (forall t k Γ Γ', closedn #|Γ'| (subst [b'] k t) ->
      positive_cstr Σ kn md i Γ (subst [b] k t) ->
      positive_cstr Σ kn md i Γ' (subst [b'] k t))).

Lemma replacement_occurrences kn md i σ τ
    (values : All2 (positive_value_replacement kn md i) σ τ) :
  All2 (fun b b' => no_ind_occ kn b = no_ind_occ kn b') σ τ.
Proof. eapply All2_impl; [exact values|]. intros b b' replacement. exact replacement.1. Qed.

(** Values that differ only in their caches can always be replaced. *)
Theorem skeleton_value_replacement kn md i b b'
    (same : same_computational_annotations b b') :
  positive_value_replacement kn md i b b'.
Proof.
  assert (values : map annotation_skeleton [b] = map annotation_skeleton [b'])
    by (cbn; now rw same).
  split; [exact (same_annotations_occurrence kn b b' same)|]. split.
  - intros t k Γ Γ' closed positive.
    eapply positive_argument_annotation_transport; [exact positive| |exact closed].
    exact (same_annotations_subst _ _ k t t values eq_refl).
  - intros t k Γ Γ' closed positive.
    eapply positive_constructor_annotation_transport; [exact positive| |exact closed].
    exact (same_annotations_subst _ _ k t t values eq_refl).
Qed.

(** Rebuilding the open body may change erased annotations independently of
    rebuilding the value. The replacement handles the value; annotation
    transport handles the body after substitution. *)
Theorem positive_constructor_replace_annotated_body kn md i b b' Γ Γ' body body'
    (value : positive_value_replacement kn md i b b')
    (original_closed : closedn #|Γ'| (subst0 [b'] body))
    (same : same_computational_annotations body body')
    (closed : closedn #|Γ'| (subst0 [b'] body'))
    (positive : positive_cstr Σ kn md i Γ (subst0 [b] body)) :
  positive_cstr Σ kn md i Γ' (subst0 [b'] body').
Proof.
  pose proof (replaced := value.2.2 body 0 Γ Γ' original_closed positive).
  eapply positive_constructor_annotation_transport; [exact replaced| |exact closed].
  exact (same_annotations_subst [b'] [b'] 0 body body' eq_refl same).
Qed.

Theorem positive_argument_replace_annotated_body kn md i b b' Γ Γ' body body'
    (value : positive_value_replacement kn md i b b')
    (original_closed : closedn #|Γ'| (subst0 [b'] body))
    (same : same_computational_annotations body body')
    (closed : closedn #|Γ'| (subst0 [b'] body'))
    (positive : positive_cstr_arg Σ kn md Γ (subst0 [b] body)) :
  positive_cstr_arg Σ kn md Γ' (subst0 [b'] body').
Proof.
  pose proof (replaced := value.2.1 body 0 Γ Γ' original_closed positive).
  eapply positive_argument_annotation_transport; [exact replaced| |exact closed].
  exact (same_annotations_subst [b'] [b'] 0 body body' eq_refl same).
Qed.
End Replacement.
