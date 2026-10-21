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

End Replacement.
