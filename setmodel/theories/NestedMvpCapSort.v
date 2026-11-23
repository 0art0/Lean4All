(** * Run 117 (T2 / D116-2): the sort of a capture binder, up to the oracle

    [mvp_cap_binder_wb] (NestedMvpTarget.v) accepted a capture binder
    [x : B] with recorded sort [s'] only when the application-aware
    inference returns literally [tSort s'].  For a template container at
    one of its own levels, e.g. [def@{l l} (Up Sort.t) (Up term)], the
    inference returns the literal [Type{0, BasicAst.191, l}] while the
    binder is annotated [Type{l}]: the two sorts are equal under the
    constraints, and not syntactically.

    [mvp_cap_sort_cvb lk L B s'] is the conversion-aware comparison: the
    inference returns some [tSort s], and [s], [s'] are equal for the
    oracle ([mvp_seqb]: syntactic equality, or the two inequalities
    answered by the oracle), both sorts having their levels in [L]
    ([mvp_levels_wb]; the inferred sort is tested too, so that soundness
    needs no well-formedness of the environment).

    Decidable restriction (documented in NESTED_MODEL_HANDOFF.md, run 117):
    only the sort is compared up to the oracle; the binder type itself is
    still inferred by the strict application-aware inference.

    [mvp_cap_sort_cvb_sound]: the binder type has the recorded sort
    (the inferred typing, [conv_Sort] and [type_Conv]; existing rules
    only, universe facts from the oracle [mvp_upb] alone). *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICGuardSpecification PCUICWfUniverses.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpBetaChain.
Set Default Goal Selector "!".

Section CapSort.
Context (lk : kername -> option global_decl) {orc : mvp_orc}.

Definition mvp_cap_sort_cvb (L : LevelSet.t) (B : term) (s' : Sort.t) : bool :=
  match mvp_infer_app lk mvp_poly_inst [] B with
  | Some (tSort s) =>
    if mvp_seqb s s' then if mvp_levels_wb L (tSort s) then mvp_levels_wb L (tSort s') else false else false
  | _ => false
  end.

Lemma mvp_cap_sort_cvb_inv L B s' : mvp_cap_sort_cvb L B s' ->
  ∑ s, (mvp_infer_app lk mvp_poly_inst [] B = Some (tSort s)) × (mvp_seqb s s' = true) ×
       (mvp_levels_wb L (tSort s) = true) × (mvp_levels_wb L (tSort s') = true).
Proof.
  rewrite /mvp_cap_sort_cvb. destruct (mvp_infer_app lk mvp_poly_inst [] B) as [T|]; [|discriminate].
  destruct T; try discriminate.
  destruct (mvp_seqb _ s') eqn:e; [|discriminate].
  destruct (mvp_levels_wb L (tSort _)) eqn:e'; [|discriminate].
  intros h. eexists. repeat split; [exact e|exact e'|exact h].
Qed.

(** The literal comparison is an instance. *)
Lemma mvp_cap_sort_cvb_of_app L B s' :
  mvp_check_app lk mvp_poly_inst [] B (tSort s') -> mvp_levels_wb L (tSort s') -> mvp_cap_sort_cvb L B s'.
Proof.
  rewrite /mvp_check_app /mvp_cap_sort_cvb. destruct (mvp_infer_app lk mvp_poly_inst [] B) as [T|]; [|discriminate].
  intros e. apply eqb_eq in e. subst T. intros h. rewrite /mvp_seqb eqb_refl. cbn [orb]. rewrite h. reflexivity.
Qed.

Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}.

Theorem mvp_cap_sort_cvb_sound (Σ : global_env_ext)
  (hlk : forall k, lk k = lookup_env Σ.1 k) {hup : mvp_up_sound (global_constraints Σ.1)} L B s' :
  LevelSet.Subset L (global_ext_levels Σ) -> mvp_levels_wb L B ->
  mvp_cap_sort_cvb L B s' -> Σ ;;; [] |- B : tSort s'.
Proof.
  intros hL hB h. destruct (mvp_cap_sort_cvb_inv _ _ _ h) as [s [hi [he [hs hs']]]].
  have hwB : wf_universes Σ B := mvp_levels_wb_wf (cf := cf) Σ L B hL hB.
  have tB : Σ ;;; [] |- B : tSort s
    := mvp_infer_app_sound lk mvp_poly_inst (gc := gc) Σ hlk (mvp_poly_inst_sound Σ) (hup := hup) B [] _ hi localenv_nil hwB.
  have w : wf_sort Σ s.
  { have h' := mvp_levels_wb_wf (cf := cf) Σ L _ hL hs. cbn in h'. now apply/wf_sort_reflect. }
  have w' : wf_sort Σ s'.
  { have h' := mvp_levels_wb_wf (cf := cf) Σ L _ hL hs'. cbn in h'. now apply/wf_sort_reflect. }
  have hsd := mvp_up_sound_ext Σ hup.
  refine (type_Conv _ _ _ _ _ _ tB (type_Sort _ _ _ localenv_nil w') _).
  exact (conv_Sort typing Σ [] s s' localenv_nil w w' (mvp_seqb_sound (hs := hsd) s s' he)).
Qed.
End CapSort.
