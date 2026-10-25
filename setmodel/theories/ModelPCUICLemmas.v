(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping
  PCUICWeakeningEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker.GuardChecker Require PCUICStructuralGuard PCUICStructuralGuardCorrect.

(* The model is about the structural guard [structural_guard_checker]: it
   and its laws are instances in every file that loads this one. *)
#[global] Existing Instances PCUICStructuralGuard.structural_guard_checker
  PCUICStructuralGuardCorrect.structural_guard_checker_correct.

(** * Lemmas about PCUIC that the model uses

    Upstream removed these from the PCUIC theories as unused there; the
    statements and proofs are those it had. *)

Lemma eq_valuation v v'
      (H1 : forall s, valuation_mono v s = valuation_mono v' s)
      (H2 : forall n, valuation_poly v n = valuation_poly v' n)
  : forall u : sort, Sort.to_csort v u = Sort.to_csort v' u.
Proof.
  intros [| | u]; cbnr. f_equal.
  assert (He : forall e : LevelExpr.t, val v e = val v' e). {
    intros [[] b]; cbnr; rw ?H1 ?H2; reflexivity. }
  eapply val_eq_levels_alg. 2:{ reflexivity. }
  intros l _. specialize (He (l, 0)). now cbn in He.
Qed.

Lemma subst_instance_sort_val' u l v
  : Sort.to_csort v (subst_instance_sort u l) = Sort.to_csort (subst_instance_valuation u v) l.
Proof.
  now apply subst_instance_sort_val.
Qed.

Lemma satisfies_subst_instance {cf : checker_flags} φ φ' u :
  valid_constraints φ' (subst_instance_cstrs u φ) ->
  forall v, satisfies v φ' ->
       satisfies (subst_instance_valuation u v) φ.
Proof.
  intros HH v Hv.
  unfold valid_constraints, valid_constraints0 in HH.
  apply satisfies_subst_instance_ctr; rdest; eauto with univ_subst.
Qed.

Lemma lift_mkApps n k t l :
  lift n k (mkApps t l) = mkApps (lift n k t) (map (map_annot_k (lift n) k) l).
Proof.
  revert n k t; induction l; intros n k t. 1: auto.
  simpl. rw (IHl n k (mkApp a t)). reflexivity.
Qed.

Lemma declared_cstr_levels_sub l l' c :
  LevelSet.Subset l l' ->
  declared_univ_cstr_levels l c -> declared_univ_cstr_levels l' c.
Proof.
  intros sub; unfold declared_univ_cstr_levels.
  destruct c as [[l1 eq] l2]. firstorder.
Qed.

Lemma on_udecl_on_udecl_prop (Σ : global_env) ctx :
  on_udecl Σ.(universes) (Polymorphic_ctx ctx) -> on_udecl_prop Σ (Polymorphic_ctx ctx).
Proof.
  intros [? [? ?]]. red.
  intros x hin. specialize (H0 x hin).
  eapply declared_cstr_levels_sub; tea.
  intros x' hin'.
  eapply LevelSet.union_spec. apply LevelSet.union_spec in hin'.
  intuition auto.
Qed.
