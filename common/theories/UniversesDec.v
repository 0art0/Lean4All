From Stdlib Require Import PArith NArith ZArith Lia ssreflect ssrbool ssrfun Morphisms.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import MRList MROption MRUtils.
From MetaRocq.Common Require Import uGraph UniverseState.
From MetaRocq.Common Require Import Universes.

Import UnivLoopChecking.UnivLoopChecking.
Import UnivConstraintType.ConstraintType.
Import Clauses.FLS.

Definition levels_of_cs (cs : UnivConstraintSet.t) : LevelSet.t :=
  LevelSet.remove Level.lzero (univ_constraints_levels cs).

Lemma levels_of_cs_spec cstr (lvls := levels_of_cs cstr)
  : uGraph.global_uctx_invariants (lvls, cstr).
Proof.
  subst lvls; cbv [levels_of_cs].
  red. cbn. split.
  - move=> /LevelSet.remove_spec => -[] //.
  - move=> cl; cbn => hin.
    apply declared_univ_cstr_levels_spec.
    rw levelset_add_remove; apply levelset_subset_add.
    move=> ls hin'. apply univ_constraints_levels_spec. exists cl. split => //.
Qed.

Definition consistent_dec ctrs : {@consistent ctrs} + {~@consistent ctrs}.
Proof.
  pose proof (@uGraph.is_consistent_spec config.default_checker_flags (levels_of_cs ctrs, ctrs) (levels_of_cs_spec ctrs)) as H.
  destruct uGraph.is_consistent; [ left; apply H | right; intro H'; apply H in H' ]; auto.
Defined.



(* Lemma global_uctx_invariants_subset {ls ls' cs} :
  LevelSet.Subset ls ls' ->
  global_uctx_invariants (ls', cs) ->
  global_uctx_invariants (ls, cs).
Proof.
  intros hs [hnz hu]; red in hu; cbn in hu;
  red; cbn. split => //. now rewrite hs.
  red; cbn. rewrite hs.
Qed. *)


Definition levels_of_cs2 (cs1 cs2 : UnivConstraintSet.t) : LevelSet.t
  := LevelSet.union (levels_of_cs cs1) (levels_of_cs cs2).
Lemma levels_of_cs2_spec cs1 cs2 (lvls := levels_of_cs2 cs1 cs2)
  : uGraph.global_uctx_invariants (lvls, cs1)
    /\ uGraph.global_uctx_invariants (lvls, cs2).
Proof.
  have [hnz hs] := levels_of_cs_spec cs1.
  have [hnz' hs'] := levels_of_cs_spec cs2.
  split.
  - split. move=> /LevelSet.union_spec -[] hz; contradiction.
    red; cbn. rw /lvls /levels_of_cs2 levelset_add_union.
    eapply declared_univ_cstrs_levels_subset. 3:{ apply hs. } lsets. ucsets.
  - split. move=> /LevelSet.union_spec -[] hz; contradiction.
    red; cbn. rw /lvls /levels_of_cs2 levelset_add_union.
    eapply declared_univ_cstrs_levels_subset. 3:{ apply hs'. } lsets. ucsets.
Qed.

Definition levels_of_cscs (cs : ContextSet.t) (cstr : UnivConstraintSet.t) : LevelSet.t
  := LevelSet.union (ContextSet.levels cs) (levels_of_cs2 cstr (ContextSet.constraints cs)).
Lemma levels_of_cscs_spec cs cstr (lvls := levels_of_cscs cs cstr)
  : ~ LevelSet.In Level.lzero (ContextSet.levels cs) ->
    uGraph.global_uctx_invariants (lvls, ContextSet.constraints cs)
    /\ uGraph.global_uctx_invariants (lvls, cstr).
Proof.
  intros csnz.
  destruct (levels_of_cs2_spec cstr (ContextSet.constraints cs)) as [[hnz h] [hnz' h']].
  split.
  - split. subst lvls. rw /levels_of_cscs. cbn.
    move/LevelSet.union_spec. intuition.
    red. rw levelset_add_union. apply global_uctx_invariants_union_or.
    right. apply levels_of_cs2_spec.
  - split. subst lvls. rw /levels_of_cscs. cbn.
    move/LevelSet.union_spec. intuition.
    red. rw levelset_add_union. apply global_uctx_invariants_union_or.
    right. apply levels_of_cs2_spec.
Qed.

Definition levels_of_universe (u : Universe.t) : LevelSet.t := Universe.levels u.

Lemma levels_of_universe_spec u cstr (lvls := levels_of_universe u)
  : levels_declared (lvls, cstr) u.
Proof.
  subst lvls; cbv [levels_of_universe]; cbn [fst snd].
  red. intros le hin. red. cbn. apply LevelSet.add_spec. right.
  apply Universe.levels_spec. now exists le.2; destruct le.
Qed.

Lemma declared_univ_cstrs_levels_spec cstrs : declared_univ_cstrs_levels (univ_constraints_levels cstrs) cstrs.
Proof.
  intros cl hin. apply declared_univ_cstr_levels_spec.
  intros l; rw univ_constraints_levels_spec. exists cl; split => //.
Qed.

(** A declaration owns one prepared model. All of its decision procedures
    borrow this record; the correctness field disappears during extraction. *)
Record prepared_universes := {
  prepared_state : universe_state;
  prepared_state_correct : universe_state_correct prepared_state
}.

Definition prepare_universes constraints : prepared_universes :=
  {| prepared_state := prepare_universe_state LevelSet.empty constraints;
     prepared_state_correct := prepare_universe_state_correct _ _ |}.

Definition prepared_constraints p := p.(prepared_state).(universe_context).2.

Definition prepared_universe_leq_dec p : forall u v,
  {leq_universe (prepared_constraints p) u v} + {~ leq_universe (prepared_constraints p) u v}.
Proof.
  intros u v. pose proof (universe_state_leqb_spec _ u v p.(prepared_state_correct)) as spec.
  destruct (universe_state_leqb p.(prepared_state) u v).
  - left. now apply spec.
  - right. intro valid. apply spec in valid. discriminate.
Defined.

Definition prepared_universe_eq_dec p : forall u v,
  {eq_universe (prepared_constraints p) u v} + {~ eq_universe (prepared_constraints p) u v}.
Proof.
  intros u v. pose proof (universe_state_eqb_spec _ u v p.(prepared_state_correct)) as spec.
  destruct (universe_state_eqb p.(prepared_state) u v).
  - left. now apply spec.
  - right. intro valid. apply spec in valid. discriminate.
Defined.

Definition prepared_constraints_dec p : forall constraints,
  {valid_constraints (prepared_constraints p) constraints} +
  {~ valid_constraints (prepared_constraints p) constraints}.
Proof.
  intro constraints. pose proof (universe_state_constraintsb_spec _ constraints p.(prepared_state_correct)) as spec.
  destruct (universe_state_constraintsb p.(prepared_state) constraints).
  - left. now apply spec.
  - right. intro valid. apply spec in valid. discriminate.
Defined.

(** The boolean computation is separate from its correctness proof so that
    evaluating a decision never unfolds the universe graph metatheory. *)
Definition leq0_universe_check (ϕ : UnivConstraintSet.t) : Universe.t -> Universe.t -> bool :=
  let state := prepare_universe_state LevelSet.empty ϕ in
  universe_state_leqb state.

Lemma leq0_universe_check_spec ϕ u u' :
  leq0_universe_check ϕ u u' = true <-> @leq0_universe ϕ u u'.
Proof.
  exact (universe_state_leqb_spec _ u u' (prepare_universe_state_correct _ _)).
Qed.

(** Partial application prepares the model once, before receiving queries. *)
Definition leq0_universe_dec ϕ := prepared_universe_leq_dec (prepare_universes ϕ).
Definition leq_universe_dec ϕ := leq0_universe_dec ϕ.
Definition eq0_universe_dec ϕ := prepared_universe_eq_dec (prepare_universes ϕ).
Definition eq_universe_dec ϕ := eq0_universe_dec ϕ.

Definition eq_sort__dec {univ eq_universe}
           (eq_universe_dec : forall u u', {@eq_universe u u'} + {~@eq_universe u u'})
           s s'
  : {@eq_sort_ univ eq_universe s s'} + {~@eq_sort_ univ eq_universe s s'}.
Proof.
  cbv [eq_sort_]; repeat destruct ?; auto. all: destruct pst; auto.
Defined.  

Definition eq_sort_dec {ϕ} : forall s s', {@eq_sort ϕ s s'} + {~@eq_sort ϕ s s'} :=
  eq_sort__dec (eq_universe_dec ϕ).

Definition valid_constraints_dec ϕ := prepared_constraints_dec (prepare_universes ϕ).

Definition valid_constraints0_dec ϕ ctrs : {@valid_constraints0 ϕ ctrs} + {~@valid_constraints0 ϕ ctrs}
  := @valid_constraints_dec ϕ ctrs.

Definition is_allowed_elimination_dec allowed u : {@is_allowed_elimination allowed u} + {~@is_allowed_elimination allowed u}.
Proof.
  cbv [is_allowed_elimination is_true]; destruct ?; auto;
    try solve [ repeat decide equality ].
Defined.
