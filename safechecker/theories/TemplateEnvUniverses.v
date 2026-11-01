(* Distributed under the terms of the MIT license. *)
(** * The universe conditions of a global environment, decided

    A declaration-by-declaration environment check has three universe
    obligations: [on_global_univs] of the environment's own constraint set,
    and [on_udecl] of the universe declaration each declaration carries.  Both
    are decidable.  Each is a conjunction of two conditions over a finite set
    and one consistency check, and the last is decided through the universe
    graph by [consistent_dec] of [Common.UniversesDec].

    Inductive elimination metadata also checks whether data fields occur
    directly among their constructor's result indices. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UniversesDec UniverseState.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICIndexedSingleton.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".

(** ** [For_all] over a finite set

    A set's own boolean [for_all] decides it, once the predicate is known to
    be a boolean one.  The two sets in play are the levels and the
    constraints. *)

Lemma levelset_for_all_dec (f : Level.t -> bool) s :
  {LevelSet.For_all (fun l => f l = true) s} +
  {~ LevelSet.For_all (fun l => f l = true) s}.
Proof.
  destruct (LevelSet.for_all f s) eqn:e.
  - left. apply LevelSet.for_all_spec; [tc|exact e].
  - right. intro h.
    assert (hb : LevelSet.for_all f s = true)
      by (apply LevelSet.for_all_spec; [tc|exact h]).
    rw hb in e. discriminate e.
Defined.

Lemma ucset_for_all_dec (f : UnivConstraint.t -> bool) s :
  {UnivConstraintSet.For_all (fun c => f c = true) s} +
  {~ UnivConstraintSet.For_all (fun c => f c = true) s}.
Proof.
  destruct (UnivConstraintSet.for_all f s) eqn:e.
  - left. apply UnivConstraintSet.for_all_spec; [tc|exact e].
  - right. intro h.
    assert (hb : UnivConstraintSet.for_all f s = true)
      by (apply UnivConstraintSet.for_all_spec; [tc|exact h]).
    rw hb in e. discriminate e.
Defined.

(** A [For_all] of a predicate that a boolean one decides pointwise.  These
    four decisions are [Defined], not [Qed]: the checker REDUCES them, and an
    opaque [sumbool] stops evaluation dead, as a [vm_compute] of the universe
    check on the empty environment shows. *)
Lemma levelset_For_all_dec {P : Level.t -> Prop} (f : Level.t -> bool)
    (spec : forall l, P l <-> f l = true) s :
  {LevelSet.For_all P s} + {~ LevelSet.For_all P s}.
Proof.
  destruct (levelset_for_all_dec f s) as [yes|no].
  - left. intros l hin. apply (spec l). exact (yes l hin).
  - right. intro h. apply no. intros l hin. apply (spec l). exact (h l hin).
Defined.

Lemma ucset_For_all_dec {P : UnivConstraint.t -> Prop} (f : UnivConstraint.t -> bool)
    (spec : forall c, P c <-> f c = true) s :
  {UnivConstraintSet.For_all P s} + {~ UnivConstraintSet.For_all P s}.
Proof.
  destruct (ucset_for_all_dec f s) as [yes|no].
  - left. intros c hin. apply (spec c). exact (yes c hin).
  - right. intro h. apply no. intros c hin. apply (spec c). exact (h c hin).
Defined.

(** ** The two pointwise conditions *)

(** [is_declared_univ_cstr_levels] is the boolean form of the condition that a
    constraint only mentions declared levels. *)
Lemma declared_univ_cstr_levels_spec' levels c :
  declared_univ_cstr_levels levels c <-> is_declared_univ_cstr_levels levels c = true.
Proof.
  destruct c as [[l1 d] l2]; cbn.
  rw andb_true_iff !LevelSet.subset_spec. reflexivity.
Qed.

Lemma not_in_levelset_spec l s :
  ~ LevelSet.In l s <-> negb (LevelSet.mem l s) = true.
Proof.
  rw negb_true_iff.
  split.
  - intro h. destruct (LevelSet.mem l s) eqn:e; [|reflexivity].
    exfalso. apply h. now apply LevelSet.mem_spec.
  - intros e h. apply LevelSet.mem_spec in h. rw h in e. discriminate e.
Qed.

(** ** The environment's own constraints *)

Definition on_global_univs_dec (c : ContextSet.t) :
  {on_global_univs c} + {~ on_global_univs c}.
Proof.
  unfold on_global_univs.
  destruct (ucset_For_all_dec (is_declared_univ_cstr_levels (global_levels c))
    (declared_univ_cstr_levels_spec' _) (ContextSet.constraints c))
    as [hdecl|hdecl]; [|right; now intros [? _]].
  destruct (levelset_for_all_dec (fun l => negb (Level.is_var l)) (global_levels c))
    as [hvar|hvar]; [|right; now intros [_ [? _]]].
  destruct (consistent_dec (ContextSet.constraints c)) as [hcons|hcons];
    [|right; now intros [_ [_ ?]]].
  left. split; [exact hdecl|]. split; [exact hvar|exact hcons].
Defined.

(** ** A declaration's universe declaration *)

(** Keep the monomorphic constraint representation used by declaration checks.
    Equality here is extensional: finite-set proof fields need not coincide. *)
Definition prepare_ambient_universes (univs : ContextSet.t) :=
 prepare_universes (UnivConstraintSet.union UnivConstraintSet.empty (snd univs)).

Lemma prepare_ambient_universes_constraints univs :
 UnivConstraintSet.Equal (prepared_constraints (prepare_ambient_universes univs))
   (ContextSet.constraints univs).
Proof.
 intro c. change (UnivConstraintSet.In c (UnivConstraintSet.union UnivConstraintSet.empty (snd univs)) <->
   UnivConstraintSet.In c (snd univs)).
 rw UnivConstraintSet.union_spec. split.
 - intros [bad|present]; [now apply UnivConstraintSet.empty_spec in bad|exact present].
 - intros present. now right.
Qed.

Definition on_prepared_udecl_dec (univs : ContextSet.t) (prepared : prepared_universes)
    (same : UnivConstraintSet.Equal (prepared_constraints prepared) (ContextSet.constraints univs)) : forall udecl,
  {on_udecl univs udecl} + {~ on_udecl univs udecl}.
Proof.
  pose (base := prepared_state prepared).
  intro udecl. unfold on_udecl.
  destruct (levelset_For_all_dec
    (fun l => negb (LevelSet.mem l (global_levels univs)))
    (fun l => not_in_levelset_spec l (global_levels univs))
    (levels_of_udecl udecl)) as [hfresh|hfresh]; [|right; now intros [? _]].
  destruct (ucset_For_all_dec
    (is_declared_univ_cstr_levels
      (LevelSet.union (levels_of_udecl udecl) (global_levels univs)))
    (declared_univ_cstr_levels_spec' _) (constraints_of_udecl udecl))
    as [hdecl|hdecl]; [|right; now intros [_ [? _]]].
  pose (extended := extend_universe_state base (levels_of_udecl udecl) (constraints_of_udecl udecl)).
  assert (valid : universe_state_correct extended).
  { apply extend_universe_state_correct, prepared_state_correct. }
  pose proof (universe_state_consistentb_spec extended valid) as spec.
  assert (constraints : UnivConstraintSet.Equal (snd (universe_context extended))
      (UnivConstraintSet.union (constraints_of_udecl udecl) (ContextSet.constraints univs))).
  { change (UnivConstraintSet.Equal
      (UnivConstraintSet.union (constraints_of_udecl udecl) (prepared_constraints prepared))
      (UnivConstraintSet.union (constraints_of_udecl udecl) (ContextSet.constraints univs))).
    intro c. rw !UnivConstraintSet.union_spec (same c). reflexivity. }
  assert (sat_equiv : consistent (universe_context extended).2 <->
      consistent (UnivConstraintSet.union (constraints_of_udecl udecl) (ContextSet.constraints univs))).
  { split; intros [v hv]; exists v; intros c hc; apply hv.
    - exact (proj2 (constraints c) hc).
    - exact (proj1 (constraints c) hc). }
  destruct (universe_state_consistentb extended) eqn:checked.
  - left. split; [exact hfresh|]. split; [exact hdecl|]. now apply sat_equiv, spec.
  - right. intros [_ [_ sat]]. apply <- sat_equiv in sat. apply spec in sat. discriminate.

Defined.

(** An inductive block already prepares its complete declaration constraints.
    Reuse that model when checking admissibility, without extending an ambient
    model a second time. The specification requires the complete constraint set. *)
Definition on_full_prepared_udeclb (univs : ContextSet.t) udecl prepared : bool :=
  if levelset_For_all_dec
    (fun l => negb (LevelSet.mem l (global_levels univs)))
    (fun l => not_in_levelset_spec l (global_levels univs))
    (levels_of_udecl udecl) then
    if ucset_For_all_dec
      (is_declared_univ_cstr_levels
        (LevelSet.union (levels_of_udecl udecl) (global_levels univs)))
      (declared_univ_cstr_levels_spec' _) (constraints_of_udecl udecl) then
      universe_state_consistentb (prepared_state prepared)
    else false
  else false.

Lemma on_full_prepared_udeclb_spec univs udecl prepared
    (same : UnivConstraintSet.Equal (prepared_constraints prepared)
      (UnivConstraintSet.union (constraints_of_udecl udecl) (ContextSet.constraints univs))) :
  on_full_prepared_udeclb univs udecl prepared = true <-> on_udecl univs udecl.
Proof.
  assert (sat_equiv : consistent (prepared_constraints prepared) <->
      consistent (UnivConstraintSet.union (constraints_of_udecl udecl) (ContextSet.constraints univs))).
  { split; intros [v hv]; exists v; intros c hc; apply hv.
    - exact (proj2 (same c) hc).
    - exact (proj1 (same c) hc). }
  pose proof (universe_state_consistentb_spec (prepared_state prepared)
    (prepared_state_correct prepared)) as spec.
  unfold on_full_prepared_udeclb, on_udecl.
  destruct levelset_For_all_dec as [fresh|bad].
  - destruct ucset_For_all_dec as [declared|bad].
    + split.
      * intro checked. split; [exact fresh|]. split; [exact declared|].
        apply sat_equiv. now apply spec.
      * intros [_ [_ sat]]. apply spec. now apply sat_equiv.
    + split; [discriminate|intros [_ [declared _]]; contradiction].
  - split; [discriminate|intros [fresh _]; contradiction].
Qed.

(** Standalone entry point; environment checking lends its shared model. *)
Definition on_udecl_dec (univs : ContextSet.t) :=
 on_prepared_udecl_dec univs (prepare_ambient_universes univs)
   (prepare_ambient_universes_constraints univs).

Lemma on_full_prepared_udeclb_prepare univs udecl :
  on_full_prepared_udeclb univs udecl
    (prepare_universes (UnivConstraintSet.union (constraints_of_udecl udecl)
      (ContextSet.constraints univs))) = is_left (on_udecl_dec univs udecl).
Proof.
  pose proof (on_full_prepared_udeclb_spec univs udecl
    (prepare_universes (UnivConstraintSet.union (constraints_of_udecl udecl)
      (ContextSet.constraints univs))) (fun _ => iff_refl _)) as spec.
  destruct on_full_prepared_udeclb eqn:checked; destruct on_udecl_dec as [valid|invalid]; cbn; try reflexivity.
  - exfalso. apply invalid. now apply spec.
  - exfalso. apply spec in valid. congruence.
Qed.

(** ** The sorts of an inductive's constructors

    [check_ind_sorts] is the last universe condition a block carries.  At a
    propositional sort it is a boolean about the allowed eliminations, and at
    a type sort it asks that every constructor argument's sort be below the
    inductive's, which [leq_universe_dec] decides one sort at a time. *)

Definition prepared_leq_sort_dec p : forall s s',
  {leq_sort (prepared_constraints p) s s'} + {~ leq_sort (prepared_constraints p) s s'}.
Proof.
  pose (compare := prepared_universe_leq_dec p). intros s s'.
  destruct s, s'; cbn.
  all: try (left; exact Logic.I).
  all: try (right; exact (fun h => h)).
  exact (compare _ _).
Defined.

Definition prepared_constructors_smaller_dec p : forall cunivss ind_sort,
  {check_constructors_smaller (prepared_constraints p) cunivss ind_sort} +
  {~ check_constructors_smaller (prepared_constraints p) cunivss ind_sort}.
Proof.
  pose (compare := prepared_leq_sort_dec p). intros cunivss ind_sort.
  unfold check_constructors_smaller.
  apply Forall_dec. intro cunivs.
  apply Forall_dec. intro argsort.
  unfold constructor_arg_smaller.
  destruct (Sort.is_propositional argsort); [left; left; reflexivity|].
  destruct (compare argsort ind_sort) as [small|large];
    [left; right; exact small|right; intros [prop|small]; [discriminate prop|exact (large small)]].
Defined.

Lemma eq_constructor_arg_smaller φ u u' s :
  eq_sort φ u u' -> constructor_arg_smaller φ u s -> constructor_arg_smaller φ u' s.
Proof.
  intros same [prop|small]; [left|right].
  - destruct u, u'; cbn in same, prop |- *; easy.
  - eapply leq_sort_trans; [apply eq_leq_sort; symmetry; exact same|exact small].
Qed.
