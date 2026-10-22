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
From MetaRocq.Common Require Import config BasicAst Universes UniversesDec.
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

Definition on_udecl_dec (univs : ContextSet.t) (udecl : universes_decl) :
  {on_udecl univs udecl} + {~ on_udecl univs udecl}.
Proof.
  unfold on_udecl.
  destruct (levelset_For_all_dec
    (fun l => negb (LevelSet.mem l (global_levels univs)))
    (fun l => not_in_levelset_spec l (global_levels univs))
    (levels_of_udecl udecl)) as [hfresh|hfresh]; [|right; now intros [? _]].
  destruct (ucset_For_all_dec
    (is_declared_univ_cstr_levels
      (LevelSet.union (levels_of_udecl udecl) (global_levels univs)))
    (declared_univ_cstr_levels_spec' _) (constraints_of_udecl udecl))
    as [hdecl|hdecl]; [|right; now intros [_ [? _]]].
  destruct (consistent_dec (univs_ext_constraints
    (ContextSet.constraints univs) udecl)) as [hsat|hsat];
    [|right; now intros [_ [_ ?]]].
  left. split; [exact hfresh|]. split; [exact hdecl|exact hsat].
Defined.

(** ** The sorts of an inductive's constructors

    [check_ind_sorts] is the last universe condition a block carries.  At a
    propositional sort it is a boolean about the allowed eliminations, and at
    a type sort it asks that every constructor argument's sort be below the
    inductive's, which [leq_universe_dec] decides one sort at a time. *)

Definition leq_sort_dec φ s s' : {leq_sort φ s s'} + {~ leq_sort φ s s'}.
Proof.
  destruct s, s'; cbn.
  all: try (left; exact Logic.I).
  all: try (right; exact (fun h => h)).
  exact (leq_universe_dec φ _ _).
Defined.

Definition check_constructors_smaller_dec φ cunivss ind_sort :
  {check_constructors_smaller φ cunivss ind_sort} +
  {~ check_constructors_smaller φ cunivss ind_sort}.
Proof.
  unfold check_constructors_smaller.
  apply Forall_dec. intro cunivs.
  apply Forall_dec. intro argsort.
  unfold constructor_arg_smaller.
  destruct (Sort.is_propositional argsort); [left; left; reflexivity|].
  destruct (leq_sort_dec φ argsort ind_sort) as [small|large];
    [left; right; exact small|right; intros [prop|small]; [discriminate prop|exact (large small)]].
Defined.

Lemma eq_constructor_arg_smaller φ u u' s :
  eq_sort φ u u' -> constructor_arg_smaller φ u s -> constructor_arg_smaller φ u' s.
Proof.
  intros same [prop|small]; [left|right].
  - destruct u, u'; cbn in same, prop |- *; easy.
  - eapply leq_sort_trans; [apply eq_leq_sort; symmetry; exact same|exact small].
Qed.

(** [check_ind_sorts] is declared in [Type], so the answer is a sum and not a
    [sumbool], although every branch of it is propositional. *)
Definition check_sprop_elimination_dec kelim ctors :
  {check_sprop_elimination kelim ctors} + {~ check_sprop_elimination kelim ctors}.
Proof.
  destruct kelim as [[| |]|]; cbn; try (left; exact I).
  all: destruct ctors as [|cd [|cd' ctors]]; cbn;
    try (left; exact I); try (right; exact (fun h => h));
    exact (constructor_indices_cover_dec cd).
Defined.

Definition check_ind_sorts_dec {cf : checker_flags} (Σ : global_env_ext)
    kelim ctors cdecls ind_finite ind_sort :
  check_ind_sorts Σ kelim ctors cdecls ind_finite ind_sort +
  (check_ind_sorts Σ kelim ctors cdecls ind_finite ind_sort -> False).
Proof.
  unfold check_ind_sorts.
  assert (permissions_dec :
    ((is_allowed_ind_elimination kelim ind_sort = true) \/
      (kelim = None /\ cdecls = [])) +
    (((is_allowed_ind_elimination kelim ind_sort = true) \/
      (kelim = None /\ cdecls = [])) -> False)).
  { destruct (Bool.bool_dec (is_allowed_ind_elimination kelim ind_sort) true)
      as [allowed|forbidden]; [left; left; exact allowed|].
    destruct kelim as [kelim|].
    - right. intros [allowed|[unfinished _]];
        [contradiction|discriminate unfinished].
    - destruct cdecls as [|cd cdecls].
      + left. right. split; reflexivity.
      + right. intros [allowed|[_ empty]];
          [contradiction|discriminate empty]. }
  destruct permissions_dec as [permissions|forbidden];
    [|right; intros [permissions _]; exact (forbidden permissions)].
  destruct (Sort.to_family ind_sort).
  - destruct (check_sprop_elimination_dec kelim ctors) as [bound|invalid];
      [left; split; assumption|right; intros [_ bound]; exact (invalid bound)].
  - destruct (ind_eliminations_subset kelim
      (elim_sort_prop_ind ind_finite cdecls));
      [left; split; [exact permissions|reflexivity]|right; intros [_ invalid]; discriminate invalid].
  - destruct (check_constructors_smaller_dec
      (global_ext_constraints Σ) cdecls ind_sort) as [bounds|invalid].
    + left. split; assumption.
    + right. intros [_ bounds]. exact (invalid bounds).
Defined.
