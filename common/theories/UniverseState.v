(* Distributed under the terms of the MIT license. *)
(** Persistent solver states for algebraic universe constraints.  Building a
    model and querying it are separate operations; extensions share the old
    model and enforce only the new constraints. *)
From Stdlib Require Import ssreflect ssrbool ssrfun.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import uGraph Universes.

Import UnivLoopChecking.UnivLoopChecking.
Import UnivConstraintType.ConstraintType Clauses.FLS.
Set Default Goal Selector "!".

Record universe_state := {
  universe_context : ContextSet.t;
  universe_model_option : option universe_model
}.

Definition universe_state_correct (state : universe_state) : Prop :=
  global_uctx_invariants state.(universe_context) /\
  match state.(universe_model_option) with
  | Some model => model_of_uctx model state.(universe_context)
  | None => ~ consistent state.(universe_context).2
  end.

Definition universe_state_levels levels constraints :=
  LevelSet.remove Level.lzero
    (LevelSet.union levels (univ_constraints_levels constraints)).

Lemma universe_state_levels_correct levels constraints :
  global_uctx_invariants (universe_state_levels levels constraints, constraints).
Proof.
  split.
  - cbn. unfold universe_state_levels. lsets.
  - intros c hc. apply declared_univ_cstr_levels_spec.
    intros l hl. unfold universe_state_levels. cbn.
    rw levelset_add_remove. apply LevelSet.add_spec. right.
    apply LevelSet.union_spec. right.
    apply univ_constraints_levels_spec. exists c. now split.
Qed.

Definition prepare_universe_state levels constraints : universe_state :=
  let context := (universe_state_levels levels constraints, constraints) in
  {| universe_context := context;
     universe_model_option := push_uctx init_model context |}.

Lemma prepare_universe_state_correct levels constraints :
  universe_state_correct (prepare_universe_state levels constraints).
Proof.
  split; [apply universe_state_levels_correct|].
  cbn [prepare_universe_state universe_model_option universe_context].
  destruct push_uctx eqn:built.
  - now apply push_uctx_init_model_sat in built.
  - apply (push_uctx_init_model_unsat (universe_state_levels_correct _ _)) in built.
    exact built.
Qed.

Definition extend_universe_state (state : universe_state) levels constraints : universe_state :=
  let fresh := LevelSet.diff (universe_state_levels levels constraints)
    state.(universe_context).1 in
  let extension := (fresh, constraints) in
  {| universe_context := ContextSet.union extension state.(universe_context);
     universe_model_option :=
       match state.(universe_model_option) with
       | None => None
       | Some model => push_uctx model extension
       end |}.

Lemma extend_universe_state_correct state levels constraints :
  universe_state_correct state ->
  universe_state_correct (extend_universe_state state levels constraints).
Proof.
  intros [inv valid].
  set (fresh := LevelSet.diff (universe_state_levels levels constraints)
    state.(universe_context).1).
  have fresh_no_zero : ~ LevelSet.In Level.lzero fresh.
  { unfold fresh, universe_state_levels. lsets. }
  have declared : declared_univ_cstrs_levels
    (LevelSet.add Level.lzero (LevelSet.union fresh state.(universe_context).1)) constraints.
  { intros c hc. apply declared_univ_cstr_levels_spec. intros l hl.
    have in_levels : LevelSet.In l (univ_constraints_levels constraints).
    { apply univ_constraints_levels_spec. exists c. now split. }
    unfold fresh, universe_state_levels. lsets. }
  split.
  - split.
    + change (~ LevelSet.In Level.lzero (LevelSet.union fresh state.(universe_context).1)).
      destruct inv as [nozero _]. lsets.
    + intros c hc. apply UnivConstraintSet.union_spec in hc as [hc|hc].
      * exact (declared c hc).
      * eapply declared_univ_cstr_levels_spec.
        have old := proj2 inv c hc.
        apply declared_univ_cstr_levels_spec in old.
        move=> l /old hl. cbn. lsets.
  - cbn [extend_universe_state universe_model_option universe_context]. fold fresh.
    destruct state.(universe_model_option) as [model|] eqn:hasmodel.
    + have extension_wf : wf_uctx_ext (UnivLoopChecking.UnivLoopChecking.levels model) (fresh, constraints).
      { destruct valid as [ml mc]. split.
        - intros l hl hm. rw ml in hm.
          apply LevelSet.union_spec in hm as [hm|hm].
          + apply LevelSet.diff_spec in hl as [_ absent]. contradiction.
          + apply LevelSet.singleton_spec in hm. subst l. contradiction.
        - rw ml. intros c hc.
          apply declared_univ_cstr_levels_spec.
          have hd := declared c hc. apply declared_univ_cstr_levels_spec in hd.
          move=> l /hd hl. cbn. lsets. }
      destruct (push_uctx model (fresh, constraints)) as [next|] eqn:pushed.
      * exact (push_uctx_model pushed valid).
      * apply (push_uctx_model_unsat extension_wf) in pushed.
        intros [v sat]. apply pushed. exists v.
        apply satisfies_union in sat as [new old].
        apply satisfies_union. split; [|exact new].
        rw (proj2 valid). apply satisfies_union. split; [exact old|apply satisfies_init].
    + intros [v sat]. apply valid. exists v.
      apply satisfies_union in sat as [_ old]. exact old.
Qed.

(** Query levels absent from the constraints are unconstrained, but still
    need declaring in the solver. This extension does not add assumptions. *)
Definition universe_query_state (state : universe_state) levels : universe_state :=
  if LevelSet.subset levels (LevelSet.add Level.lzero state.(universe_context).1)
  then state
  else extend_universe_state state levels UnivConstraintSet.empty.

Lemma universe_query_state_correct state levels :
  universe_state_correct state ->
  universe_state_correct (universe_query_state state levels).
Proof.
  intro valid. unfold universe_query_state. destruct LevelSet.subset;
    [exact valid|now apply extend_universe_state_correct].
Qed.

Lemma universe_query_state_constraints state levels :
  (universe_query_state state levels).(universe_context).2 =_ucset
    state.(universe_context).2.
Proof.
  unfold universe_query_state. destruct LevelSet.subset; [reflexivity|].
  change (UnivConstraintSet.union UnivConstraintSet.empty state.(universe_context).2 =_ucset state.(universe_context).2). ucsets.
Qed.

Lemma universe_query_state_declared state levels :
  LevelSet.Subset levels
    (LevelSet.add Level.lzero (universe_query_state state levels).(universe_context).1).
Proof.
  unfold universe_query_state. destruct LevelSet.subset eqn:included.
  - now apply LevelSet.subset_spec.
  - change (LevelSet.Subset levels (LevelSet.add Level.lzero
      (LevelSet.union (LevelSet.diff (universe_state_levels levels UnivConstraintSet.empty)
        state.(universe_context).1) state.(universe_context).1))).
    unfold universe_state_levels. lsets.
Qed.

Definition universe_state_check (state : universe_state) (c : UnivConstraint.t) : bool :=
  let state := universe_query_state state (univ_constraints_levels (UnivConstraintSet.singleton c)) in
  match state.(universe_model_option) with
  | Some model => checkb model c
  | None => true
  end.

Lemma universe_state_check_spec state c :
  universe_state_correct state ->
  universe_state_check state c = true <-> valid_cstr state.(universe_context).2 c.
Proof.
  intro valid.
  set (query := universe_query_state state (univ_constraints_levels (UnivConstraintSet.singleton c))).
  have correct : universe_state_correct query by apply universe_query_state_correct.
  have declared : declared_univ_cstr_levels (LevelSet.add Level.lzero query.(universe_context).1) c.
  { apply declared_univ_cstr_levels_spec. intros l hl.
    apply universe_query_state_declared.
    apply univ_constraints_levels_spec. exists c. split; [apply UnivConstraintSet.singleton_spec; reflexivity|exact hl]. }
  have same := universe_query_state_constraints state (univ_constraints_levels (UnivConstraintSet.singleton c)).
  unfold universe_state_check. fold query. destruct correct as [inv model].
  unfold valid_cstr, valid0_cstr, satisfies, UnivConstraintSet.For_all. setoid_rewrite <- same.
  destruct query.(universe_model_option) as [m|].
  - exact (checkb_spec m query.(universe_context) inv model c declared).
  - split; [|reflexivity]. intros _ v sat. exfalso. apply model. now exists v.
Qed.

(** A maximum is bounded if each of its components is dominated by a
    component on the right.  The same level can be compared by its offset,
    and the bottom level has valuation zero. *)
Definition universe_syntactic_leqb (u v : Universe.t) : bool :=
  Universes.LevelExprSet.for_all (fun x =>
    Universes.LevelExprSet.exists_ (fun y =>
      (Level.is_set x.1 || Level.eqb x.1 y.1) && (x.2 <=? y.2)%nat) v) u.

Lemma universe_syntactic_leqb_sound u v :
  universe_syntactic_leqb u v = true -> forall w, val w u <= val w v.
Proof.
  unfold universe_syntactic_leqb.
  intros h w. apply val_ge_caract.
  intros [l n] hi.
  apply Universes.LevelExprSet.for_all_spec in h; [|intros ? ? ->; reflexivity].
  specialize (h _ hi).
  apply Universes.LevelExprSet.exists_spec in h; [|intros ? ? ->; reflexivity].
  destruct h as [[l' n'] [hin h]]. cbn in h.
  apply andb_true_iff in h as [hl hn]. apply Nat.leb_le in hn.
  eapply Nat.le_trans; [|exact (val_In_le v w _ hin)].
  apply orb_true_iff in hl as [hl|hl].
  - destruct l; try discriminate. change (n + 0 <= n' + val w l')%nat.
    lia.
  - destruct (Level.eqb_spec l l') as [same|different]; [|discriminate].
    change (l = l') in same. subst l'.
    change (n + val w l <= n' + val w l)%nat. lia.
Qed.

Definition universe_state_leqb state u v : bool :=
  if eqb u v || universe_syntactic_leqb u v then true
  else universe_state_check state (u, Le, v).

Definition universe_state_eqb state u v : bool :=
  if eqb u v || (universe_syntactic_leqb u v && universe_syntactic_leqb v u) then true
  else universe_state_check state (u, Eq, v).

Lemma universe_state_leqb_spec state u v :
  universe_state_correct state ->
  universe_state_leqb state u v = true <-> Universes.leq_universe state.(universe_context).2 u v.
Proof.
  intro valid. unfold universe_state_leqb. destruct (eqb_spec u v) as [same|different].
  - subst v. split; [intros _ w sat; reflexivity|reflexivity].
  - cbn. destruct (universe_syntactic_leqb u v) eqn:hle.
    + split; [intros _ w _; now apply universe_syntactic_leqb_sound|reflexivity].
    + rw (universe_state_check_spec state _ valid).
      split.
      * intros checked w sat. specialize (checked w sat). now inversion checked.
      * intros checked w sat. constructor. exact (checked w sat).
Qed.

Lemma universe_state_eqb_spec state u v :
  universe_state_correct state ->
  universe_state_eqb state u v = true <-> Universes.eq_universe state.(universe_context).2 u v.
Proof.
  intro valid. unfold universe_state_eqb. destruct (eqb_spec u v) as [same|different].
  - subst v. split; [intros _ w sat; reflexivity|reflexivity].
  - cbn. destruct (universe_syntactic_leqb u v && universe_syntactic_leqb v u) eqn:heq.
    + apply andb_true_iff in heq as [hle hge].
      split; [intros _ w _|reflexivity].
      apply Nat.le_antisymm; now apply universe_syntactic_leqb_sound.
    + rw (universe_state_check_spec state _ valid).
      split.
      * intros checked w sat. specialize (checked w sat). now inversion checked.
      * intros checked w sat. constructor. exact (checked w sat).
Qed.

Definition universe_state_sort_eqb state s t : bool :=
  match s, t with
  | sSProp, sSProp | sProp, sProp => true
  | sType u, sType v => universe_state_eqb state u v
  | _, _ => false
  end.

Lemma universe_state_sort_eqb_spec state s t :
  universe_state_correct state ->
  universe_state_sort_eqb state s t = true <-> eq_sort state.(universe_context).2 s t.
Proof.
  intro valid. destruct s, t; cbn [universe_state_sort_eqb eq_sort eq_sort_];
    try tauto; try (split; [discriminate|contradiction]).
  now apply universe_state_eqb_spec.
Qed.

Definition universe_state_consistentb state : bool :=
  isSome state.(universe_model_option).

Lemma universe_state_consistentb_spec state :
  universe_state_correct state ->
  universe_state_consistentb state = true <-> consistent state.(universe_context).2.
Proof.
  intros [inv valid]. unfold universe_state_consistentb.
  destruct state.(universe_model_option) as [model|]; cbn.
  - split; [|reflexivity]. intros _.
    exists (to_valuation (model_val model)).
    have sat := model_satisfies model. rw (proj2 valid) in sat.
    now apply satisfies_union in sat as [sat _].
  - split; [discriminate|contradiction].
Qed.

Definition universe_state_constraintsb state constraints : bool :=
  let query := universe_query_state state (univ_constraints_levels constraints) in
  match query.(universe_model_option) with
  | Some model => check_constraints_gen (checkb model) constraints
  | None => true
  end.

Lemma universe_state_constraintsb_spec state constraints :
  universe_state_correct state ->
  universe_state_constraintsb state constraints = true <->
    valid_constraints state.(universe_context).2 constraints.
Proof.
  intro valid.
  set (query := universe_query_state state (univ_constraints_levels constraints)).
  have correct : universe_state_correct query by apply universe_query_state_correct.
  have declared : global_uctx_invariants (query.(universe_context).1, constraints).
  { split; [exact (proj1 (proj1 correct))|].
    intros c hc. apply declared_univ_cstr_levels_spec. intros l hl.
    apply universe_query_state_declared. apply univ_constraints_levels_spec.
    exists c. now split. }
  have same := universe_query_state_constraints state (univ_constraints_levels constraints).
  unfold universe_state_constraintsb. fold query. destruct correct as [inv model].
  unfold valid_constraints, valid_constraints0, satisfies, UnivConstraintSet.For_all. setoid_rewrite <- same.
  destruct query.(universe_model_option) as [m|].
  - exact (check_constraints_spec m query.(universe_context) inv model constraints declared).
  - split; [|reflexivity]. intros _ v sat. exfalso. apply model. now exists v.
Qed.
