(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool Compare_dec Wf_nat.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config UnivConstraintType Universes.

(** * Run 261: the levels below a universe, closed under the constraints

    [lvl_leqcb] ([ModelSatLvl]) uses one constraint per expression.  In the
    real environments a free field's sort is below the block's only through
    a chain of constraints (e.g. [BasicAst.625 <= All_Forall.78 =
    PCUICTyping.118]).  [downset φ u0] collects levels [l] with
    [val v l <= val v u0] for every [v] satisfying [φ]: starting from the
    levels of [u0], a constraint whose upper side has only such levels
    (with no shift) adds the levels of its lower side ([Eq] both ways).
    Each constraint is used once; the recursion is well founded on the
    number of unused constraints (no fuel).  [clos_cs φ s0] adds
    [l <= u0] for the collected levels; it is satisfied wherever [φ] is
    ([clos_cs_sat]). *)

Definition lv_in (D : LevelSet.t) (l : Level.t) : bool := LevelSet.mem l D.

Definition addl (D : LevelSet.t) (ls : list Level.t) : LevelSet.t :=
  fold_left (fun D l => LevelSet.add l D) ls D.

Definition dom_in (D : LevelSet.t) (u : Universe.t) : bool :=
  forallb (fun e : LevelExpr.t => Nat.eqb e.2 0 && ((e.1 == Level.lzero) || lv_in D e.1))
    (LevelExprSet.elements u).

Definition fires (D : LevelSet.t) (c : UnivConstraint.t) : bool :=
  let '(u1, ct, u2) := c in
  dom_in D u2 || match ct with ConstraintType.Eq => dom_in D u1 | _ => false end.

Definition news (D : LevelSet.t) (c : UnivConstraint.t) : list Level.t :=
  let '(u1, ct, u2) := c in map fst (LevelExprSet.elements (if dom_in D u2 then u1 else u2)).

Fixpoint dgo (rem : list UnivConstraint.t) (D : LevelSet.t) (acc : Acc lt #|rem|) {struct acc} : LevelSet.t :=
  let rem' := filter (fun c => negb (fires D c)) rem in
  match lt_dec #|rem'| #|rem| with
  | left h => dgo rem' (addl D (concat (map (news D) (filter (fires D) rem)))) (Acc_inv acc h)
  | right _ => D
  end.

Definition downset (φ : UnivConstraintSet.t) (u0 : Universe.t) : list Level.t :=
  LevelSet.elements (dgo (UnivConstraintSet.elements φ) (addl LevelSet.empty (map fst (LevelExprSet.elements u0))) (lt_wf _)).

Definition clos_cs (φ : UnivConstraintSet.t) (s0 : sort) : UnivConstraintSet.t :=
  match s0 with
  | sType u0 => fold_left (fun acc l => UnivConstraintSet.add (Universe.of_level l, ConstraintType.Le, u0) acc)
      (downset φ u0) φ
  | _ => φ
  end.

Section Sound.
Context (v : valuation) (u0 : Universe.t).
Let Pk (D : LevelSet.t) := forall l, LevelSet.In l D -> val v l <= val v u0.

Lemma addl_val D ls : Pk D -> (forall l, In l ls -> val v l <= val v u0) -> Pk (addl D ls).
Proof.
  induction ls as [|l ls IH] in D |- *; intros hD hl; [exact hD|]. cbn. apply IH.
  - intros x hx. apply LevelSet.add_spec in hx as [->|hx]; [exact (hl _ (or_introl eq_refl))|exact (hD x hx)].
  - intros x hx. exact (hl x (or_intror hx)).
Qed.

Lemma dom_in_val D u : Pk D -> dom_in D u -> val v u <= val v u0.
Proof.
  intros hD h. apply val_ge_caract. intros [l n] hin.
  have hin' : In (l, n) (LevelExprSet.elements u)
    by (apply InA_In_eq; apply LevelExprSet.elements_spec1; exact hin).
  have h' := proj1 (forallb_forall _ _) h _ hin'. cbn in h'.
  apply andb_prop in h' as [hn hl]. apply Nat.eqb_eq in hn. subst n.
  cbn. apply orb_prop in hl as [hl|hl].
  - apply eqb_eq in hl. subst l. cbn. lia.
  - apply LevelSet.mem_spec in hl. exact (hD l hl).
Qed.

Lemma elems_val l (u : Universe.t) : In l (map fst (LevelExprSet.elements u)) -> val v l <= val v u.
Proof.
  move/in_map_iff => [[l' n] [/= <- hin]].
  have := val_In_le u v (l', n) (proj1 (LevelExprSet.elements_spec1 _ _) (proj2 (InA_In_eq _ _) hin)). cbn. lia.
Qed.

Lemma news_val D c : Pk D -> satisfies0 v c -> fires D c -> forall l, In l (news D c) -> val v l <= val v u0.
Proof.
  intros hD hs. destruct c as [[u1 ct] u2]. cbn.
  destruct (dom_in D u2) eqn:h2.
  - intros _ l hl. have := elems_val l u1 hl. have := dom_in_val D u2 hD h2.
    inversion hs; lia.
  - destruct ct; [discriminate|]. intros h1 l hl. have := elems_val l u2 hl.
    have := dom_in_val D u1 hD h1. inversion hs; lia.
Qed.

Lemma dgo_sound : forall rem D acc, (forall c, In c rem -> satisfies0 v c) -> Pk D -> Pk (dgo rem D acc).
Proof.
  fix IH 3. intros rem D [f] hrem hD. cbn.
  destruct (lt_dec #|filter (fun c => negb (fires D c)) rem| #|rem|) as [h|h]; [|exact hD].
  apply IH.
  - intros c hc. apply filter_In in hc. exact (hrem c (proj1 hc)).
  - apply addl_val; [exact hD|]. intros l hl.
    move/in_concat: hl => [ls [/in_map_iff [c [<- hc]] hl]].
    move/filter_In: hc => [hc hf]. exact (news_val D c hD (hrem c hc) hf l hl).
Qed.
End Sound.

Lemma fold_add_sat v u0 L : forall acc, satisfies v acc -> (forall l, In l L -> val v l <= val v u0) ->
  satisfies v (fold_left (fun acc l => UnivConstraintSet.add (Universe.of_level l, ConstraintType.Le, u0) acc) L acc).
Proof.
  induction L as [|l L IH]; intros acc ha hL; [exact ha|]. cbn.
  apply IH; [|intros x hx; exact (hL x (or_intror hx))].
  intros c hc. apply UnivConstraintSet.add_spec in hc as [->|hc]; [|exact (ha c hc)].
  constructor. rw Universe.val_make'. exact (hL l (or_introl eq_refl)).
Qed.

Lemma clos_cs_sat v φ s0 : satisfies v φ -> satisfies v (clos_cs φ s0).
Proof.
  intros hs. destruct s0 as [| |u0]; try exact hs. unfold clos_cs.
  apply fold_add_sat; [exact hs|]. unfold downset. intros l hl.
  have hl' : LevelSet.In l _ := proj1 (LevelSet.elements_spec1 _ _) (proj2 (InA_In_eq _ _) hl).
  refine (dgo_sound v u0 _ _ _ _ _ l hl').
  - intros c hc. apply hs. apply UnivConstraintSet.elements_spec1. apply InA_In_eq. exact hc.
  - apply addl_val; [intros x hx; apply LevelSet.empty_spec in hx; destruct hx|]. intros x hx. exact (elems_val v x u0 hx).
Qed.
