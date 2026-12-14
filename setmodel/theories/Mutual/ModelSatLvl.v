(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config UnivConstraintType Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelContOk.

(** * Run 259: level checks through the global universe constraints

    [lvl_eqcb φ s s0] extends [lvl_eqb s s0] (equal levels at every
    valuation) by a one-step use of the constraints [φ]; [lvl_leqcb φ s s0]
    is the [≤] version.  Both are sound only for valuations satisfying [φ]
    ([lvl_eqcb_spec], [lvl_leqcb_spec]), which is what the guard
    [mono_sat] of [ModelGlobal] provides.  No fuel: each constraint is used
    once (prototype [design/r257/SatC.v.txt]). *)

Module ModelSatLvl (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelContOk.ModelContOk Z C.

(** run 260: [e] is below [e0] structurally: the same level with a
    smaller shift, or [Set + n] below a monomorphic level (valued at
    least 1) or any level with a shift [>= n]. *)
Definition le_expr (e e0 : LevelExpr.t) : bool :=
  (Nat.leb e.2 e0.2 && (e.1 == e0.1)) ||
  match e.1 with
  | Level.lzero => Nat.leb e.2 (e0.2 + match e0.1 with Level.level _ => 1 | _ => 0 end)
  | _ => false
  end.
Definition exleb (e : LevelExpr.t) (u : Universe.t) : bool :=
  existsb (le_expr e) (LevelExprSet.elements u).

(** [e] is bounded by [u0] in one step: [e ∈ u0], or a constraint
    [u1 ≤ u2] / [u1 = u2] of [φ] with [e ∈ u1] (or [e ∈ u2] for [=])
    and the other side's non-Set expressions inside [u0]. *)
(** Run 264: the checks below are written with [if] instead of [&&]/[||]
    (convertible, same values): [vm_compute] evaluates both arguments of
    [andb]/[orb], so the strict forms scanned every constraint of [φ] even
    when the first conjunct already decided.  [lex] is [existsb] stopping at
    the first hit ([lex_existsb]). *)
Fixpoint lex {A} (f : A -> bool) (l : list A) : bool :=
  match l with [] => false | x :: l => if f x then true else lex f l end.
Lemma lex_existsb {A} (f : A -> bool) l : lex f l = existsb f l.
Proof. induction l as [|x l IH]; [reflexivity|cbn; now rw IH]. Qed.

Definition cstr_dom (e : LevelExpr.t) (u0 : Universe.t) (c : UnivConstraint.t) : bool :=
  let '(u1, ct, u2) := c in
  if (if exleb e u1 then lsubb u2 u0 else false) then true else
  (match ct with ConstraintType.Eq => if exleb e u2 then lsubb u1 u0 else false | _ => false end).
Definition edomb (φ : UnivConstraintSet.t) (e : LevelExpr.t) (u0 : Universe.t) : bool :=
  if exleb e u0 then true else lex (cstr_dom e u0) (UnivConstraintSet.elements φ).
Definition leqcb (φ : UnivConstraintSet.t) (u u0 : Universe.t) : bool :=
  forallb (fun e => edomb φ e u0) (lexs u).
Definition lvl_eqcb (φ : UnivConstraintSet.t) (s s0 : sort) : bool :=
  if lvl_eqb s s0 then true else
  match s, s0 with sType u, sType u0 => if leqcb φ u u0 then leqcb φ u0 u else false | _, _ => false end.

Lemma lexs_in e (u : Universe.t) : In e (lexs u) -> LevelExprSet.In e u.
Proof.
  unfold lexs. move/filter_In => [h _]. apply LevelExprSet.elements_spec1.
  apply InA_In_eq. exact h.
Qed.

Lemma mem_val v e (u : Universe.t) : LevelExprSet.mem e u -> val v e <= val v u.
Proof. move/LevelExprSet.mem_spec => h. now apply val_In_le. Qed.

Lemma le_expr_sound v e e0 : le_expr e e0 -> val v e <= val v e0.
Proof.
  destruct e as [l n], e0 as [l0 k]. unfold le_expr. cbn.
  move/orP => [/andP [h1 h2]|h].
  - apply Nat.leb_le in h1. apply eqb_eq in h2. subst l0. cbn. lia.
  - destruct l; try discriminate. apply Nat.leb_le in h. cbn.
    destruct l0 as [|s|x]; cbn in *; lia.
Qed.

Lemma exleb_val v e (u : Universe.t) : exleb e u -> val v e <= val v u.
Proof.
  unfold exleb. move/existsb_exists => [e0 [hin hle]].
  apply (Nat.le_trans _ _ _ (le_expr_sound v e e0 hle)). apply val_In_le.
  apply LevelExprSet.elements_spec1. apply InA_In_eq. exact hin.
Qed.

Lemma sat0_le v (u1 u2 : Universe.t) ct : satisfies0 v (u1, ct, u2) -> val v u1 <= val v u2.
Proof. intros h. inversion h; lia. Qed.
Lemma sat0_ge v (u1 u2 : Universe.t) : satisfies0 v (u1, ConstraintType.Eq, u2) -> val v u2 <= val v u1.
Proof. intros h. inversion h; lia. Qed.

Lemma cstr_dom_sound v φ e u0 c : satisfies v φ -> UnivConstraintSet.In c φ ->
  cstr_dom e u0 c -> val v e <= val v u0.
Proof.
  intros hs hc. destruct c as [[u1 ct] u2]. have hsat := hs _ hc. cbn.
  move/orP => [/andP [h1 h2]|h].
  - exact (Nat.le_trans _ _ _ (exleb_val v _ _ h1) (Nat.le_trans _ _ _ (sat0_le _ _ _ _ hsat) (lsubb_val v _ _ h2))).
  - destruct ct; try discriminate. move/andP: h => [h1 h2].
    exact (Nat.le_trans _ _ _ (exleb_val v _ _ h1) (Nat.le_trans _ _ _ (sat0_ge _ _ _ hsat) (lsubb_val v _ _ h2))).
Qed.

Lemma edomb_sound v φ e u0 : satisfies v φ -> edomb φ e u0 -> val v e <= val v u0.
Proof.
  intros hs. move/orP => [h|h]; [exact (exleb_val v _ _ h)|].
  rw lex_existsb in h. move/existsb_exists: h => [c [hin hc]].
  apply (cstr_dom_sound v φ e u0 c hs); [|exact hc].
  apply UnivConstraintSet.elements_spec1. apply InA_In_eq. exact hin.
Qed.

Lemma leqcb_sound v φ u u0 : satisfies v φ -> leqcb φ u u0 -> val v u <= val v u0.
Proof.
  intros hs h. apply val_ge_caract. intros e he.
  destruct (e == (Level.lzero, 0)) eqn:he0.
  - apply eqb_eq in he0. subst e. cbn. lia.
  - apply (edomb_sound v φ e u0 hs). apply (proj1 (forallb_forall _ _) h).
    unfold lexs. apply filter_In. split; [|now rw he0].
    apply InA_In_eq. now apply LevelExprSet.elements_spec1.
Qed.

(** Soundness: the old [lvl_eqb_spec] with [forall v] restricted to the
    valuations satisfying [φ]. *)
Lemma lvl_eqcb_spec φ s s0 : lvl_eqcb φ s s0 ->
  (forall v, satisfies v φ -> lvl v s = lvl v s0) /\ Sort.is_propositional s = Sort.is_propositional s0.
Proof.
  move/orP => [h|h].
  - destruct (lvl_eqb_spec s s0 h) as [h1 h2]. split; [intros v _; apply h1|exact h2].
  - destruct s as [| |u], s0 as [| |u0]; try discriminate. move/andP: h => [h1 h2].
    split; [|reflexivity]. intros v hs. unfold lvl. cbn.
    have := leqcb_sound v φ _ _ hs h1. have := leqcb_sound v φ _ _ hs h2. lia.
Qed.

Lemma lvl_eqcb_of_eqb φ s s0 : lvl_eqb s s0 -> lvl_eqcb φ s s0.
Proof. intros h. unfold lvl_eqcb. now rw h. Qed.


(** The [≤] version: [s] is propositional (level 0), or every non-[Set]
    expression of [s] is bounded in [s0] in one step. *)
Definition lvl_leqcb (φ : UnivConstraintSet.t) (s s0 : sort) : bool :=
  if (if lvl_eqb s s0 then true else Sort.is_propositional s) then true else
  match s, s0 with sType u, sType u0 => leqcb φ u u0 | _, _ => false end.

Lemma lvl_leqcb_spec φ s s0 : lvl_leqcb φ s s0 ->
  forall v, satisfies v φ -> lvl v s <= lvl v s0.
Proof.
  move/orP => [/orP [h|h]|h] v hs.
  - now rw (proj1 (lvl_eqb_spec s s0 h) v).
  - destruct s; try discriminate; unfold lvl; cbn; lia.
  - destruct s as [| |u], s0 as [| |u0]; try discriminate.
    unfold lvl. cbn. exact (leqcb_sound v φ _ _ hs h).
Qed.

Lemma lvl_eqb_sym s s0 : lvl_eqb s s0 -> lvl_eqb s0 s.
Proof.
  unfold lvl_eqb. move/orP => [h|h].
  - apply eqb_eq in h. subst. apply/orP. left. apply eqb_refl.
  - destruct s as [| |u], s0 as [| |u0]; try discriminate.
    move/andP: h => [h1 h2]. apply/orP. right. now apply/andP.
Qed.

Lemma lvl_leqcb_of_eqcb φ s s0 : lvl_eqcb φ s s0 -> lvl_leqcb φ s s0 /\ lvl_leqcb φ s0 s.
Proof.
  unfold lvl_leqcb. move/orP => [h|h].
  - split; apply/orP; left; apply/orP; left; [exact h|exact (lvl_eqb_sym _ _ h)].
  - destruct s as [| |u], s0 as [| |u0]; try discriminate. move/andP: h => [h1 h2].
    split; apply/orP; right; assumption.
Qed.

End ModelSatLvl.
