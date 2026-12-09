(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelLfp.

Module ModelWfRec (Import Z : IZFU).
Include ModelLfp.ModelLfp Z.
Import L.

Set Default Goal Selector "!".

(** ** Well-founded recursion

    Over the elements [t] of a predicate [L] with a well-founded relation
    [child], a step [H] that preserves an invariant [Inv] and only reads its
    argument at the children of [t], where it satisfies the invariant,
    determines a unique function [rval] with [rval t ≡ H t rval].  Its graph
    is the least relation closed under the step. *)

Section WfRec.
  Context {T : Set} (L : T -> SProp) (child : T -> T -> SProp).
  Context (hwf : forall P : T -> SProp,
    (forall t, L t -> (forall c, child c t -> P c) -> P t) -> forall t, L t -> P t).
  Context (H : T -> (T -> ZFSet) -> ZFSet) (Inv : T -> ZFSet -> SProp).
  Context (Hinv : forall t f, L t -> (forall c, child c t -> Inv c (f c)) -> Inv t (H t f)).
  Context (Hext : forall t f f', L t -> (forall c, child c t -> Inv c (f c)) ->
    (forall c, child c t -> f c ≡ f' c) -> H t f ≡ H t f').

  Definition rclosed (Q : T -> ZFSet -> SProp) : SProp :=
    forall t (f : T -> ZFSet), L t -> (forall c, child c t -> Q c (f c)) -> Q t (H t f).

  Definition rgraph (t : T) (y : ZFSet) : SProp := forall Q, rclosed Q -> Q t y.

  Lemma rgraph_closed : rclosed rgraph.
  Proof. intros t f hL hc Q hQ. apply hQ; [exact hL|]. intros c hcc. exact (hc c hcc Q hQ). Qed.

  Lemma rgraph_inv t y : rgraph t y ->
    L t ∧ exS (T -> ZFSet) (fun f => (forall c, child c t -> rgraph c (f c)) ∧ y ≡ H t f).
  Proof.
    intros h.
    pose (Q := fun t y => rgraph t y ∧
      (L t ∧ exS (T -> ZFSet) (fun f => (forall c, child c t -> rgraph c (f c)) ∧ y ≡ H t f))).
    assert (hQ : rclosed Q).
    { intros t' f hL hc. split.
      - apply rgraph_closed; [exact hL|]. intros c hcc. exact (fstS (hc c hcc)).
      - split; [exact hL|]. exists f. split; [intros c hcc; exact (fstS (hc c hcc))|reflexivity]. }
    exact (sndS (h Q hQ)).
  Qed.

  Lemma rgraph_inv' t y : rgraph t y -> Inv t y.
  Proof. intros h. exact (h Inv Hinv). Qed.

  Definition rval (t : T) : ZFSet := ⋃ (ZFreplacement oneS (fun _ y => rgraph t y)).

  Lemma rval_of t y : rgraph t y -> (forall y', rgraph t y' -> y' ≡ y) -> rval t ≡ y.
  Proof.
    intros hy hu. unfold rval.
    assert (hex : ∀ x ∈ oneS, exU ZFSet (fun y => rgraph t y)).
    { intros _ _. exists y. split; [exact hy|]. intros y' hy'. exact (sym (hu y' hy')). }
    assert (e : ZFreplacement oneS (fun _ y => rgraph t y) ≡ setSingl y).
    { apply ZFext.
      - intros z hz. apply (ZFinreplacement _ _ _ hex) in hz. destruct hz as [_ [_ hz]].
        apply inSetSingl. exact (hu z hz).
      - intros z hz. apply inSetSingl in hz. apply (ZFinreplacement _ _ _ hex).
        exists ∅. split; [exact empty_in_oneS|]. exact (transpS (rgraph t) (sym hz) hy). }
    exact (trans (fequal ⋃ e) (union_singl y)).
  Qed.

  Lemma rgraph_unique : forall t, L t -> rgraph t (H t rval) ∧ (forall y, rgraph t y -> y ≡ H t rval).
  Proof.
    apply hwf. intros t hL IH.
    assert (hc : forall c, child c t -> rgraph c (rval c)).
    { intros c hcc. destruct (IH c hcc) as [h1 h2]. exact (transpS (rgraph c) (sym (rval_of _ _ h1 h2)) h1). }
    split; [exact (rgraph_closed t rval hL hc)|].
    intros y hy. destruct (rgraph_inv t y hy) as [_ [f [hf e]]]. refine (trans e _).
    apply Hext; [exact hL|intros c hcc; exact (rgraph_inv' _ _ (hf c hcc))|]. intros c hcc. destruct (IH c hcc) as [h1 h2].
    exact (trans (h2 _ (hf c hcc)) (sym (rval_of _ _ h1 h2))).
  Qed.

  Lemma rval_eq t : L t -> rval t ≡ H t rval.
  Proof. intros hL. destruct (rgraph_unique t hL) as [h1 h2]. exact (rval_of _ _ h1 h2). Qed.

  (** What the step preserves, given it at the children, holds of [rval]. *)
  Lemma rval_in (P : T -> ZFSet -> SProp) :
    (forall t f, L t -> (forall c, child c t -> P c (f c)) -> P t (H t f)) ->
    forall t, L t -> P t (rval t).
  Proof.
    intros hP. apply hwf. intros t hL IH.
    refine (transpS (P t) (sym (rval_eq t hL)) _). exact (hP t rval hL IH).
  Qed.

  (** Any function that satisfies the equation is [rval]. *)
  Lemma rval_unique (F : T -> ZFSet) :
    (forall t, L t -> F t ≡ H t F) -> forall t, L t -> F t ≡ rval t.
  Proof.
    intros hF.
    enough (h : forall t, L t -> F t ≡ rval t ∧ Inv t (rval t)) by (intros t hL; exact (fstS (h t hL))).
    apply hwf. intros t hL IH.
    destruct (rgraph_unique t hL) as [h1 h2].
    split; [|exact (rgraph_inv' _ _ (transpS (rgraph t) (sym (rval_of _ _ h1 h2)) h1))].
    refine (trans (hF t hL) (trans _ (sym (rval_eq t hL)))).
    apply sym, Hext; [exact hL|intros c hcc; exact (sndS (IH c hcc))|intros c hcc; exact (sym (fstS (IH c hcc)))].
  Qed.
End WfRec.

End ModelWfRec.
