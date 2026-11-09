(* Distributed under the terms of the MIT license. *)
(** Countable small-set closure, shared by mutual W-bounds and finite
    constructor-code bounds for nested containers. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory ZFNat ModelSets.
Module ModelCountable (Import Z : IZFU).
Include ModelSets.ModelSets Z.
Module ZN := ZFNat.ZFNat Z.
Import L.
Set Default Goal Selector "!".
Section Small.
Context (n : nat).
  (** A countable union of small sets is small. *)
  Lemma union_nat_in_univ (F : nat -> ZFSet) : (forall k, F k ∈ 𝕍 n) ->
    exS ZFSet (fun U => U ∈ 𝕍 n ∧ forall x, x ∈ U ↔ exS nat (fun k => x ∈ F k)).
  Proof.
    intros hF.
    set (Sx := fun i => ZFcomp (𝕍 n) (fun y => exS nat (fun k => i ≡ ZN.nat_to_ω k ∧ y ≡ F k))).
    set (G := fun i => ⋃ (Sx i)).
    assert (hG : forall i k x, i ≡ ZN.nat_to_ω k -> x ∈ G i ↔ x ∈ F k).
    { intros i k x e. unfold G. split.
      - intros hx. apply ZFinunion in hx. destruct hx as [y [hy hx]]. apply ZFincomp in hy.
        destruct hy as [_ [k' [e' ey]]]. destruct (ZN.nat_to_ω_inj (trans (sym e') e)).
        exact (transpS (fun Y => x ∈ Y) ey hx).
      - intros hx. apply ZFinunion. exists (F k). split; [|exact hx].
        apply ZFincomp. split; [exact (hF k)|]. exists k. split; [exact e|reflexivity]. }
    assert (hGs : forall i, i ∈ ω -> G i ∈ 𝕍 n).
    { intros i hi.
      assert (hk : exS nat (fun k => i ≡ ZN.nat_to_ω k)).
      { apply (ZN.nat_ind hi (fun x => exS nat (fun k => x ≡ ZN.nat_to_ω k))).
        - exists 0. reflexivity.
        - intros x _ [k e]. exists (S k). exact (fequal ZFsuc e). }
      destruct hk as [k e].
      assert (eG : G i ≡ F k).
      { apply ZFext; intros x hx; [exact (fstS (hG i k x e) hx)|exact (sndS (hG i k x e) hx)]. }
      exact (transpS (fun X => X ∈ 𝕍 n) (sym eG) (hF k)). }
    exists (⋃ (repl ω G)). split.
    - apply union_in_univ.
      + apply repl_in_univ; [exact (ZFuniv_uncountable n)|]. intros i hi. exact (hGs i hi).
      + intros a ha. apply in_repl in ha. destruct ha as [i [hi e]].
        exact (transpS (fun Y => Y ∈ 𝕍 n) (sym e) (hGs i hi)).
    - intros x. split.
      + intros hx. apply ZFinunion in hx. destruct hx as [a [ha hx]].
        apply in_repl in ha. destruct ha as [i [_ e]].
        have hx' := transpS (fun Y => x ∈ Y) e hx.
        apply ZFinunion in hx'. destruct hx' as [y [hy hxy]].
        apply ZFincomp in hy. destruct hy as [_ [k [_ ey]]].
        exists k. exact (transpS (fun Y => x ∈ Y) ey hxy).
      + intros [k hx]. apply ZFinunion. exists (G (ZN.nat_to_ω k)). split.
        * apply repl_in. exact (ZN.nat_to_ω_typing k).
        * apply ZFinunion. exists (F k). split; [|exact hx].
          apply ZFincomp. split; [exact (hF k)|]. exists k. split; reflexivity.
  Qed.
End Small.
End ModelCountable.
