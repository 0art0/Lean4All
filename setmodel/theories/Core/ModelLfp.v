(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelSound.

Module ModelLfp (Import Z : IZFU).
Include ModelSound.ModelSound Z.
Import L.

Set Default Goal Selector "!".

(** ** Least fixed points of monotone operators on families *)

Definition fam : Type := nat -> list ZFSet -> ZFSet -> SProp.

Definition fam_le (R R' : fam) : SProp := forall j args x, R j args x -> R' j args x.

Section Lfp.
  Context (Φ : fam -> fam).

  Definition lfp_fam : fam :=
    fun j args x => forall R : fam, fam_le (Φ R) R -> R j args x.

  Lemma lfp_least R : fam_le (Φ R) R -> fam_le lfp_fam R.
  Proof. intros hR j args x h. exact (h R hR). Qed.

  Context (hmono : forall R R', fam_le R R' -> fam_le (Φ R) (Φ R')).

  Lemma lfp_closed : fam_le (Φ lfp_fam) lfp_fam.
  Proof.
    intros j args x h R hR. apply hR.
    exact (hmono lfp_fam R (lfp_least R hR) j args x h).
  Qed.

  Lemma lfp_unfold : fam_le lfp_fam (Φ lfp_fam).
  Proof.
    apply lfp_least. apply hmono. exact lfp_closed.
  Qed.

  (** Induction: a predicate closed under the operator, given the least
      fixed point at the recursive positions, holds of the fixed point. *)
  Lemma lfp_ind (P : fam) :
    fam_le (Φ (fun j args x => lfp_fam j args x ∧ P j args x)) P ->
    fam_le lfp_fam P.
  Proof.
    intros hP.
    assert (h : fam_le lfp_fam (fun j args x => lfp_fam j args x ∧ P j args x)).
    { apply lfp_least. intros j args x hx. split.
      - apply lfp_closed. refine (hmono _ _ _ j args x hx). intros ? ? ? [h _]; exact h.
      - exact (hP j args x hx). }
    intros j args x hx. exact (sndS (h j args x hx)).
  Qed.
End Lfp.

End ModelLfp.
