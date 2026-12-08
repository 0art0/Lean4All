(* Distributed under the terms of the MIT license. *)
(** The fixed-point representation used for mutual declarations in ModelRecursive
    agrees with the indexed predicate representation used by mutualization. *)
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelRecursive NestedFixedPoint.
From MetaRocq.Utils Require Import utils.
Module ModelNestedFamilies (Import Z : IZFU).
Module Import M := ModelRecursive.ModelRecursive Z.
Set Default Goal Selector "!".
Definition nested_family_index : Set := nat * list ZFSet * ZFSet.
Definition nested_pack_family (R : fam) : nested_pred nested_family_index :=
 fun i => match i with (j,args,x) => R j args x end.
Definition nested_unpack_family (P : nested_pred nested_family_index) : fam :=
 fun j args x => P (j,args,x).
Definition nested_family_operator (F : fam -> fam) P :=
 nested_pack_family (F (nested_unpack_family P)).

Theorem nested_existing_family_lfp (F : fam -> fam) j args x :
 lfp_fam F j args x ↔ nested_lfp (nested_family_operator F) (j,args,x).
Proof.
 split.
 - intros h P closed. apply (h (nested_unpack_family P)).
   intros k vs y hy. exact (closed (k,vs,y) hy).
 - intros h R closed. apply (h (nested_pack_family R)).
   intros [[k vs] y] hy. exact (closed k vs y hy).
Qed.
Lemma nested_existing_family_mono (F : fam -> fam)
 (mono : forall R R', fam_le R R' -> fam_le (F R) (F R')) :
 nested_mono (nested_family_operator F).
Proof.
 intros P Q incl [[j args] x]. apply mono.
 intros k vs y hy. exact (incl (k,vs,y) hy).
Qed.
End ModelNestedFamilies.

(* ---- run 211: merged from ModelNestedCompletedMutual.v ---- *)
(** Appendix E: specialize original containers at an already realized mutual
    main family. No guarded nested operator over arbitrary main candidates is
    used. Smallness is inherited from the completed mutual copy. *)
From Stdlib Require Import ssreflect.
From MetaRocq.SetModel Require Import SetLogic SetTheory ZFLibrary NestedFixedPoint.
Module ModelNestedCompletedMutual (Import Z : IZFU).
Module Import L := ZFLibrary.ZFLibrary Z.
Set Default Goal Selector "!".
Lemma completed_lfp_change {I : Set} (H H' : nested_pred I -> nested_pred I) :
 (forall P i, H P i ↔ H' P i) -> forall i, nested_lfp H i ↔ nested_lfp H' i.
Proof.
 intros same i. split; intros member P closed; apply member; intros j step; apply closed.
 - exact (fstS (same P j) step).
 - exact (sndS (same P j) step).
Qed.
Section Completed.
Context {I J : Set}
 (F : nested_pred (I * ZFSet) -> nested_pred (J * ZFSet) -> nested_pred (I * ZFSet))
 (G : nested_pred (I * ZFSet) -> nested_pred (J * ZFSet) -> nested_pred (J * ZFSet))
 (Fmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (F X Y) (F X' Y'))
 (Gmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (G X Y) (G X' Y'))
 (Main : I -> ZFSet) (Copy : J -> ZFSet)
 (main_exact : forall i x, x ∈ Main i ↔ mutual_main F G (i,x))
 (copy_exact : forall j x, x ∈ Copy j ↔ mutual_container F G (j,x)).
Definition completed_main_membership : nested_pred (I * ZFSet) := fun ix => snd ix ∈ Main (fst ix).
Definition completed_container := nested_lfp (G completed_main_membership).
Theorem completed_copy_membership j x : x ∈ Copy j ↔ completed_container (j,x).
Proof.
 assert (operators : forall P k, G completed_main_membership P k ↔ G (mutual_main F G) P k).
 { intros P k. split.
   - apply Gmono; [intros [i a]; exact (fstS (main_exact i a))|intros i h; exact h].
   - apply Gmono; [intros [i a]; exact (sndS (main_exact i a))|intros i h; exact h]. }
 have equivalent :=  completed_lfp_change _ _ operators (j,x).
 have completed := mutual_container_at_completed_main F G Fmono Gmono (j,x).
 split; intro member.
 - apply (sndS equivalent), (sndS completed), (fstS (copy_exact j x)), member.
 - apply (sndS (copy_exact j x)), (fstS completed), (fstS equivalent), member.
Qed.
(** Only the original container's semantics at the completed Main is needed.
    The premise is not a covariance assertion at arbitrary main candidates. *)
Context (Original : J -> ZFSet)
 (original_at_completed : forall j x, x ∈ Original j ↔ completed_container (j,x)).
Theorem completed_copy_equivalence j : Copy j ≡ Original j.
Proof.
 apply ZFext; intros x member.
 - exact (sndS (original_at_completed j x) (fstS (completed_copy_membership j x) member)).
 - exact (sndS (completed_copy_membership j x) (fstS (original_at_completed j x) member)).
Qed.
Theorem completed_original_small j n : Copy j ∈ 𝕍 n -> Original j ∈ 𝕍 n.
Proof. exact (transpS (fun X => X ∈ 𝕍 n) (completed_copy_equivalence j)). Qed.
End Completed.
End ModelNestedCompletedMutual.
