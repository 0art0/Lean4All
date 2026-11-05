(* Distributed under the terms of the MIT license. *)
(** Restrict an existing least fixed point to indices whose constructors
    only use children in that same region. This is the semantic obligation
    furnished by uniform recursive parameters when slicing a container. *)
From MetaRocq.SetModel Require Import SetLogic NestedFixedPoint.
Set Default Goal Selector "!".
Section Locality.
Context {I : Set} (F : nested_pred I -> nested_pred I) (mono : nested_mono F)
 (region : I -> SProp).
Definition restrict_candidate (P : nested_pred I) : nested_pred I :=
 fun i => region i ∧ P i.
Definition restricted_operator (P : nested_pred I) : nested_pred I :=
 fun i => region i ∧ F P i.
Lemma restricted_operator_mono : nested_mono restricted_operator.
Proof. intros P Q le i [inside step]. split; [exact inside|exact (mono P Q le i step)]. Qed.
Lemma restricted_lfp_forward : nested_le (nested_lfp restricted_operator) (nested_lfp F).
Proof.
 apply nested_lfp_least. intros i [_ step]. exact (nested_lfp_closed F mono i step).
Qed.
Lemma restricted_lfp_region : nested_le (nested_lfp restricted_operator) region.
Proof. apply nested_lfp_least. intros i [inside _]. exact inside. Qed.
Context (local : forall P i, region i -> F P i -> F (restrict_candidate P) i).
Lemma restricted_lfp_backward : nested_le (nested_lfp F)
 (fun i => region i -> nested_lfp restricted_operator i).
Proof.
 apply nested_lfp_least. intros i step inside.
 apply (nested_lfp_closed restricted_operator restricted_operator_mono).
 split; [exact inside|].
 refine (mono _ _ _ i (local _ i inside step)).
 intros j [valid prove]. exact (prove valid).
Qed.
Theorem restricted_lfp_exact i :
 nested_lfp restricted_operator i ↔ region i ∧ nested_lfp F i.
Proof.
 split; intro member.
 - split; [exact (restricted_lfp_region i member)|exact (restricted_lfp_forward i member)].
 - destruct member as [inside member]. exact (restricted_lfp_backward i member inside).
Qed.
End Locality.

(** For typed semantic comparisons, locality need only hold below the
    already modeled family. All recursive candidates supplied to the
    sliced operator are intersected with that family. *)
Section BoundedLocality.
Context {I : Set} (F : nested_pred I -> nested_pred I) (mono : nested_mono F)
 (region : I -> SProp).
Let L := nested_lfp F.
Definition bounded_restricted_operator (P : nested_pred I) : nested_pred I :=
 fun i => region i ∧ F (fun j => L j ∧ P j) i.
Lemma bounded_restricted_operator_mono : nested_mono bounded_restricted_operator.
Proof.
 intros P Q le i [inside step]. split; [exact inside|].
 refine (mono _ _ _ i step). intros j [old hp]. split; [exact old|exact (le j hp)].
Qed.
Lemma bounded_restricted_lfp_forward : nested_le (nested_lfp bounded_restricted_operator) L.
Proof.
 apply nested_lfp_least. intros i [_ step]. apply (nested_lfp_closed F mono).
 refine (mono _ _ _ i step). intros j [old _]. exact old.
Qed.
Lemma bounded_restricted_lfp_region : nested_le (nested_lfp bounded_restricted_operator) region.
Proof. apply nested_lfp_least. intros i [inside _]. exact inside. Qed.
Context (local : forall P, nested_le P L -> forall i, region i ->
 F P i -> F (fun j => region j ∧ P j) i).
Lemma bounded_restricted_lfp_backward : nested_le L
 (fun i => region i -> nested_lfp bounded_restricted_operator i).
Proof.
 assert (least : nested_le L (fun i => L i ∧ (region i -> nested_lfp bounded_restricted_operator i))).
 { apply nested_lfp_least. intros i step. split.
   - apply (nested_lfp_closed F mono). refine (mono _ _ _ i step). intros j [old _]. exact old.
   - intro inside. apply (nested_lfp_closed bounded_restricted_operator bounded_restricted_operator_mono).
     split; [exact inside|].
     refine (mono _ _ _ i (local _ (fun j h => fstS h) i inside step)).
     intros j [valid [old prove]]. split; [exact old|exact (prove valid)]. }
 intros i member. exact (sndS (least i member)).
Qed.
Theorem bounded_restricted_lfp_exact i :
 nested_lfp bounded_restricted_operator i ↔ region i ∧ L i.
Proof.
 split; intro member.
 - split; [exact (bounded_restricted_lfp_region i member)|exact (bounded_restricted_lfp_forward i member)].
 - destruct member as [inside member]. exact (bounded_restricted_lfp_backward i member inside).
Qed.
End BoundedLocality.
