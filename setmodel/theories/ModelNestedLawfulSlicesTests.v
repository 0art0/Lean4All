(* Distributed under the terms of the MIT license. *)
(** A dependency outside the slice is harmless only below the modeled family.
    Exercise the invariant-family theorem, including valuation/prefix guards. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedLawfulSlices.
Module ModelNestedLawfulSlicesTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedLawfulSlices.ModelNestedLawfulSlices Z C.
Import L.
Set Default Goal Selector "!".
Definition test_step (R : vfam) : vfam := fun w j args x =>
 match j with 0 => TrueS | 1 | 2 => R w 2 args x | _ => FalseS end.
Lemma test_step_mono R S : vfam_inv R -> vfam_inv S -> vfam_le R S ->
 vfam_le (test_step R) (test_step S).
Proof. intros _ _ incl w j args x h. destruct j as [|[|[|j]]]; cbn in *; [exact h|exact (incl _ _ _ _ h)|exact (incl _ _ _ _ h)|exact h]. Qed.
Definition zero_family : vfam := fun _ j _ _ => j ≡ 0.
Lemma zero_family_inv : vfam_inv zero_family.
Proof. intros w w' same j args x h. exact h. Qed.
Lemma test_lfp_zero w j args x : I.invariant_family_lfp test_step w j args x -> j ≡ 0.
Proof.
 intro member. apply (member zero_family zero_family_inv).
 intros v k ps y h. destruct k as [|[|[|k]]]; cbn [test_step zero_family] in *; [reflexivity|inversion h|inversion h|destruct h].
Qed.
Definition test_region md constraints n prefix : vfam :=
 fun w j args x => slice_region md constraints n prefix w j args x ∧ (j ≡ 0 ∨ j ≡ 1).
Lemma test_region_inv md constraints n prefix : vfam_inv (test_region md constraints n prefix).
Proof.
 intros w w' same j args x [valid index]. split; [exact (slice_region_inv _ _ _ _ _ _ same _ _ _ valid)|exact index].
Qed.
Lemma test_bounded_locality md constraints n prefix R : vfam_inv R ->
 vfam_le R (I.invariant_family_lfp test_step) -> forall w j args x,
 test_region md constraints n prefix w j args x -> test_step R w j args x ->
 test_step (fun v k ps y => test_region md constraints n prefix v k ps y ∧ R v k ps y) w j args x.
Proof.
 intros inv below w j args x region step. destruct j as [|[|[|j]]]; cbn in *.
 - exact step.
 - have impossible := test_lfp_zero _ _ _ _ (below _ _ _ _ step). inversion impossible.
 - have impossible := test_lfp_zero _ _ _ _ (below _ _ _ _ step). inversion impossible.
 - destruct step.
Qed.
Example bounded_slice_exact md constraints n prefix w j args x :
 I.invariant_sliced_lfp test_step (test_region md constraints n prefix) w j args x ↔
 test_region md constraints n prefix w j args x ∧ I.invariant_family_lfp test_step w j args x.
Proof. apply (I.invariant_slice_exact test_step test_step_mono _ (test_region_inv _ _ _ _) (test_bounded_locality _ _ _ _)). Qed.
Example invalid_valuation_excluded md constraints n prefix w j args x :
 (slice_lawful md constraints w -> FalseS) ->
 I.invariant_sliced_lfp test_step (test_region md constraints n prefix) w j args x -> FalseS.
Proof.
 intros invalid member. destruct (fstS (bounded_slice_exact _ _ _ _ _ _ _ _) member) as [[[valid chosen] index] original]. exact (invalid valid).
Qed.
Example wrong_prefix_excluded md constraints n prefix w j args x :
 (firstn n args ≡ prefix -> FalseS) ->
 I.invariant_sliced_lfp test_step (test_region md constraints n prefix) w j args x -> FalseS.
Proof.
 intros wrong member. destruct (fstS (bounded_slice_exact _ _ _ _ _ _ _ _) member) as [[[valid chosen] index] original]. exact (wrong chosen).
Qed.
Example lawful_zero_retained md constraints n prefix w args x
 (valid : slice_lawful md constraints w) (chosen : firstn n args ≡ prefix) :
 I.invariant_sliced_lfp test_step (test_region md constraints n prefix) w 0 args x.
Proof.
 apply (sndS (bounded_slice_exact _ _ _ _ _ _ _ _)). split.
 - split; [exists valid; exact chosen|left; reflexivity].
 - apply (I.invariant_family_lfp_closed test_step test_step_mono). exact ttS.
Qed.
Example arbitrary_candidates_not_local md constraints n prefix w args x :
 test_step (fun _ _ _ _ => TrueS) w 1 args x ∧
 (test_step (fun v j ps y => test_region md constraints n prefix v j ps y ∧ TrueS) w 1 args x -> FalseS).
Proof.
 split; [exact ttS|]. intros [[valid index] _]. destruct index as [bad|bad]; inversion bad.
Qed.
End ModelNestedLawfulSlicesTests.
