(* Distributed under the terms of the MIT license. *)
(** Projection observations retain a type code and forget both a recursive
    payload and unused captures. Reconstruction still enforces family bounds. *)
From Stdlib Require Import List ssreflect Lia.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedObservedChildren.
Import ListNotations.
Module ModelNestedObservedChildrenTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedObservedChildren.ModelNestedObservedChildren Z C.
Import L.
Set Default Goal Selector "!".
Definition projection_observe (_ : nat) (args : list ZFSet) :=
 dnth 0 (psnd (List.nth 0 args ∅)).
Definition captured A payload := ⟨tag 0;enc [A;payload]⟩.
Lemma projection_observe_value j A payload extra :
 projection_observe j (captured A payload :: extra) ≡ A.
Proof.
 unfold projection_observe, captured. cbn [List.nth].
 refine (trans (fequal (dnth 0) (psnd_pair _ _)) _).
 exact (dnth_enc 0 [A;payload] ltac:(cbn;lia)).
Qed.
Lemma different_captures_same_index j A payload payload' extra extra' :
 telescope_observed_index projection_observe j (captured A payload :: extra) ≡
 telescope_observed_index projection_observe j (captured A payload' :: extra').
Proof.
 apply (fequal (fun a => ⟨tag j;a⟩)).
 exact (trans (projection_observe_value _ _ _ _) (sym (projection_observe_value _ _ _ _))).
Qed.
Theorem reconstruction_after_capture_change md w Q j A payload payload' extra extra' x :
 telescope_bounded_candidate md (telescope_observed_candidate projection_observe Q) (wabs md w)
   j (captured A payload :: extra) x ->
 rebuilt_child md w (telescope_bounded_candidate md (telescope_observed_candidate projection_observe Q))
   j (captured A payload' :: extra') x.
Proof.
 intro member. apply telescope_observed_children_backward.
 refine (transpS (fun index => telescope_observed_children md w Q (index,x))
   (different_captures_same_index j A payload payload' extra extra') _).
 exact (telescope_observed_children_forward md w projection_observe Q _ _ _ member).
Qed.
Example raw_argument_length_need_not_be_preserved j A payload :
 telescope_observed_index projection_observe j [captured A payload] ≡
 telescope_observed_index projection_observe j [captured A ∅;∅;A].
Proof. apply different_captures_same_index. Qed.
End ModelNestedObservedChildrenTests.
