(* Distributed under the terms of the MIT license. *)
(** Realize the nested-to-mutual fixed-point equivalence as indexed sets.
    A closed small bound is the interface to the existing mutual W-bound.
    No syntactic positivity or bound-existence theorem is assumed globally. *)
From MetaRocq.SetModel Require Import SetLogic SetTheory ZFLibrary NestedFixedPoint.
Module ModelNested (Import Z : IZFU).
Module Import L := ZFLibrary.ZFLibrary Z.
Set Default Goal Selector "!".
Section Families.
Context {I J : Set}
 (F : nested_pred (I * ZFSet) -> nested_pred (J * ZFSet) -> nested_pred (I * ZFSet))
 (G : nested_pred (I * ZFSet) -> nested_pred (J * ZFSet) -> nested_pred (J * ZFSet))
 (Fmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (F X Y) (F X' Y'))
 (Gmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (G X Y) (G X' Y')).
Context (BI : I -> ZFSet) (BJ : J -> ZFSet).
Definition nested_bound : nested_pred ((I * ZFSet) + (J * ZFSet)) :=
 fun k => match k with inl (i,x) => x ∈ BI i | inr (j,x) => x ∈ BJ j end.
Context (bound_closed : nested_le (mutual_operator F G nested_bound) nested_bound).

Lemma nested_main_bounded i x : nested_main F G (i,x) -> x ∈ BI i.
Proof.
 intro h. apply (nested_lfp_least (mutual_operator F G) nested_bound bound_closed (inl (i,x))).
 exact (nested_to_mutual F G Fmono Gmono _ h).
Qed.
Lemma nested_container_bounded j x : specialized_container F G (j,x) -> x ∈ BJ j.
Proof.
 intro h. apply (nested_lfp_least (mutual_operator F G) nested_bound bound_closed (inr (j,x))).
 exact (specialized_to_mutual F G Fmono Gmono _ h).
Qed.
Definition nested_set i := { x ϵ BI i ∣ nested_main F G (i,x) }.
Definition specialized_set j := { x ϵ BJ j ∣ specialized_container F G (j,x) }.
Definition mutual_main_set i := { x ϵ BI i ∣ mutual_main F G (i,x) }.
Definition mutual_container_set j := { x ϵ BJ j ∣ mutual_container F G (j,x) }.

Lemma in_nested_set i x : x ∈ nested_set i ↔ nested_main F G (i,x).
Proof.
 split; [intro h; exact (sndS (fstS (ZFincomp _ _ _) h))|].
 intro h. apply ZFincomp. split; [exact (nested_main_bounded _ _ h)|exact h].
Qed.
Lemma in_specialized_set j x : x ∈ specialized_set j ↔ specialized_container F G (j,x).
Proof.
 split; [intro h; exact (sndS (fstS (ZFincomp _ _ _) h))|].
 intro h. apply ZFincomp. split; [exact (nested_container_bounded _ _ h)|exact h].
Qed.
Theorem nested_set_mutual i : nested_set i ≡ mutual_main_set i.
Proof.
 apply ZFext; intros x h; apply ZFincomp in h; destruct h as [bound h]; apply ZFincomp; split; try exact bound.
 - exact (fstS (nested_mutual_main F G Fmono Gmono _) h).
 - exact (sndS (nested_mutual_main F G Fmono Gmono _) h).
Qed.
Theorem specialized_set_mutual j : specialized_set j ≡ mutual_container_set j.
Proof.
 apply ZFext; intros x h; apply ZFincomp in h; destruct h as [bound h]; apply ZFincomp; split; try exact bound.
 - exact (fstS (nested_mutual_container F G Fmono Gmono _) h).
 - exact (sndS (nested_mutual_container F G Fmono Gmono _) h).
Qed.
Lemma nested_set_small n i : BI i ∈ 𝕍 n -> nested_set i ∈ 𝕍 n.
Proof. apply setComp_sorting. Qed.
Lemma specialized_set_small n j : BJ j ∈ 𝕍 n -> specialized_set j ∈ 𝕍 n.
Proof. apply setComp_sorting. Qed.
End Families.
End ModelNested.
