(* Distributed under the terms of the MIT license. *)
(** Two mutually recursive families have distinct declared value universes.
    Their captured type is small, while an additional changing index is
    unrestricted. This is a semantic signature, not a PCUIC typing proof. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint ModelNestedStratified.
Module ModelNestedStratifiedTests (Import Z : IZFU).
Include ModelNestedStratified.ModelNestedStratified Z.
Import L.
Set Default Goal Selector "!".
Record nst_index n := {
 nst_carrier : ZFSet;
 nst_key : ZFSet;
 nst_carrier_small : nst_carrier ∈ 𝕍 n
}.
Definition nst_code n side (i : nst_index n) := ⟨tag side;⟨nst_carrier n i;nst_key n i⟩⟩.
Definition nst_valid n i := pfst (psnd i) ∈ 𝕍 n.
Definition nst_data i (_ : nat) := pfst (psnd i).
Definition nst_domain (_ : ZFSet) c (_ : nat) (_ : ZFSet) := if c =? 0 then ∅ else setSingl ∅.
Definition nst_child i (_ _ : nat) (_ _ : ZFSet) :=
 ⟨tsel 2 (pfst i) (fun side => tag (1-side));⟨pfst (psnd i);𝒫 (psnd (psnd i))⟩⟩.
Definition nst_value (_ : ZFSet) c nr (h : nat -> ZFSet -> ZFSet) :=
 ⟨tag c;⟨nr;if c =? 0 then ∅ else h 0 ∅⟩⟩.
Lemma nst_child_valid n i c p nr d : nst_valid n i -> c < 2 -> p < 1 -> nr ∈ nst_data i c ->
 d ∈ nst_domain i c p nr -> nst_valid n (nst_child i c p nr d).
Proof.
 intros hi _ _ _ _.
 assert (same : pfst (psnd (nst_child i c p nr d)) ≡ pfst (psnd i)).
 { unfold nst_child. refine (trans (b:=pfst ⟨pfst (psnd i);𝒫 (psnd (psnd i))⟩) _ _); [apply fequal, psnd_pair|apply pfst_pair]. }
 exact (transpS (fun X => X ∈ 𝕍 n) (sym same) hi).
Qed.
Lemma nst_data_small n i c : nst_valid n i -> c < 2 -> nst_data i c ∈ 𝕍 n.
Proof. intros hi _. exact hi. Qed.
Lemma nst_domain_small n i c p nr : nst_valid n i -> c < 2 -> p < 1 -> nr ∈ nst_data i c ->
 nst_domain i c p nr ∈ 𝕍 n.
Proof. intros. unfold nst_domain. destruct (c =? 0); [apply empty_in_univ|apply setSingl_sorting, empty_in_univ]. Qed.
Lemma nst_value_ext n i c nr h h' : nst_valid n i -> c < 2 -> nr ∈ nst_data i c ->
 (forall p d, p < 1 -> d ∈ nst_domain i c p nr -> h p d ∈ 𝕍 n) ->
 (forall p d, p < 1 -> d ∈ nst_domain i c p nr -> h p d ≡ h' p d) ->
 nst_value i c nr h ≡ nst_value i c nr h'.
Proof.
 intros _ _ _ _ same. unfold nst_value. apply (fequal (fun x => ⟨tag c;⟨nr;x⟩⟩)).
 destruct (c =? 0) eqn:zero; [reflexivity|]. apply same; [lia|].
 unfold nst_domain. rw zero. apply inSetSingl; reflexivity.
Qed.
Lemma nst_value_small n i c nr h : nst_valid n i -> c < 2 -> nr ∈ nst_data i c ->
 (forall p d, p < 1 -> d ∈ nst_domain i c p nr -> h p d ∈ 𝕍 n) -> nst_value i c nr h ∈ 𝕍 n.
Proof.
 intros valid _ nr_in children. unfold nst_value.
 apply setMkPair_sorting; [apply tag_in_univ|]. apply setMkPair_sorting.
 - exact (ZFuniv_trans _ _ _ nr_in valid).
 - destruct (c =? 0) eqn:zero; [apply empty_in_univ|]. apply children; [lia|].
   unfold nst_domain. rw zero. apply inSetSingl; reflexivity.
Qed.
Lemma nst_value_inj n i c c' nr nr' h h' : nst_valid n i -> c < 2 -> c' < 2 ->
 nr ∈ nst_data i c -> nr' ∈ nst_data i c' ->
 (forall p d, p < 1 -> d ∈ nst_domain i c p nr -> h p d ∈ 𝕍 n) ->
 (forall p d, p < 1 -> d ∈ nst_domain i c' p nr' -> h' p d ∈ 𝕍 n) ->
 nst_value i c nr h ≡ nst_value i c' nr' h' -> c ≡ c' ∧ nr ≡ nr' ∧
 (forall p d, p < 1 -> d ∈ nst_domain i c p nr -> h p d ≡ h' p d).
Proof.
 intros _ _ _ _ _ _ _ equal. destruct (pair_inj _ _ _ _ equal) as [tags fields].
 have constructors := tag_inj _ _ tags. destruct constructors.
 destruct (pair_inj _ _ _ _ fields) as [datum values]. split; [reflexivity|]. split; [exact datum|].
 intros p d hp hd. assert (p = 0) by lia. subst p.
 unfold nst_domain in hd. destruct (c =? 0) eqn:zero.
 - destruct (ZFinempty _ hd).
 - apply inSetSingl in hd. destruct hd. exact values.
Qed.
Lemma nst_code_data n side (i : nst_index n) : pfst (psnd (nst_code n side i)) ≡ nst_carrier n i.
Proof.
 unfold nst_code. refine (trans (b:=pfst ⟨nst_carrier n i;nst_key n i⟩) _ _); [apply fequal, psnd_pair|apply pfst_pair].
Qed.
Lemma nst_code_valid n side (i : nst_index n) : nst_valid n (nst_code n side i).
Proof. exact (transpS (fun X => X ∈ 𝕍 n) (sym (nst_code_data n side i)) (nst_carrier_small n i)). Qed.
Lemma nst_main_valid n (i : nst_index n) : nst_valid (S n) (nst_code n 0 i).
Proof.
 exact (transpS (fun X => X ∈ 𝕍 (S n)) (sym (nst_code_data n 0 i))
   (univ_le_incl (n:=n) (m:=S n) ltac:(lia) _ (nst_carrier_small n i))).
Qed.
Definition nst_main n := stratified_main_operator 2 1 nst_data nst_domain nst_child nst_value (nst_code n 0) (nst_code n 1).
Definition nst_container n := stratified_container_operator 2 1 nst_data nst_domain nst_child nst_value (nst_code n 0) (nst_code n 1).
Example nst_nested_different_universes n :
 exS (nst_index n -> ZFSet) (fun Main => exS (nst_index n -> ZFSet) (fun Container =>
 (forall i, Main i ∈ 𝕍 (S n)) ∧ (forall i, Container i ∈ 𝕍 n) ∧
 (forall i x, x ∈ Main i ↔ nested_main (nst_main n) (nst_container n) (i,x)) ∧
 (forall i x, x ∈ Container i ↔ nested_container (nst_container n) (fun ix => ix.2 ∈ Main ix.1) (i,x)))).
Proof.
 exact (stratified_nested_set_model 2 1 nst_data nst_domain nst_child nst_value nst_valid
 nst_child_valid nst_data_small nst_domain_small nst_value_ext nst_value_small nst_value_inj
 (nst_code n 0) (nst_code n 1) (fun _ => S n) (fun _ => n) (nst_main_valid n) (nst_code_valid n 1)).
Qed.
Definition nst_next n (i : nst_index n) : nst_index n :=
 {| nst_carrier := nst_carrier n i; nst_key := 𝒫 (nst_key n i); nst_carrier_small := nst_carrier_small n i |}.
Example nst_recursive_change n side (i : nst_index n) c p nr d : side < 2 ->
 nst_child (nst_code n side i) c p nr d ≡ nst_code n (1-side) (nst_next n i).
Proof.
 intro bound. unfold nst_child, nst_code, nst_next.
 refine (trans (b:=⟨tsel 2 (tag side) (fun side => tag (1-side));⟨nst_carrier n i;𝒫 (nst_key n i)⟩⟩) _ _).
 - apply fequal2; [apply (fequal (fun x => tsel 2 x (fun side => tag (1-side)))); apply pfst_pair|].
   apply fequal2; [refine (trans (b:=pfst ⟨nst_carrier n i;nst_key n i⟩) _ _); [apply fequal, psnd_pair|apply pfst_pair]|].
   apply fequal. refine (trans (b:=psnd ⟨nst_carrier n i;nst_key n i⟩) _ _); [apply fequal, psnd_pair|apply psnd_pair].
 - apply (fequal2 (fun a b => ⟨a;b⟩)); [exact (tsel_tag 2 side (fun side => tag (1-side)) bound)|reflexivity].
Qed.
Example nst_unbounded_key n A : A ∈ 𝕍 n ->
 exS (nst_index n) (fun i => nst_key n i ≡ 𝕍 (S n) ∧ nst_valid n (nst_code n 1 i)).
Proof.
 intro small. exists {|nst_carrier := A;nst_key := 𝕍 (S n);nst_carrier_small := small|}.
 split; [reflexivity|apply nst_code_valid].
Qed.
Lemma nst_main_monotone n X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (nst_main n X Y) (nst_main n X' Y').
Proof. apply stratified_main_mono. Qed.
Lemma nst_container_monotone n X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (nst_container n X Y) (nst_container n X' Y').
Proof. apply stratified_container_mono. Qed.
Example nst_main_leaf n (i : nst_index n) nr : nr ∈ nst_carrier n i ->
 nested_main (nst_main n) (nst_container n) (i,⟨tag 0;⟨nr;∅⟩⟩).
Proof.
 intro datum. apply (nested_lfp_closed _ (nested_operator_mono _ _ (nst_main_monotone n) (nst_container_monotone n))).
 split; [exact ttS|]. exists 0. split; [apply lt_ltS; lia|]. exists nr. split.
 - exact (transpS (fun A => nr ∈ A) (sym (nst_code_data n 0 i)) datum).
 - exists (fun _ _ => ∅). split; [intros p d hp hd; destruct (ZFinempty _ hd)|reflexivity].
Qed.
Example nst_main_calls_container n (i : nst_index n) nr x : nr ∈ nst_carrier n i ->
 specialized_container (nst_main n) (nst_container n) (nst_next n i,x) ->
 nested_main (nst_main n) (nst_container n) (i,⟨tag 1;⟨nr;x⟩⟩).
Proof.
 intros datum member. apply (nested_lfp_closed _ (nested_operator_mono _ _ (nst_main_monotone n) (nst_container_monotone n))).
 split; [exact ttS|]. exists 1. split; [apply lt_ltS; lia|]. exists nr. split.
 - exact (transpS (fun A => nr ∈ A) (sym (nst_code_data n 0 i)) datum).
 - exists (fun _ _ => x). split; [|reflexivity]. intros p d hp hd.
   right. exists (nst_next n i). split; [exact (nst_recursive_change n 0 i 1 p nr d ltac:(lia))|exact member].
Qed.
Example nst_container_calls_main n (i : nst_index n) nr x : nr ∈ nst_carrier n i ->
 nested_main (nst_main n) (nst_container n) (nst_next n i,x) ->
 specialized_container (nst_main n) (nst_container n) (i,⟨tag 1;⟨nr;x⟩⟩).
Proof.
 intros datum member.
 apply (nested_lfp_closed _ (fun Y Y' le => nst_container_monotone n _ _ Y Y' (fun _ h => h) le)).
 split; [exact ttS|]. exists 1. split; [apply lt_ltS; lia|]. exists nr. split.
 - exact (transpS (fun A => nr ∈ A) (sym (nst_code_data n 1 i)) datum).
 - exists (fun _ _ => x). split; [|reflexivity]. intros p d hp hd.
   left. exists (nst_next n i). split; [exact (nst_recursive_change n 1 i 1 p nr d ltac:(lia))|exact member].
Qed.
End ModelNestedStratifiedTests.
