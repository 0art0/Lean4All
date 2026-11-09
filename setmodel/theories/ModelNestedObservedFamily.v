(* Distributed under the terms of the MIT license. *)
(** An auxiliary family indexed by an observed type. Its indices range over a
    universe, while each fibre is small in that same universe. The fixed point
    uses the original one-field constructor representation; no captured payload
    is included in its index or values. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint ModelNestedFibres.
Module ModelNestedObservedFamily (Import Z : IZFU).
Include ModelNestedFibres.ModelNestedFibres Z.
Import L.
Set Default Goal Selector "!".
Definition observed_data (A : ZFSet) (_ : nat) := A.
Definition observed_domain (_ : ZFSet) (_ _ : nat) (_ : ZFSet) := ∅.
Definition observed_value (_ : ZFSet) (_ : nat) x (_ : nat -> ZFSet -> ZFSet) := ⟨tag 0;enc [x]⟩.
Lemma observed_value_small n A c nr h : A ∈ 𝕍 n -> c < 1 -> nr ∈ observed_data A c ->
 (forall p d, p < 0 -> d ∈ observed_domain A c p nr -> h p d ∈ 𝕍 n) -> observed_value A c nr h ∈ 𝕍 n.
Proof.
 intros small _ present _. apply setMkPair_sorting; [apply tag_in_univ|].
 apply enc_in_univ. split; [exact (ZFuniv_trans _ _ _ present small)|exact ttS].
Qed.
Definition observed_child (_ : ZFSet) (_ _ : nat) (_ _ : ZFSet) := ∅.
Definition observed_family n := nested_fibre_set 1 0 observed_data observed_domain observed_child observed_value (fun A => A ∈ 𝕍 n) n.
Theorem observed_family_small n A : A ∈ 𝕍 n -> observed_family n A ∈ 𝕍 n.
Proof.
 intro valid. unfold observed_family. refine (nested_fibre_set_small 1 0 observed_data observed_domain observed_child observed_value
   (fun A => A ∈ 𝕍 n) n _ _ _ _ (observed_value_small n) _ A valid).
 - intros i c p nr d hi hc hp. lia.
 - intros i c hi hc. exact hi.
 - intros i c p nr hi hc hp. lia.
 - intros; reflexivity.
 - intros i c c' nr nr' h h' hi hc hc' hn hn' hh hh' equal.
   assert (c = c') by lia. subst c'. split; [reflexivity|].
   have tuple := enc_inj [nr] [nr'] eq_refl (sndS (pair_inj _ _ _ _ equal)).
   split; [exact (fequal (fun l => nth 0 l ∅) tuple)|]. intros p d hp. lia.
Qed.
Theorem observed_family_values n A x : x ∈ observed_family n A ↔
 A ∈ 𝕍 n ∧ (∃ a ∈ A, x ≡ ⟨tag 0;enc [a]⟩).
Proof.
 split; intro present.
 - apply (fstS (nested_fibre_set_equation 1 0 observed_data observed_domain observed_child observed_value (fun A => A ∈ 𝕍 n) n
     (observed_value_small n) A x)) in present.
   destruct present as [valid [c [hc [a [ha [h [children value]]]]]]].
   split; [exact valid|]. exists a. split; [exact ha|exact value].
 - apply (sndS (nested_fibre_set_equation 1 0 observed_data observed_domain observed_child observed_value (fun A => A ∈ 𝕍 n) n
     (observed_value_small n) A x)).
   destruct present as [valid [a [ha value]]]. split; [exact valid|].
   exists 0. split; [apply lt_ltS; lia|]. exists a. split; [exact ha|].
   exists (fun _ _ => ∅). split; [intros p d hp; lia|exact value].
Qed.
Lemma observed_constructor n A a : A ∈ 𝕍 n -> a ∈ A ->
 ⟨tag 0;enc [a]⟩ ∈ observed_family n A.
Proof.
 intros valid present. apply (sndS (observed_family_values _ _ _)).
 split; [exact valid|]. exists a. split; [exact present|reflexivity].
Qed.
Definition observed_case (branch : ZFSet -> ZFSet) value := branch (dnth 0 (psnd value)).
Lemma observed_case_constructor branch a :
 observed_case branch ⟨tag 0;enc [a]⟩ ≡ branch a.
Proof.
 unfold observed_case. apply fequal.
 refine (trans (fequal (dnth 0) (psnd_pair _ _)) _). apply pfst_pair.
Qed.
Theorem observed_dependent_elimination n A (B : ZFSet -> ZFSet) branch :
 (forall a, a ∈ A -> branch a ∈ B ⟨tag 0;enc [a]⟩) ->
 forall value, value ∈ observed_family n A -> observed_case branch value ∈ B value.
Proof.
 intros step value present. apply (fstS (observed_family_values _ _ _)) in present.
 destruct present as [_ [a [ha value_eq]]].
 refine (transpS (fun value => observed_case branch value ∈ B value) (sym value_eq) _).
 exact (transpS (fun result => result ∈ B ⟨tag 0;enc [a]⟩)
   (sym (observed_case_constructor _ _)) (step _ ha)).
Qed.
End ModelNestedObservedFamily.
