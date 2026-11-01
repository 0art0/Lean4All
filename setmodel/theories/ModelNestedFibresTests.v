(* Distributed under the terms of the MIT license. *)
(** A recursive family changes a potentially large administrative index at
    every edge. Its values still inhabit the fixed small universe. These are
    semantic signature regressions, not PCUIC typing certificates. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint ModelNestedFibres.
Module ModelNestedFibresTests (Import Z : IZFU).
Include ModelNestedFibres.ModelNestedFibres Z.
Import L.
Set Default Goal Selector "!".
Definition nfp_data (_ : ZFSet) (_ : nat) := setSingl ∅.
Definition nfp_domain (_ : ZFSet) c (_ : nat) (_ : ZFSet) := if c =? 0 then ∅ else setSingl ∅.
Definition nfp_child i (_ _ : nat) (_ _ : ZFSet) := 𝒫 i.
Definition nfp_value (_ : ZFSet) c (_ : ZFSet) (h : nat -> ZFSet -> ZFSet) :=
 ⟨tag c; if c =? 0 then ∅ else h 0 ∅⟩.
Definition nfp_valid (_ : ZFSet) := TrueS.
Lemma nfp_child_valid i c p nr d : nfp_valid i -> c < 2 -> p < 1 -> nr ∈ nfp_data i c ->
 d ∈ nfp_domain i c p nr -> nfp_valid (nfp_child i c p nr d).
Proof. intros; exact ttS. Qed.
Lemma nfp_data_small n i c : nfp_valid i -> c < 2 -> nfp_data i c ∈ 𝕍 n.
Proof. intros; apply setSingl_sorting, empty_in_univ. Qed.
Lemma nfp_domain_small n i c p nr : nfp_valid i -> c < 2 -> p < 1 ->
 nr ∈ nfp_data i c -> nfp_domain i c p nr ∈ 𝕍 n.
Proof. intros. unfold nfp_domain. destruct (c =? 0); [apply empty_in_univ|apply setSingl_sorting, empty_in_univ]. Qed.
Lemma nfp_value_ext n i c nr h h' : nfp_valid i -> c < 2 -> nr ∈ nfp_data i c ->
 (forall p d, p < 1 -> d ∈ nfp_domain i c p nr -> h p d ∈ 𝕍 n) ->
 (forall p d, p < 1 -> d ∈ nfp_domain i c p nr -> h p d ≡ h' p d) ->
 nfp_value i c nr h ≡ nfp_value i c nr h'.
Proof.
 intros _ _ _ _ equal. unfold nfp_value. apply (fequal (fun x => ⟨tag c;x⟩)).
 destruct (c =? 0) eqn:zero; [reflexivity|]. apply equal; [lia|].
 unfold nfp_domain. rw zero. apply inSetSingl; reflexivity.
Qed.
Lemma nfp_value_small n i c nr h : nfp_valid i -> c < 2 -> nr ∈ nfp_data i c ->
 (forall p d, p < 1 -> d ∈ nfp_domain i c p nr -> h p d ∈ 𝕍 n) -> nfp_value i c nr h ∈ 𝕍 n.
Proof.
 intros _ _ _ small. unfold nfp_value. apply setMkPair_sorting; [apply tag_in_univ|].
 destruct (c =? 0) eqn:zero; [apply empty_in_univ|]. apply small; [lia|].
 unfold nfp_domain. rw zero. apply inSetSingl; reflexivity.
Qed.
Lemma nfp_value_inj n i c c' nr nr' h h' : nfp_valid i -> c < 2 -> c' < 2 ->
 nr ∈ nfp_data i c -> nr' ∈ nfp_data i c' ->
 (forall p d, p < 1 -> d ∈ nfp_domain i c p nr -> h p d ∈ 𝕍 n) ->
 (forall p d, p < 1 -> d ∈ nfp_domain i c' p nr' -> h' p d ∈ 𝕍 n) ->
 nfp_value i c nr h ≡ nfp_value i c' nr' h' -> c ≡ c' ∧ nr ≡ nr' ∧
 (forall p d, p < 1 -> d ∈ nfp_domain i c p nr -> h p d ≡ h' p d).
Proof.
 intros _ _ _ nr_in nr_in' _ _ equal.
 destruct (pair_inj _ _ _ _ equal) as [tags values].
 have ctors := tag_inj _ _ tags. destruct ctors. split; [reflexivity|].
 apply inSetSingl in nr_in. apply inSetSingl in nr_in'. split; [exact (trans nr_in (sym nr_in'))|].
 intros p d hp hd. assert (p = 0) by lia. subst p.
 unfold nfp_domain in hd. destruct (c =? 0) eqn:zero.
 - destruct (ZFinempty _ hd).
 - apply inSetSingl in hd. destruct hd. cbn in values. exact values.
Qed.
Definition nfp_family n := nested_fibre_set 2 1 nfp_data nfp_domain nfp_child nfp_value nfp_valid n.
Example nfp_each_fibre_small n i : nfp_family n i ∈ 𝕍 n.
Proof.
 exact (nested_fibre_set_small 2 1 nfp_data nfp_domain nfp_child nfp_value nfp_valid n
  nfp_child_valid (nfp_data_small n) (nfp_domain_small n) (nfp_value_ext n)
  (nfp_value_small n) (nfp_value_inj n) i ttS).
Qed.
Example nfp_large_index_small_values n : nfp_family n (𝕍 (S n)) ∈ 𝕍 n.
Proof. apply nfp_each_fibre_small. Qed.
Example nfp_index_changes k root path c nr p d : c < 2 -> p < 1 ->
 nested_path_index 2 1 nfp_child root (S k) (nested_path_step path c nr p d) ≡
 𝒫 (nested_path_index 2 1 nfp_child root k path).
Proof. apply nested_path_index_step. Qed.
Example nfp_leaf n i : ⟨tag 0;∅⟩ ∈ nfp_family n i.
Proof.
 apply (sndS (nested_fibre_set_equation 2 1 nfp_data nfp_domain nfp_child nfp_value nfp_valid n
   (nfp_value_small n) i ⟨tag 0;∅⟩)).
 split; [exact ttS|]. exists 0. split; [apply lt_ltS; lia|]. exists ∅.
 split; [apply inSetSingl; reflexivity|]. exists (fun _ _ => ∅). split; [|reflexivity].
 intros p d _ impossible. destruct (ZFinempty _ impossible).
Qed.
Example nfp_branch n i x : x ∈ nfp_family n (𝒫 i) -> ⟨tag 1;x⟩ ∈ nfp_family n i.
Proof.
 intro hx. apply (sndS (nested_fibre_set_equation 2 1 nfp_data nfp_domain nfp_child nfp_value nfp_valid n
   (nfp_value_small n) i ⟨tag 1;x⟩)).
 split; [exact ttS|]. exists 1. split; [apply lt_ltS; lia|]. exists ∅.
 split; [apply inSetSingl; reflexivity|]. exists (fun _ _ => x). split; [intros; exact hx|reflexivity].
Qed.
Example nfp_two_steps n i : ⟨tag 1;⟨tag 1;⟨tag 0;∅⟩⟩⟩ ∈ nfp_family n i.
Proof. apply nfp_branch, nfp_branch, nfp_leaf. Qed.

(** Captured types range over the whole universe, but each box fibre only
    needs the elements of its own captured type as constructor data. *)
Definition nfb_data (A : ZFSet) (_ : nat) := A.
Definition nfb_domain (_ : ZFSet) (_ _ : nat) (_ : ZFSet) := ∅.
Definition nfb_value (_ : ZFSet) (_ : nat) x (_ : nat -> ZFSet -> ZFSet) := ⟨tag 0;enc [x]⟩.
Lemma nfb_value_small n A c nr h : A ∈ 𝕍 n -> c < 1 -> nr ∈ nfb_data A c ->
 (forall p d, p < 0 -> d ∈ nfb_domain A c p nr -> h p d ∈ 𝕍 n) -> nfb_value A c nr h ∈ 𝕍 n.
Proof.
 intros small _ present _. apply setMkPair_sorting; [apply tag_in_univ|].
 apply enc_in_univ. split; [exact (ZFuniv_trans _ _ _ present small)|exact ttS].
Qed.
Definition nfb_family n := nested_fibre_set 1 0 nfb_data nfb_domain nfp_child nfb_value (fun A => A ∈ 𝕍 n) n.
Example nfb_all_captured_types n A : A ∈ 𝕍 n -> nfb_family n A ∈ 𝕍 n.
Proof.
 intro valid. unfold nfb_family. refine (nested_fibre_set_small 1 0 nfb_data nfb_domain nfp_child nfb_value
   (fun A => A ∈ 𝕍 n) n _ _ _ _ (nfb_value_small n) _ A valid).
 - intros i c p nr d hi hc hp. lia.
 - intros i c hi hc. exact hi.
 - intros i c p nr hi hc hp. lia.
 - intros; reflexivity.
 - intros i c c' nr nr' h h' hi hc hc' hn hn' hh hh' equal.
   assert (c = c') by lia. subst c'. split; [reflexivity|].
   have tuple := enc_inj [nr] [nr'] eq_refl (sndS (pair_inj _ _ _ _ equal)).
   split; [exact (fequal (fun l => nth 0 l ∅) tuple)|]. intros p d hp. lia.
Qed.
Example nfb_exact_values n A x : x ∈ nfb_family n A ↔
 A ∈ 𝕍 n ∧ (∃ a ∈ A, x ≡ ⟨tag 0;enc [a]⟩).
Proof.
 split; intro present.
 - apply (fstS (nested_fibre_set_equation 1 0 nfb_data nfb_domain nfp_child nfb_value (fun A => A ∈ 𝕍 n) n
     (nfb_value_small n) A x)) in present.
   destruct present as [valid [c [hc [a [ha [h [children value]]]]]]].
   split; [exact valid|]. exists a. split; [exact ha|exact value].
 - apply (sndS (nested_fibre_set_equation 1 0 nfb_data nfb_domain nfp_child nfb_value (fun A => A ∈ 𝕍 n) n
     (nfb_value_small n) A x)).
   destruct present as [valid [a [ha value]]]. split; [exact valid|].
   exists 0. split; [apply lt_ltS; lia|]. exists a. split; [exact ha|].
   exists (fun _ _ => ∅). split; [intros p d hp; lia|exact value].
Qed.
Example nfb_unrestricted_source n A x : A ∈ 𝕍 n ->
 nested_lfp (nested_fibre_operator 1 0 nfb_data nfb_domain nfp_child nfb_value (fun _ => TrueS)) (A,x) ->
 x ∈ nfb_family n A.
Proof.
 intros valid present. apply (sndS (nested_fibre_membership 1 0 nfb_data nfb_domain nfp_child nfb_value
   (fun A => A ∈ 𝕍 n) n (nfb_value_small n) A x)).
 apply (sndS (nested_fibre_guard_irrelevant 1 0 nfb_data nfb_domain nfp_child nfb_value
   (fun A => A ∈ 𝕍 n) ltac:(intros i c p nr d hi hc hp; lia) A x valid)). exact present.
Qed.
End ModelNestedFibresTests.
