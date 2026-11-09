(* Distributed under the terms of the MIT license. *)
(** Finite constructor signatures over observed, dependent telescope domains.
    An index stores one bounded set of encoded assignments per constructor.
    Each fibre keeps the original tag/assignment representation. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint ModelNestedFibres.
Module ModelNestedObservedConstructors (Import Z : IZFU).
Include ModelNestedFibres.ModelNestedFibres Z.
Import L.
Set Default Goal Selector "!".
Definition observed_constructor_data index c := dnth c index.
Definition observed_constructor_domain (_ : ZFSet) (_ _ : nat) (_ : ZFSet) := ∅.
Definition observed_constructor_child (_ : ZFSet) (_ _ : nat) (_ _ : ZFSet) := ∅.
Definition observed_constructor_value (_ : ZFSet) c encoded (_ : nat -> ZFSet -> ZFSet) := ⟨tag c;encoded⟩.
Definition observed_constructor_index_valid C n index : SProp := forall c, c < C -> dnth c index ∈ 𝕍 n.
Lemma observed_constructor_value_small C n index c encoded h :
 observed_constructor_index_valid C n index -> c < C -> encoded ∈ observed_constructor_data index c ->
 (forall p d, p < 0 -> d ∈ observed_constructor_domain index c p encoded -> h p d ∈ 𝕍 n) ->
 observed_constructor_value index c encoded h ∈ 𝕍 n.
Proof.
 intros valid bounded member _. apply setMkPair_sorting; [apply tag_in_univ|].
 exact (ZFuniv_trans _ _ _ member (valid _ bounded)).
Qed.
Definition observed_constructor_family C n := nested_fibre_set C 0 observed_constructor_data
 observed_constructor_domain observed_constructor_child observed_constructor_value
 (observed_constructor_index_valid C n) n.
Theorem observed_constructor_family_small C n index : observed_constructor_index_valid C n index ->
 observed_constructor_family C n index ∈ 𝕍 n.
Proof.
 intro valid. unfold observed_constructor_family.
 refine (nested_fibre_set_small C 0 observed_constructor_data observed_constructor_domain
   observed_constructor_child observed_constructor_value (observed_constructor_index_valid C n) n
   _ _ _ _ (observed_constructor_value_small C n) _ index valid).
 - intros i c p nr d hi hc hp. lia.
 - intros i c hi hc. exact (hi c hc).
 - intros i c p nr hi hc hp. lia.
 - intros; reflexivity.
 - intros i c c' nr nr' h h' hi hc hc' hn hn' hh hh' equal.
   pose proof (pair_inj _ _ _ _ equal) as [tags tuples].
   split; [exact (tag_inj _ _ tags)|]. split; [exact tuples|]. intros p d hp. lia.
Qed.
Theorem observed_constructor_family_values C n index x :
 x ∈ observed_constructor_family C n index ↔ observed_constructor_index_valid C n index ∧
 exS nat (fun c => ltS c C ∧ (∃ encoded ∈ dnth c index, x ≡ ⟨tag c;encoded⟩)).
Proof.
 split; intro member.
 - apply (fstS (nested_fibre_set_equation C 0 observed_constructor_data observed_constructor_domain
     observed_constructor_child observed_constructor_value (observed_constructor_index_valid C n) n
     (observed_constructor_value_small C n) index x)) in member.
   destruct member as [valid [c [bounded [encoded [present [h [children value]]]]]]].
   split; [exact valid|]. exists c. split; [exact bounded|]. exists encoded. split; assumption.
 - apply (sndS (nested_fibre_set_equation C 0 observed_constructor_data observed_constructor_domain
     observed_constructor_child observed_constructor_value (observed_constructor_index_valid C n) n
     (observed_constructor_value_small C n) index x)).
   destruct member as [valid [c [bounded [encoded [present value]]]]].
   split; [exact valid|]. exists c. split; [exact bounded|]. exists encoded. split; [exact present|].
   exists (fun _ _ => ∅). split; [intros p d hp; lia|exact value].
Qed.
(** Changing observations covariantly changes the auxiliary family covariantly. *)
Theorem observed_constructor_family_mono C n left right :
 observed_constructor_index_valid C n left -> observed_constructor_index_valid C n right ->
 (forall k, k < C -> dnth k left ⊂ dnth k right) ->
 observed_constructor_family C n left ⊂ observed_constructor_family C n right.
Proof.
 intros hl hr included x member.
 apply (fstS (observed_constructor_family_values _ _ _ _)) in member.
 apply (sndS (observed_constructor_family_values _ _ _ _)).
 destruct member as [_ [k [bounded [encoded [present equal]]]]].
 split; [exact hr|]. exists k. split; [exact bounded|]. exists encoded. split; [|exact equal].
 exact (included k (ltS_lt _ _ bounded) _ present).
Qed.
Theorem observed_constructor_introduction C n index c encoded :
 observed_constructor_index_valid C n index -> c < C -> encoded ∈ dnth c index ->
 ⟨tag c;encoded⟩ ∈ observed_constructor_family C n index.
Proof.
 intros valid bounded member. apply (sndS (observed_constructor_family_values C n index _)).
 split; [exact valid|]. exists c. split; [now apply lt_ltS|]. exists encoded. split; [exact member|reflexivity].
Qed.
Theorem observed_constructor_elimination C n index (B : ZFSet -> ZFSet) branch :
 (forall c encoded, c < C -> encoded ∈ dnth c index -> branch c encoded ∈ B ⟨tag c;encoded⟩) ->
 forall value, value ∈ observed_constructor_family C n index ->
 exS nat (fun c => ltS c C ∧ branch c (psnd value) ∈ B value).
Proof.
 intros step value member. apply (fstS (observed_constructor_family_values _ _ _ _)) in member.
 destruct member as [_ [c [bounded [encoded [present equal]]]]].
 exists c. split; [exact bounded|].
 refine (transpS (fun value => branch c (psnd value) ∈ B value) (sym equal) _).
 exact (transpS (fun result => branch c result ∈ B ⟨tag c;encoded⟩)
   (sym (psnd_pair _ _)) (step _ _ (ltS_lt _ _ bounded) present)).
Qed.
End ModelNestedObservedConstructors.
