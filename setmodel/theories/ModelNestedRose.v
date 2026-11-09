(* Distributed under the terms of the MIT license. *)
(** The paper's rose-tree/list example, as sets in the existing IZFU model.
    Specialized lists use the SAME constructor values as ordinary lists.
    This validates mutualization semantically; no PCUIC syntactic translation
    or extension of [only_supported] is claimed here. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelCountable NestedFixedPoint.
Module ModelNestedRose (Import Z : IZFU).
Include ModelCountable.ModelCountable Z.
Import L.
Set Default Goal Selector "!".

Definition rose_leaf a := ⟨ tag 0 ; enc [a] ⟩.
Definition rose_node l := ⟨ tag 1 ; enc [l] ⟩.
Definition rose_nil := ⟨ tag 0 ; enc [] ⟩.
Definition rose_cons r l := ⟨ tag 1 ; enc [r;l] ⟩.
Definition rose_step (A : ZFSet) (_ : nested_pred ZFSet) (L : nested_pred ZFSet) z : SProp :=
  (exS ZFSet (fun a => a ∈ A ∧ z ≡ rose_leaf a)) ∨
  (exS ZFSet (fun l => L l ∧ z ≡ rose_node l)).
Definition rose_list_step (R L : nested_pred ZFSet) z : SProp :=
  z ≡ rose_nil ∨ exS ZFSet (fun r => R r ∧ exS ZFSet (fun l => L l ∧ z ≡ rose_cons r l)).
Lemma rose_step_mono A X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
  nested_le (rose_step A X Y) (rose_step A X' Y').
Proof.
 intros _ incl z [[a [ha eq]]|[l [hl eq]]].
 - left. exists a. now split.
 - right. exists l. split; [exact (incl l hl)|exact eq].
Qed.
Lemma rose_list_step_mono X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
  nested_le (rose_list_step X Y) (rose_list_step X' Y').
Proof.
 intros inclX inclY z [eq|[r [hr [l [hl eq]]]]]; [now left|].
 right. exists r. split; [exact (inclX r hr)|]. exists l. split; [exact (inclY l hl)|exact eq].
Qed.
Definition rose A := nested_main (rose_step A) rose_list_step.
Definition rose_list R := nested_container rose_list_step R.
Definition mutual_rose A := mutual_main (rose_step A) rose_list_step.
Definition mutual_rose_list A := mutual_container (rose_step A) rose_list_step.
Theorem rose_mutual A x : rose A x ↔ mutual_rose A x.
Proof. exact (nested_mutual_main _ _ (rose_step_mono A) rose_list_step_mono x). Qed.
Theorem rose_list_mutual A x : rose_list (rose A) x ↔ mutual_rose_list A x.
Proof. exact (nested_mutual_container _ _ (rose_step_mono A) rose_list_step_mono x). Qed.
Lemma rose_list_mono R R' : nested_le R R' -> nested_le (rose_list R) (rose_list R').
Proof. exact (nested_container_mono _ rose_list_step_mono R R'). Qed.

Lemma rose_list_nil R : rose_list R rose_nil.
Proof.
 apply (nested_lfp_closed (rose_list_step R)).
 - intros Y Y' le. apply rose_list_step_mono; [intros x h; exact h|exact le].
 - left. reflexivity.
Qed.
Lemma rose_list_cons R r l : R r -> rose_list R l -> rose_list R (rose_cons r l).
Proof.
 intros hr hl. apply (nested_lfp_closed (rose_list_step R)).
 - intros Y Y' le. apply rose_list_step_mono; [intros x h; exact h|exact le].
 - right. exists r. split; [exact hr|]. exists l. split; [exact hl|reflexivity].
Qed.
Lemma rose_leaf_intro A a : a ∈ A -> rose A (rose_leaf a).
Proof.
 intro ha. apply (nested_lfp_closed (nested_operator (rose_step A) rose_list_step)).
 - exact (nested_operator_mono _ _ (rose_step_mono A) rose_list_step_mono).
 - left. exists a. split; [exact ha|reflexivity].
Qed.
Lemma rose_node_intro A l : rose_list (rose A) l -> rose A (rose_node l).
Proof.
 intro hl. apply (nested_lfp_closed (nested_operator (rose_step A) rose_list_step)).
 - exact (nested_operator_mono _ _ (rose_step_mono A) rose_list_step_mono).
 - right. exists l. split; [exact hl|reflexivity].
Qed.
Example rose_empty_node A : rose A (rose_node rose_nil).
Proof. apply rose_node_intro, rose_list_nil. Qed.
Example rose_two_leaves A a b : a ∈ A -> b ∈ A ->
 rose A (rose_node (rose_cons (rose_leaf a) (rose_cons (rose_leaf b) rose_nil))).
Proof.
 intros ha hb. apply rose_node_intro, rose_list_cons; [now apply rose_leaf_intro|].
 apply rose_list_cons; [now apply rose_leaf_intro|apply rose_list_nil].
Qed.

(** Nested induction asks for the motive at every tree in the list field. *)
Theorem rose_induction A (P : nested_pred ZFSet)
 (leaf : forall a, a ∈ A -> P (rose_leaf a))
 (node : forall l, rose_list (fun r => rose A r ∧ P r) l -> P (rose_node l)) :
 nested_le (rose A) P.
Proof.
 apply nested_lfp_ind; [exact (nested_operator_mono _ _ (rose_step_mono A) rose_list_step_mono)|].
 intros z [[a [ha eq]]|[l [hl eq]]].
 - exact (transpS P (sym eq) (leaf a ha)).
 - exact (transpS P (sym eq) (node l hl)).
Qed.

(** A universe-small bound for all finite constructor codes with labels in A.
    Unlike a comprehension over the whole universe, this does not raise the
    universe level. Extra elements in the bound are removed by comprehension. *)
Fixpoint rose_stage (A : ZFSet) (k : nat) : ZFSet :=
 match k with
 | 0 => A ∪ ZFpairing (tag 0) (tag 1)
 | S k => rose_stage A k ∪ 𝒫 (𝒫 (rose_stage A k))
 end.
Lemma rose_stage_small n A : A ∈ 𝕍 n -> forall k, rose_stage A k ∈ 𝕍 n.
Proof.
 intros hA k. induction k as [|k ih]; cbn.
 - apply setUnion_typing; [exact hA|]. apply ZFuniv_pair; [exact (tag_in_univ n 0)|exact (tag_in_univ n 1)].
 - apply setUnion_typing; [exact ih|]. apply ZFuniv_power, ZFuniv_power, ih.
Qed.
Lemma rose_stage_incl A k l : k <= l -> rose_stage A k ⊂ rose_stage A l.
Proof.
 intros le. induction le as [|l le ih]; intros x hx; [exact hx|].
 apply inSetUnion. left. exact (ih x hx).
Qed.
Lemma pair_in_double_power B x y : x ∈ B -> y ∈ B -> ⟨ x ; y ⟩ ∈ 𝒫 (𝒫 B).
Proof.
 intros hx hy. apply ZFinpower. intros z hz. apply ZFinpairing in hz.
 destruct hz as [eq|eq].
 - refine (transpS (fun z => z ∈ 𝒫 B) (sym eq) _). apply ZFinpower.
   intros a ha. apply ZFinpairing in ha. destruct ha as [e|e]; exact (transpS (fun a => a ∈ B) (sym e) hx).
 - refine (transpS (fun z => z ∈ 𝒫 B) (sym eq) _). apply ZFinpower.
   intros a ha. apply ZFinpairing in ha. destruct ha as [e|e].
   + exact (transpS (fun a => a ∈ B) (sym e) hx).
   + exact (transpS (fun a => a ∈ B) (sym e) hy).
Qed.
Lemma rose_code_bound n A (hA : A ∈ 𝕍 n) :
 exS ZFSet (fun H => H ∈ 𝕍 n ∧ A ⊂ H ∧ tag 0 ∈ H ∧ tag 1 ∈ H ∧
   (forall x y, x ∈ H -> y ∈ H -> ⟨ x ; y ⟩ ∈ H)).
Proof.
 destruct (union_nat_in_univ n (rose_stage A) (rose_stage_small n A hA)) as [H [small member]].
 exists H. split; [exact small|]. split.
 - intros x hx. apply member. exists 0. apply inSetUnion. now left.
 - split.
   + apply member. exists 0. apply inSetUnion. right. apply ZFinpairing. left. reflexivity.
   + split.
     * apply member. exists 0. apply inSetUnion. right. apply ZFinpairing. right. reflexivity.
     * intros x y hx hy. apply member in hx, hy. destruct hx as [k hx], hy as [l hy].
       apply member. exists (S (Nat.max k l)). apply inSetUnion. right. apply pair_in_double_power.
       -- exact (rose_stage_incl A k _ (Nat.le_max_l k l) x hx).
       -- exact (rose_stage_incl A l _ (Nat.le_max_r k l) y hy).
Qed.

Lemma rose_mutual_bound A H (labels : A ⊂ H) (zero : tag 0 ∈ H) (one : tag 1 ∈ H)
 (pair : forall x y, x ∈ H -> y ∈ H -> ⟨ x ; y ⟩ ∈ H) :
 nested_le (mutual_operator (rose_step A) rose_list_step
   (fun k => match k with inl x | inr x => x ∈ H end))
   (fun k => match k with inl x | inr x => x ∈ H end).
Proof.
 intros [z|z]; cbn.
 - intros [[a [ha eq]]|[l [hl eq]]]; refine (transpS (fun z => z ∈ H) (sym eq) _).
   + apply pair; [exact zero|]. apply pair; [exact (labels a ha)|exact zero].
   + apply pair; [exact one|]. apply pair; [exact hl|exact zero].
 - intros [eq|[r [hr [l [hl eq]]]]]; refine (transpS (fun z => z ∈ H) (sym eq) _).
   + apply pair; exact zero.
   + apply pair; [exact one|]. apply pair; [exact hr|]. apply pair; [exact hl|exact zero].
Qed.

(** The original nested type and its list container are actual small sets,
    with precisely the membership of the specialized mutual definition. *)
Theorem rose_set_model n A (hA : A ∈ 𝕍 n) :
 exS ZFSet (fun Trees => exS ZFSet (fun Lists =>
   Trees ∈ 𝕍 n ∧ Lists ∈ 𝕍 n ∧
   (forall x, x ∈ Trees ↔ rose A x) ∧
   (forall x, x ∈ Lists ↔ rose_list (fun r => r ∈ Trees) x) ∧
   (forall x, x ∈ Trees ↔ mutual_rose A x) ∧
   (forall x, x ∈ Lists ↔ mutual_rose_list A x))).
Proof.
 destruct (rose_code_bound n A hA) as [H [small [labels [zero [one pair]]]]].
 pose proof (nested_lfp_least _ _ (rose_mutual_bound A H labels zero one pair)) as bounded.
 set (Trees := ZFcomp H (rose A)).
 set (Lists := ZFcomp H (rose_list (rose A))).
 assert (trees : forall x, x ∈ Trees ↔ rose A x).
 { intro x. split; [intro h; exact (sndS (fstS (ZFincomp _ _ _) h))|].
   intro h. apply ZFincomp. split; [apply (bounded (inl x)); exact (fstS (rose_mutual A x) h)|exact h]. }
 assert (lists : forall x, x ∈ Lists ↔ rose_list (rose A) x).
 { intro x. split; [intro h; exact (sndS (fstS (ZFincomp _ _ _) h))|].
   intro h. apply ZFincomp. split; [apply (bounded (inr x)); exact (fstS (rose_list_mutual A x) h)|exact h]. }
 exists Trees, Lists. split; [apply setComp_sorting, small|].
 split; [apply setComp_sorting, small|]. split; [exact trees|]. split.
 - intro x. split; intro h.
   + apply lists in h. refine (rose_list_mono _ _ _ x h). intros r hr. exact (sndS (trees r) hr).
   + apply lists. refine (rose_list_mono _ _ _ x h). intros r hr. exact (fstS (trees r) hr).
 - split; intro x.
   + split; intro h.
     * exact (fstS (rose_mutual A x) (fstS (trees x) h)).
     * exact (sndS (trees x) (sndS (rose_mutual A x) h)).
   + split; intro h.
     * exact (fstS (rose_list_mutual A x) (fstS (lists x) h)).
     * exact (sndS (lists x) (sndS (rose_list_mutual A x) h)).
Qed.
End ModelNestedRose.
