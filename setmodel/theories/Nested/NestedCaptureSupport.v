(* Distributed under the terms of the MIT license. *)
(** Support can be intersected while retaining all annotated PCUIC syntax. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICOnFreeVars.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedCapturePruning.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Lemma capture_shift_merge (p q r : nat -> bool) : (forall i, p i -> q i -> r i) ->
 forall n i, shiftnP n p i -> shiftnP n q i -> shiftnP n r i.
Proof.
 intros merge n i. unfold shiftnP. destruct (i <? n); cbn; auto.
Qed.
Lemma capture_support_merge t : forall (p q r : nat -> bool),
 (forall i, p i -> q i -> r i) ->
 on_free_vars p t -> on_free_vars q t -> on_free_vars r t.
Proof.
 induction t using term_forall_list_ind; simpl => //; solve_all.
 all: try (unfold test_def in *; rtoProp; now eauto using capture_shift_merge with all).
 all: (destruct a as [hd [hc ha]];
   first [now eapply hd; eauto | now eapply hc; eauto using capture_shift_merge | now eapply ha; eauto]).
Qed.

Definition capture_outside k n i := (i <? k) || (k+n <=? i).
Lemma capture_outside_shift p m k n i :
 shiftnP m p i -> capture_outside (m+k) n i ->
 shiftnP m (fun j => p j && capture_outside k n j) i.
Proof.
 unfold shiftnP, capture_outside.
 destruct (i <? m) eqn:local; cbn; [reflexivity|].
 move=> supported /orP [before|after]; rw supported /=; apply/orP.
 - left. apply Nat.ltb_lt. apply Nat.ltb_lt in before. apply Nat.ltb_ge in local. lia.
 - right. apply Nat.leb_le. apply Nat.leb_le in after. lia.
Qed.
Lemma capture_avoid_shift p m k n t :
 on_free_vars (fun i => shiftnP m p i && capture_outside (m+k) n i) t ->
 on_free_vars (shiftnP m (fun i => p i && capture_outside k n i)) t.
Proof.
 apply on_free_vars_impl. move=> i /andP [supported outside].
 now apply capture_outside_shift.
Qed.
Lemma capture_support_avoid t : forall p k n,
 on_free_vars p t -> noccur_between k n t ->
 on_free_vars (fun i => p i && capture_outside k n i) t.
Proof.
 induction t using term_forall_list_ind; simpl => //;
   unfold test_predicate_k, test_branch_k in *; solve_all.
 all: try (unfold test_def in *; rtoProp; now eauto using capture_avoid_shift with all).
 all: (destruct a as [hd [hc ha]];
   first [now eapply hd; eauto | now eapply hc; eauto using capture_avoid_shift | now eapply ha; eauto]).
Qed.
