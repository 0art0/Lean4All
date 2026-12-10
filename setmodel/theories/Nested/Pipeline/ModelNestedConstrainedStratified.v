(* Distributed under the terms of the MIT license. *)
(** Simultaneous nested families may inhabit different universes. Reachable
    children stay below the current value universe; administrative indices
    need not inhabit it. All signature obligations remain explicit. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint
 ModelNested ModelNestedConstrainedFibres.
Module ModelNestedConstrainedStratified (Import Z : IZFU).
Include ModelNestedConstrainedFibres.ModelNestedConstrainedFibres Z.
Module N := ModelNested.ModelNested Z.
Import L.
Set Default Goal Selector "!".
Section Stratified.
Context (C P : nat) (NR : ZFSet -> nat -> ZFSet)
 (Dom : ZFSet -> nat -> nat -> ZFSet -> ZFSet)
 (child : ZFSet -> nat -> nat -> ZFSet -> ZFSet -> ZFSet)
 (mkv : ZFSet -> nat -> ZFSet -> (nat -> ZFSet -> ZFSet) -> ZFSet)
 (Valid : nat -> ZFSet -> SProp)
 (Admissible : ZFSet -> nat -> ZFSet -> (nat -> ZFSet -> ZFSet) -> SProp).
Context
 (child_valid : forall n i c p nr d, Valid n i -> c < C -> p < P -> nr ∈ NR i c ->
   d ∈ Dom i c p nr -> Valid n (child i c p nr d))
 (NR_small : forall n i c, Valid n i -> c < C -> NR i c ∈ 𝕍 n)
 (Dom_small : forall n i c p nr, Valid n i -> c < C -> p < P ->
   nr ∈ NR i c -> Dom i c p nr ∈ 𝕍 n)
 (value_ext : forall n i c nr h h', Valid n i -> c < C -> nr ∈ NR i c ->
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ∈ 𝕍 n) ->
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ≡ h' p d) -> mkv i c nr h ≡ mkv i c nr h')
 (value_small : forall n i c nr h, Valid n i -> c < C -> nr ∈ NR i c ->
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ∈ 𝕍 n) -> mkv i c nr h ∈ 𝕍 n)
 (value_inj : forall n i c c' nr nr' h h', Valid n i -> c < C -> c' < C ->
   nr ∈ NR i c -> nr' ∈ NR i c' -> Admissible i c nr h -> Admissible i c' nr' h' ->
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ∈ 𝕍 n) ->
   (forall p d, p < P -> d ∈ Dom i c' p nr' -> h' p d ∈ 𝕍 n) ->
   mkv i c nr h ≡ mkv i c' nr' h' -> c ≡ c' ∧ nr ≡ nr' ∧
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ≡ h' p d)).
Let H := nested_fibre_operator C P NR Dom child mkv (fun _ => TrueS) Admissible.
(** A cutoff is chosen from the source family's syntactic universe data,
    independently of its encoded semantic index. Validity is a reachable
    invariant for that cutoff, not a size bound on the encoded index. *)
Context {I J : Set} (main_code : I -> ZFSet) (container_code : J -> ZFSet)
 (main_level : I -> nat) (container_level : J -> nat)
 (main_valid : forall i, Valid (main_level i) (main_code i))
 (container_valid : forall j, Valid (container_level j) (container_code j)).
Definition stratified_main_bound i :=
 nested_fibre_set C P NR Dom child mkv (Valid (main_level i)) Admissible (main_level i) (main_code i).
Definition stratified_container_bound j :=
 nested_fibre_set C P NR Dom child mkv (Valid (container_level j)) Admissible (container_level j) (container_code j).
Lemma stratified_main_bound_membership i x :
 x ∈ stratified_main_bound i ↔ nested_lfp H (main_code i,x).
Proof.
 exact (nested_fibre_source_membership C P NR Dom child mkv (Valid (main_level i)) Admissible
   (child_valid (main_level i)) (main_level i) (value_small (main_level i))
   (main_code i) x (main_valid i)).
Qed.
Lemma stratified_container_bound_membership j x :
 x ∈ stratified_container_bound j ↔ nested_lfp H (container_code j,x).
Proof.
 exact (nested_fibre_source_membership C P NR Dom child mkv (Valid (container_level j)) Admissible
   (child_valid (container_level j)) (container_level j) (value_small (container_level j))
   (container_code j) x (container_valid j)).
Qed.
Lemma stratified_main_bound_small i : stratified_main_bound i ∈ 𝕍 (main_level i).
Proof.
 exact (nested_fibre_set_small C P NR Dom child mkv (Valid (main_level i)) Admissible (main_level i)
   (child_valid (main_level i)) (NR_small (main_level i)) (Dom_small (main_level i))
   (value_ext (main_level i)) (value_small (main_level i)) (value_inj (main_level i))
   (main_code i) (main_valid i)).
Qed.
Lemma stratified_container_bound_small j : stratified_container_bound j ∈ 𝕍 (container_level j).
Proof.
 exact (nested_fibre_set_small C P NR Dom child mkv (Valid (container_level j)) Admissible (container_level j)
   (child_valid (container_level j)) (NR_small (container_level j)) (Dom_small (container_level j))
   (value_ext (container_level j)) (value_small (container_level j)) (value_inj (container_level j))
   (container_code j) (container_valid j)).
Qed.
Definition stratified_merge (X : nested_pred (I * ZFSet)) (Y : nested_pred (J * ZFSet)) : nested_pred (ZFSet * ZFSet) :=
 fun ix => (exS I (fun i => ix.1 ≡ main_code i ∧ X (i,ix.2))) ∨
           (exS J (fun i => ix.1 ≡ container_code i ∧ Y (i,ix.2))).
Definition stratified_main_operator X Y : nested_pred (I * ZFSet) :=
 fun ix => H (stratified_merge X Y) (main_code ix.1,ix.2).
Definition stratified_container_operator X Y : nested_pred (J * ZFSet) :=
 fun ix => H (stratified_merge X Y) (container_code ix.1,ix.2).
Lemma stratified_merge_mono X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (stratified_merge X Y) (stratified_merge X' Y').
Proof.
 intros xx yy ix [[i [eq hx]]|[i [eq hy]]].
 - left. exists i. split; [exact eq|exact (xx _ hx)].
 - right. exists i. split; [exact eq|exact (yy _ hy)].
Qed.
Lemma stratified_main_mono X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (stratified_main_operator X Y) (stratified_main_operator X' Y').
Proof.
 intros xx yy ix. apply nested_fibre_operator_mono, stratified_merge_mono; assumption.
Qed.
Lemma stratified_container_mono X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (stratified_container_operator X Y) (stratified_container_operator X' Y').
Proof.
 intros xx yy ix. apply nested_fibre_operator_mono, stratified_merge_mono; assumption.
Qed.
Lemma stratified_merged_bound : nested_le
 (stratified_merge (fun ix => ix.2 ∈ stratified_main_bound ix.1)
                   (fun ix => ix.2 ∈ stratified_container_bound ix.1)) (nested_lfp H).
Proof.
 intros [i x] [[j [eq hx]]|[j [eq hx]]]; cbn in *.
 - exact (transpS (fun a => nested_lfp H (a,x)) (sym eq) (fstS (stratified_main_bound_membership j x) hx)).
 - exact (transpS (fun a => nested_lfp H (a,x)) (sym eq) (fstS (stratified_container_bound_membership j x) hx)).
Qed.
Lemma stratified_mutual_bound : nested_le
 (mutual_operator stratified_main_operator stratified_container_operator
   (N.nested_bound stratified_main_bound stratified_container_bound))
 (N.nested_bound stratified_main_bound stratified_container_bound).
Proof.
 intros [[i x]|[i x]] hx.
 - apply stratified_main_bound_membership.
   apply (nested_lfp_closed H (nested_fibre_operator_mono C P NR Dom child mkv (fun _ => TrueS) Admissible)).
   exact (nested_fibre_operator_mono C P NR Dom child mkv (fun _ => TrueS) Admissible _ _ stratified_merged_bound _ hx).
 - apply stratified_container_bound_membership.
   apply (nested_lfp_closed H (nested_fibre_operator_mono C P NR Dom child mkv (fun _ => TrueS) Admissible)).
   exact (nested_fibre_operator_mono C P NR Dom child mkv (fun _ => TrueS) Admissible _ _ stratified_merged_bound _ hx).
Qed.
Definition stratified_main_set := N.nested_set stratified_main_operator stratified_container_operator stratified_main_bound.
Definition stratified_container_set := N.specialized_set stratified_main_operator stratified_container_operator stratified_container_bound.
Lemma stratified_main_set_membership i x : x ∈ stratified_main_set i ↔
 nested_main stratified_main_operator stratified_container_operator (i,x).
Proof.
 exact (N.in_nested_set _ _ stratified_main_mono stratified_container_mono
 stratified_main_bound stratified_container_bound stratified_mutual_bound i x).
Qed.
Lemma stratified_container_set_membership i x : x ∈ stratified_container_set i ↔
 specialized_container stratified_main_operator stratified_container_operator (i,x).
Proof.
 exact (N.in_specialized_set _ _ stratified_main_mono stratified_container_mono
 stratified_main_bound stratified_container_bound stratified_mutual_bound i x).
Qed.
Theorem stratified_main_set_closed : nested_le
 (stratified_main_operator (fun ix => ix.2 ∈ stratified_main_set ix.1)
                          (fun ix => ix.2 ∈ stratified_container_set ix.1))
 (fun ix => ix.2 ∈ stratified_main_set ix.1).
Proof.
 intros [i x] hx. apply stratified_main_set_membership.
 apply (nested_lfp_closed _ (nested_operator_mono _ _ stratified_main_mono stratified_container_mono)).
 refine (stratified_main_mono _ _ _ _ _ _ _ hx).
 - intros [j y] hy. exact (fstS (stratified_main_set_membership j y) hy).
 - intros [j y] hy. exact (fstS (stratified_container_set_membership j y) hy).
Qed.
Theorem stratified_container_set_closed : nested_le
 (stratified_container_operator (fun ix => ix.2 ∈ stratified_main_set ix.1)
                               (fun ix => ix.2 ∈ stratified_container_set ix.1))
 (fun ix => ix.2 ∈ stratified_container_set ix.1).
Proof.
 intros [i x] hx. apply stratified_container_set_membership.
 apply (nested_lfp_closed _ (fun Y Y' le => stratified_container_mono _ _ Y Y' (fun _ h => h) le)).
 refine (stratified_container_mono _ _ _ _ _ _ _ hx).
 - intros [j y] hy. exact (fstS (stratified_main_set_membership j y) hy).
 - intros [j y] hy. exact (fstS (stratified_container_set_membership j y) hy).
Qed.
Theorem stratified_nested_induction (Q : nested_pred (I * ZFSet)) (R : nested_pred (J * ZFSet)) :
 nested_le (stratified_main_operator Q R) Q -> nested_le (stratified_container_operator Q R) R ->
 (forall i x, x ∈ stratified_main_set i -> Q (i,x)) ∧
 (forall i x, x ∈ stratified_container_set i -> R (i,x)).
Proof.
 intros main_step container_step.
 destruct (nested_mutual_induction _ _ stratified_main_mono stratified_container_mono
   Q R main_step container_step) as [main_ind container_ind].
 split; intros i x hx.
 - exact (main_ind _ (fstS (stratified_main_set_membership i x) hx)).
 - exact (container_ind _ (fstS (stratified_container_set_membership i x) hx)).
Qed.
(** A bounded suboperator may impose result-index constraints which the
    signature used for the universe bound deliberately forgets. *)
Theorem stratified_suboperator_set_model
 (F : nested_pred (I * ZFSet) -> nested_pred (J * ZFSet) -> nested_pred (I * ZFSet))
 (G : nested_pred (I * ZFSet) -> nested_pred (J * ZFSet) -> nested_pred (J * ZFSet))
 (monoF : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (F X Y) (F X' Y'))
 (monoG : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (G X Y) (G X' Y'))
 (belowF : forall X Y, nested_le (F X Y) (stratified_main_operator X Y))
 (belowG : forall X Y, nested_le (G X Y) (stratified_container_operator X Y)) :
 exS (I -> ZFSet) (fun Main => exS (J -> ZFSet) (fun Container =>
 (forall i, Main i ∈ 𝕍 (main_level i)) ∧
 (forall i, Container i ∈ 𝕍 (container_level i)) ∧
 (forall i x, x ∈ Main i ↔ nested_main F G (i,x)) ∧
 (forall i x, x ∈ Container i ↔ nested_container G
   (fun ix => ix.2 ∈ Main ix.1) (i,x)))).
Proof.
 pose (BI := stratified_main_bound).
 pose (BJ := stratified_container_bound).
 assert (bounded : nested_le (mutual_operator F G (N.nested_bound BI BJ)) (N.nested_bound BI BJ)).
 { intros [[i x]|[i x]] hx.
   - apply (stratified_mutual_bound (inl (i,x))). exact (belowF _ _ _ hx).
   - apply (stratified_mutual_bound (inr (i,x))). exact (belowG _ _ _ hx). }
 pose (Main := N.nested_set F G BI). pose (Container := N.specialized_set F G BJ).
 assert (main : forall i x, x ∈ Main i ↔ nested_main F G (i,x)).
 { intros i x. exact (N.in_nested_set F G monoF monoG BI BJ bounded i x). }
 assert (container : forall i x, x ∈ Container i ↔ specialized_container F G (i,x)).
 { intros i x. exact (N.in_specialized_set F G monoF monoG BI BJ bounded i x). }
 exists Main, Container. split; [intro i; apply N.nested_set_small, stratified_main_bound_small|].
 split; [intro i; apply N.specialized_set_small, stratified_container_bound_small|]. split; [exact main|].
 intros i x. split; intro hx.
 - apply container in hx. refine (nested_container_mono G monoG _ _ _ _ hx).
   intros [j y] hy. exact (sndS (main j y) hy).
 - apply container. refine (nested_container_mono G monoG _ _ _ _ hx).
   intros [j y] hy. exact (fstS (main j y) hy).
Qed.
Theorem stratified_nested_set_model :
 exS (I -> ZFSet) (fun Main => exS (J -> ZFSet) (fun Container =>
 (forall i, Main i ∈ 𝕍 (main_level i)) ∧
 (forall i, Container i ∈ 𝕍 (container_level i)) ∧
 (forall i x, x ∈ Main i ↔ nested_main stratified_main_operator stratified_container_operator (i,x)) ∧
 (forall i x, x ∈ Container i ↔ nested_container stratified_container_operator
   (fun ix => ix.2 ∈ Main ix.1) (i,x)))).
Proof.
 pose (BI := stratified_main_bound).
 pose (BJ := stratified_container_bound).
 pose (F := stratified_main_operator). pose (G := stratified_container_operator).
 pose (Main := N.nested_set F G BI). pose (Container := N.specialized_set F G BJ).
 assert (main : forall i x, x ∈ Main i ↔ nested_main F G (i,x)).
 { intros i x. exact (N.in_nested_set F G stratified_main_mono stratified_container_mono BI BJ stratified_mutual_bound i x). }
 assert (container : forall i x, x ∈ Container i ↔ specialized_container F G (i,x)).
 { intros i x. exact (N.in_specialized_set F G stratified_main_mono stratified_container_mono BI BJ stratified_mutual_bound i x). }
 exists Main, Container. split; [intro i; apply N.nested_set_small, stratified_main_bound_small|].
 split; [intro i; apply N.specialized_set_small, stratified_container_bound_small|]. split; [exact main|].
 intros i x. split; intro hx.
 - apply container in hx. refine (nested_container_mono G stratified_container_mono _ _ _ _ hx).
   intros [j y] hy. exact (sndS (main j y) hy).
 - apply container. refine (nested_container_mono G stratified_container_mono _ _ _ _ hx).
   intros [j y] hy. exact (fstS (main j y) hy).
Qed.
(** The universe cutoff affects only the bound proof. Any realizations of
    these source equations agree pointwise, without function extensionality. *)
Theorem stratified_nested_model_unique (Main Main' : I -> ZFSet) (Container Container' : J -> ZFSet) :
 (forall i x, x ∈ Main i ↔ nested_main stratified_main_operator stratified_container_operator (i,x)) ->
 (forall i x, x ∈ Main' i ↔ nested_main stratified_main_operator stratified_container_operator (i,x)) ->
 (forall i x, x ∈ Container i ↔ nested_container stratified_container_operator (fun ix => ix.2 ∈ Main ix.1) (i,x)) ->
 (forall i x, x ∈ Container' i ↔ nested_container stratified_container_operator (fun ix => ix.2 ∈ Main' ix.1) (i,x)) ->
 (forall i, Main i ≡ Main' i) ∧ (forall i, Container i ≡ Container' i).
Proof.
 intros main main' container container'. split.
 - intro i. apply ZFext; intros x hx.
   + exact (sndS (main' i x) (fstS (main i x) hx)).
   + exact (sndS (main i x) (fstS (main' i x) hx)).
 - intro i. apply ZFext; intros x hx.
   + apply container in hx. apply container'.
     refine (nested_container_mono _ stratified_container_mono _ _ _ _ hx).
     intros [j y] hy. exact (sndS (main' j y) (fstS (main j y) hy)).
   + apply container' in hx. apply container.
     refine (nested_container_mono _ stratified_container_mono _ _ _ _ hx).
     intros [j y] hy. exact (sndS (main j y) (fstS (main' j y) hy)).
Qed.
End Stratified.
End ModelNestedConstrainedStratified.
