(* Distributed under the terms of the MIT license. *)
(** A recursive main family with a captured record containing a recursive
    payload. Copies are indexed by the record's observed type, not the record.
    All bounds are derived here; original constructor encodings are retained.
    This is the coupled semantic calculation for the projection example, not
    a general compiler or an extension of [only_supported]. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint ModelNestedRose ModelNestedFibres.
Import MetaRocq.SetModel.Nested.NestedFixedPoint.NestedObservationMutual MetaRocq.SetModel.Nested.Pipeline.ModelNestedFibres.ModelNestedObservedFamily.
Module ModelNestedObservedCapture (Import Z : IZFU).
Include ModelNestedRose.ModelNestedRose Z.
Module O := ModelNestedObservedFamily.ModelNestedObservedFamily Z.
Import L.
Set Default Goal Selector "!".
Definition capture_code c := dnth 0 (psnd c).
Definition capture_record A t := ⟨tag 0;enc [A;t]⟩.
Definition capture_family a := ⟨tag 0;enc [a]⟩.
Definition capture_outer c f := ⟨tag 0;enc [c;f]⟩.
Definition capture_node c f := ⟨tag 1;enc [capture_outer c f]⟩.
Definition capture_leaf := ⟨tag 0;enc []⟩.
Definition capture_observe (s : ZFSet * ZFSet) := (capture_code s.1,s.2).
Lemma capture_code_record A t : capture_code (capture_record A t) ≡ A.
Proof.
 unfold capture_code, capture_record. refine (trans (fequal (dnth 0) (psnd_pair _ _)) _).
 apply pfst_pair.
Qed.
Definition capture_source_step n (_ : nested_pred ZFSet) (_ : nested_pred (ZFSet * ZFSet))
 (s : ZFSet * ZFSet) : SProp :=
 capture_code s.1 ∈ 𝕍 n ∧ (∃ a ∈ capture_code s.1, s.2 ≡ capture_family a).
Definition capture_observed_step n (_ : nested_pred ZFSet) (_ : nested_pred (ZFSet * ZFSet))
 (s : ZFSet * ZFSet) : SProp := s.1 ∈ 𝕍 n ∧ (∃ a ∈ s.1, s.2 ≡ capture_family a).
Definition capture_main_step n (X : nested_pred ZFSet) (Y : nested_pred (ZFSet * ZFSet)) z : SProp :=
 z ≡ capture_leaf ∨ (∃ A ∈ 𝕍 n, exS ZFSet (fun t => X t ∧ exS ZFSet (fun f =>
 Y (capture_record A t,f) ∧ z ≡ capture_node (capture_record A t) f))).
Lemma capture_source_mono n X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (capture_source_step n X Y) (capture_source_step n X' Y').
Proof. intros _ _ s h. exact h. Qed.
Lemma capture_observed_mono n X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (capture_observed_step n X Y) (capture_observed_step n X' Y').
Proof. intros _ _ s h. exact h. Qed.
Lemma capture_main_mono n X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (capture_main_step n X Y) (capture_main_step n X' Y').
Proof.
 intros xx yy z [leaf|[A[small[t[ht[f[hf value]]]]]]]; [now left|].
 right. exists A. split; [exact small|]. exists t. split; [exact (xx _ ht)|].
 exists f. split; [exact (yy _ hf)|exact value].
Qed.
Lemma capture_observation_equation n X Y s :
 capture_source_step n X (observation_pull capture_observe Y) s ↔
 capture_observed_step n X Y (capture_observe s).
Proof. split; intro h; exact h. Qed.
Definition capture_target_step n := observed_main_step capture_observe (capture_main_step n).
Definition capture_source n := nested_main (capture_main_step n) (capture_source_step n).
Definition capture_mutual n := mutual_main (capture_target_step n) (capture_observed_step n).
Definition capture_mutual_copy n := mutual_container (capture_target_step n) (capture_observed_step n).
Theorem capture_source_mutual n t : capture_source n t ↔ capture_mutual n t.
Proof.
 exact (observation_source_mutual capture_observe (capture_main_step n) (capture_source_step n)
 (capture_observed_step n) (capture_main_mono n) (capture_source_mono n)
 (capture_observed_mono n) (capture_observation_equation n) t).
Qed.
Theorem capture_container_mutual n c x :
 specialized_container (capture_main_step n) (capture_source_step n) (c,x) ↔
 capture_mutual_copy n (capture_code c,x).
Proof.
 exact (observation_source_container_mutual capture_observe (capture_main_step n) (capture_source_step n)
 (capture_observed_step n) (capture_main_mono n) (capture_source_mono n)
 (capture_observed_mono n) (capture_observation_equation n) (c,x)).
Qed.
Lemma capture_container_values n X c x :
 nested_container (capture_source_step n) X (c,x) ↔
 capture_code c ∈ 𝕍 n ∧ (∃ a ∈ capture_code c, x ≡ capture_family a).
Proof.
 split; intro h.
 - exact (nested_lfp_unfold (capture_source_step n X) (fun P Q le s hs => hs) (c,x) h).
 - exact (nested_lfp_closed (capture_source_step n X) (fun P Q le s hs => hs) (c,x) h).
Qed.
Theorem capture_container_realization n X c x :
 nested_container (capture_source_step n) X (c,x) ↔ x ∈ O.observed_family n (capture_code c).
Proof.
 split; intro h.
 - apply (sndS (O.observed_family_values _ _ _)). exact (fstS (capture_container_values _ _ _ _) h).
 - apply (sndS (capture_container_values _ _ _ _)). exact (fstS (O.observed_family_values _ _ _) h).
Qed.

(** The recursive family is bounded one universe above the observed types.
    Each auxiliary fibre retains the smaller observed universe. *)
Lemma capture_mutual_bound n H (labels : 𝕍 n ⊂ H)
 (zero : tag 0 ∈ H) (one : tag 1 ∈ H)
 (pair : forall a b, a ∈ H -> b ∈ H -> ⟨a;b⟩ ∈ H) :
 nested_le (mutual_operator (capture_target_step n) (capture_observed_step n)
   (fun ix => match ix with inl x => x ∈ H | inr ax => ax.2 ∈ H end))
 (fun ix => match ix with inl x => x ∈ H | inr ax => ax.2 ∈ H end).
Proof.
 intros [x|[A x]] step.
 - destruct step as[leaf|[A[small[t[ht[f[hf value]]]]]]].
   + refine (transpS (fun x => x ∈ H) (sym leaf) _). apply pair; exact zero.
   + refine (transpS (fun x => x ∈ H) (sym value) _).
     unfold capture_node, capture_outer, capture_record. cbn [enc].
     apply pair; [exact one|]. apply pair; [|exact zero].
     apply pair; [exact zero|]. apply pair; [|apply pair; [exact hf|exact zero]].
     apply pair; [exact zero|]. apply pair; [exact (labels _ small)|]. apply pair; assumption.
 - destruct step as[small[a[ha value]]].
   refine (transpS (fun x => x ∈ H) (sym value) _).
   apply pair; [exact zero|]. apply pair; [|exact zero].
   apply labels. exact (ZFuniv_trans _ _ _ ha small).
Qed.
Theorem capture_set_model n : exS ZFSet (fun Trees =>
 Trees ∈ 𝕍 (S n) ∧
 (forall t, t ∈ Trees ↔ capture_source n t) ∧
 (forall t, t ∈ Trees ↔ capture_mutual n t) ∧
 (forall c x, specialized_container (capture_main_step n) (capture_source_step n) (c,x) ↔
   x ∈ O.observed_family n (capture_code c)) ∧
 (forall A, A ∈ 𝕍 n -> O.observed_family n A ∈ 𝕍 n)).
Proof.
 destruct (rose_code_bound (S n) (𝕍 n) (ZFuniv_hierarchy n)) as[H[small[labels[zero[one pair]]]]].
 pose proof (nested_lfp_least _ _ (capture_mutual_bound n H labels zero one pair)) as bounded.
 exists (ZFcomp H (capture_source n)). split; [exact (setComp_sorting _ small)|].
 assert (member : forall t, t ∈ ZFcomp H (capture_source n) ↔ capture_source n t).
 { intro t. split; intro h.
   - exact (sndS (fstS (ZFincomp _ _ _) h)).
   - apply ZFincomp. split; [|exact h].
     exact (bounded (inl t) (fstS (capture_source_mutual n t) h)). }
 split; [exact member|]. split.
 - intro t. split; intro h.
   + exact (fstS (capture_source_mutual n t) (fstS (member t) h)).
   + exact (sndS (member t) (sndS (capture_source_mutual n t) h)).
 - split; [intros c x; apply capture_container_realization|exact (O.observed_family_small n)].
Qed.
Definition capture_payload c := dnth 1 (psnd c).
Lemma capture_payload_record A t : capture_payload (capture_record A t) ≡ t.
Proof.
 unfold capture_payload, capture_record.
 refine (trans (fequal (dnth 1) (psnd_pair _ _)) _).
 apply dnth_enc. repeat constructor.
Qed.
Theorem capture_source_induction n (P : ZFSet -> SProp)
 (leaf : P capture_leaf)
 (node : forall A t f, A ∈ 𝕍 n -> capture_source n t -> P t ->
    f ∈ O.observed_family n A -> P (capture_node (capture_record A t) f)) :
 forall x, capture_source n x -> P x.
Proof.
 apply (nested_lfp_ind _ (nested_operator_mono _ _ (capture_main_mono n) (capture_source_mono n))).
 intros x [value|[A[small[t[[ht pt][f[hf value]]]]]]].
 - exact (transpS P (sym value) leaf).
 - refine (transpS P (sym value) (node A t f small ht pt _)).
   pose proof (fstS (capture_container_realization n _ (capture_record A t) f) hf) as present.
   exact (transpS (fun A => f ∈ O.observed_family n A) (capture_code_record A t) present).
Qed.
End ModelNestedObservedCapture.
