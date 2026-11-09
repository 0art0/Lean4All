(* Distributed under the terms of the MIT license. *)
(** Semantic justification of specializing a nesting container into a mutual
    component (Lamiaux et al., DOI 10.1145/3808322, Section 3.1).
    This is the least-fixed-point calculation, not a syntax translation.
    Indices may include captured nonrecursive variables and container indices.
    All reasoning uses the model's SProp-valued logic. *)
From MetaRocq.SetModel Require Import SetLogic.
Set Default Goal Selector "!".

Definition nested_pred (I : Set) := I -> SProp.
Definition nested_le {I} (P Q : nested_pred I) : SProp := forall i, P i -> Q i.
Definition nested_mono {I J} (F : nested_pred I -> nested_pred J) : SProp :=
  forall P Q, nested_le P Q -> nested_le (F P) (F Q).
Definition nested_lfp {I} (F : nested_pred I -> nested_pred I) : nested_pred I :=
  fun i => forall P, nested_le (F P) P -> P i.

Lemma nested_lfp_least {I} (F : nested_pred I -> nested_pred I) P :
  nested_le (F P) P -> nested_le (nested_lfp F) P.
Proof. intros closed i h. exact (h P closed). Qed.
Lemma nested_lfp_closed {I} (F : nested_pred I -> nested_pred I) :
  nested_mono F -> nested_le (F (nested_lfp F)) (nested_lfp F).
Proof.
  intros mono i h P closed. apply closed.
  exact (mono _ _ (nested_lfp_least F P closed) i h).
Qed.
Lemma nested_lfp_unfold {I} (F : nested_pred I -> nested_pred I) :
  nested_mono F -> nested_le (nested_lfp F) (F (nested_lfp F)).
Proof. intro mono. apply nested_lfp_least. apply mono, nested_lfp_closed, mono. Qed.
Lemma nested_lfp_ind {I} (F : nested_pred I -> nested_pred I) (mono : nested_mono F) P :
  nested_le (F (fun i => nested_lfp F i ∧ P i)) P -> nested_le (nested_lfp F) P.
Proof.
  intros step i h. refine (sndS (h (fun i => nested_lfp F i ∧ P i) _)).
  intros j hj. split; [|exact (step j hj)]. apply nested_lfp_closed; [exact mono|].
  refine (mono _ _ _ j hj). intros k hk. exact (fstS hk).
Qed.

Section Specialization.
Context {I J : Set}
  (F : nested_pred I -> nested_pred J -> nested_pred I)
  (G : nested_pred I -> nested_pred J -> nested_pred J).
Context (Fmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' ->
  nested_le (F X Y) (F X' Y'))
  (Gmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' ->
  nested_le (G X Y) (G X' Y')).

Definition nested_container X := nested_lfp (G X).
Lemma nested_container_mono : nested_mono nested_container.
Proof.
  intros X X' incl. apply nested_lfp_least. intros j h.
  apply nested_lfp_closed.
  - intros Y Y' le. apply Gmono; [intros i hi; exact hi|exact le].
  - exact (Gmono _ _ _ _ incl (fun _ h => h) j h).
Qed.
Definition nested_operator X := F X (nested_container X).
Lemma nested_operator_mono : nested_mono nested_operator.
Proof. intros X X' le. apply Fmono; [exact le|exact (nested_container_mono _ _ le)]. Qed.
Definition nested_main := nested_lfp nested_operator.
Definition specialized_container := nested_container nested_main.

Definition mutual_operator (R : nested_pred (I + J)) : nested_pred (I + J) :=
  fun ij => match ij with
  | inl i => F (fun i => R (inl i)) (fun j => R (inr j)) i
  | inr j => G (fun i => R (inl i)) (fun j => R (inr j)) j
  end.
Lemma mutual_operator_mono : nested_mono mutual_operator.
Proof.
  intros R R' le [i|j]; cbn.
  - apply Fmono; [intros k; apply le|intros k; apply le].
  - apply Gmono; [intros k; apply le|intros k; apply le].
Qed.
Definition mutual_carrier := nested_lfp mutual_operator.
Definition mutual_main i := mutual_carrier (inl i).
Definition mutual_container j := mutual_carrier (inr j).
Definition specialized_pair (ij : I + J) :=
  match ij with inl i => nested_main i | inr j => specialized_container j end.

Lemma specialized_pair_closed : nested_le (mutual_operator specialized_pair) specialized_pair.
Proof.
  intros [i|j]; cbn.
  - exact (nested_lfp_closed nested_operator nested_operator_mono i).
  - refine (nested_lfp_closed (G nested_main) _ j). intros Y Y' le. apply Gmono; [intros k h; exact h|exact le].
Qed.
Lemma mutual_to_specialized : nested_le mutual_carrier specialized_pair.
Proof. apply nested_lfp_least, specialized_pair_closed. Qed.
Lemma container_at_mutual : nested_le (nested_container mutual_main) mutual_container.
Proof.
  apply nested_lfp_least. intros j h.
  exact (nested_lfp_closed mutual_operator mutual_operator_mono (inr j) h).
Qed.
(** Appendix E direction: specialize at the completed mutual main family.
    This proof never evaluates a pre-existing nested-container interpretation
    at arbitrary main candidates. *)
Theorem mutual_container_at_completed_main j :
 nested_container mutual_main j ↔ mutual_container j.
Proof.
 split; [exact (container_at_mutual j)|].
 intro member.
 refine (nested_lfp_least mutual_operator
   (fun ij => match ij with inl i => mutual_main i | inr j => nested_container mutual_main j end) _ (inr j) member).
 intros [i|k] step; cbn in *.
 - apply (nested_lfp_closed mutual_operator mutual_operator_mono (inl i)).
   exact (Fmono _ _ _ _ (fun _ h => h) container_at_mutual i step).
 - apply (nested_lfp_closed (G mutual_main)); [|exact step].
   intros Y Y' included. apply Gmono; [intros i h; exact h|exact included].
Qed.

Lemma nested_to_mutual : nested_le nested_main mutual_main.
Proof.
  apply nested_lfp_least. intros i h.
  apply (nested_lfp_closed mutual_operator mutual_operator_mono (inl i)).
  exact (Fmono _ _ _ _ (fun _ h => h) container_at_mutual i h).
Qed.
Lemma specialized_to_mutual : nested_le specialized_container mutual_container.
Proof.
  intros j h. apply container_at_mutual.
  exact (nested_container_mono _ _ nested_to_mutual j h).
Qed.
Theorem nested_mutual_main i : nested_main i ↔ mutual_main i.
Proof. split; [exact (nested_to_mutual i)|exact (mutual_to_specialized (inl i))]. Qed.
Theorem nested_mutual_container j : specialized_container j ↔ mutual_container j.
Proof. split; [exact (specialized_to_mutual j)|exact (mutual_to_specialized (inr j))]. Qed.

(** Induction on the elaborated mutual definition proves properties of both
    the original nested type and its existing container at that type. *)
Theorem nested_mutual_induction (P : nested_pred I) (Q : nested_pred J) :
  nested_le (F P Q) P -> nested_le (G P Q) Q ->
  nested_le nested_main P ∧ nested_le specialized_container Q.
Proof.
  intros closedF closedG.
  assert (elim : nested_le mutual_carrier
    (fun ij => match ij with inl i => P i | inr j => Q j end)).
  { apply nested_lfp_least. intros [i|j]; cbn; [apply closedF|apply closedG]. }
  split.
  - intros i h. apply (elim (inl i)), nested_to_mutual, h.
  - intros j h. apply (elim (inr j)), specialized_to_mutual, h.
Qed.
End Specialization.
