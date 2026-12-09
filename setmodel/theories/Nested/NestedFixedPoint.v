(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.SetModel.SetLogic Stdlib.ssr.ssreflect.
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

(* ---- run 212: merged from NestedFixedPointLocality.v ---- *)
Module NestedFixedPointLocality.
(** Restrict an existing least fixed point to indices whose constructors
    only use children in that same region. This is the semantic obligation
    furnished by uniform recursive parameters when slicing a container. *)
Import MetaRocq.SetModel.SetLogic.
Set Default Goal Selector "!".
Section Locality.
Context {I : Set} (F : nested_pred I -> nested_pred I) (mono : nested_mono F)
 (region : I -> SProp).
Definition restrict_candidate (P : nested_pred I) : nested_pred I :=
 fun i => region i ∧ P i.
Definition restricted_operator (P : nested_pred I) : nested_pred I :=
 fun i => region i ∧ F P i.
Lemma restricted_operator_mono : nested_mono restricted_operator.
Proof. intros P Q le i [inside step]. split; [exact inside|exact (mono P Q le i step)]. Qed.
Lemma restricted_lfp_forward : nested_le (nested_lfp restricted_operator) (nested_lfp F).
Proof.
 apply nested_lfp_least. intros i [_ step]. exact (nested_lfp_closed F mono i step).
Qed.
Lemma restricted_lfp_region : nested_le (nested_lfp restricted_operator) region.
Proof. apply nested_lfp_least. intros i [inside _]. exact inside. Qed.
Context (local : forall P i, region i -> F P i -> F (restrict_candidate P) i).
Lemma restricted_lfp_backward : nested_le (nested_lfp F)
 (fun i => region i -> nested_lfp restricted_operator i).
Proof.
 apply nested_lfp_least. intros i step inside.
 apply (nested_lfp_closed restricted_operator restricted_operator_mono).
 split; [exact inside|].
 refine (mono _ _ _ i (local _ i inside step)).
 intros j [valid prove]. exact (prove valid).
Qed.
Theorem restricted_lfp_exact i :
 nested_lfp restricted_operator i ↔ region i ∧ nested_lfp F i.
Proof.
 split; intro member.
 - split; [exact (restricted_lfp_region i member)|exact (restricted_lfp_forward i member)].
 - destruct member as [inside member]. exact (restricted_lfp_backward i member inside).
Qed.
End Locality.

(** For typed semantic comparisons, locality need only hold below the
    already modeled family. All recursive candidates supplied to the
    sliced operator are intersected with that family. *)
Section BoundedLocality.
Context {I : Set} (F : nested_pred I -> nested_pred I) (mono : nested_mono F)
 (region : I -> SProp).
Let L := nested_lfp F.
Definition bounded_restricted_operator (P : nested_pred I) : nested_pred I :=
 fun i => region i ∧ F (fun j => L j ∧ P j) i.
Lemma bounded_restricted_operator_mono : nested_mono bounded_restricted_operator.
Proof.
 intros P Q le i [inside step]. split; [exact inside|].
 refine (mono _ _ _ i step). intros j [old hp]. split; [exact old|exact (le j hp)].
Qed.
Lemma bounded_restricted_lfp_forward : nested_le (nested_lfp bounded_restricted_operator) L.
Proof.
 apply nested_lfp_least. intros i [_ step]. apply (nested_lfp_closed F mono).
 refine (mono _ _ _ i step). intros j [old _]. exact old.
Qed.
Lemma bounded_restricted_lfp_region : nested_le (nested_lfp bounded_restricted_operator) region.
Proof. apply nested_lfp_least. intros i [inside _]. exact inside. Qed.
Context (local : forall P, nested_le P L -> forall i, region i ->
 F P i -> F (fun j => region j ∧ P j) i).
Lemma bounded_restricted_lfp_backward : nested_le L
 (fun i => region i -> nested_lfp bounded_restricted_operator i).
Proof.
 assert (least : nested_le L (fun i => L i ∧ (region i -> nested_lfp bounded_restricted_operator i))).
 { apply nested_lfp_least. intros i step. split.
   - apply (nested_lfp_closed F mono). refine (mono _ _ _ i step). intros j [old _]. exact old.
   - intro inside. apply (nested_lfp_closed bounded_restricted_operator bounded_restricted_operator_mono).
     split; [exact inside|].
     refine (mono _ _ _ i (local _ (fun j h => fstS h) i inside step)).
     intros j [valid [old prove]]. split; [exact old|exact (prove valid)]. }
 intros i member. exact (sndS (least i member)).
Qed.
Theorem bounded_restricted_lfp_exact i :
 nested_lfp bounded_restricted_operator i ↔ region i ∧ L i.
Proof.
 split; intro member.
 - split; [exact (bounded_restricted_lfp_region i member)|exact (bounded_restricted_lfp_forward i member)].
 - destruct member as [inside member]. exact (bounded_restricted_lfp_backward i member inside).
Qed.
End BoundedLocality.
End NestedFixedPointLocality.

(* ---- run 212: merged from NestedFixedPointTransport.v ---- *)
Module NestedFixedPointTransport.
(** Pointwise operator correspondence transports the nested fixed points.
    No equality of predicate functions or extensionality axiom is needed. *)
Import MetaRocq.SetModel.SetLogic.
Set Default Goal Selector "!".

Lemma nested_lfp_correspondence {I : Set}
 (F G : nested_pred I -> nested_pred I)
 (same : forall P i, F P i ↔ G P i) i :
 nested_lfp F i ↔ nested_lfp G i.
Proof.
 split; intros h P closed; apply h; intros j hj; apply closed.
 - exact (fstS (same P j) hj).
 - exact (sndS (same P j) hj).
Qed.

Section NestedCorrespondence.
Context {I J : Set}
 (F F' : nested_pred I -> nested_pred J -> nested_pred I)
 (G G' : nested_pred I -> nested_pred J -> nested_pred J)
 (sameF : forall X Y i, F X Y i ↔ F' X Y i)
 (sameG : forall X Y j, G X Y j ↔ G' X Y j)
 (monoF' : forall X X' Y Y', nested_le X X' -> nested_le Y Y' ->
   nested_le (F' X Y) (F' X' Y')).

Lemma nested_container_correspondence X j :
 nested_container G X j ↔ nested_container G' X j.
Proof. apply nested_lfp_correspondence. exact (sameG X). Qed.

Lemma nested_operator_correspondence X i :
 nested_operator F G X i ↔ nested_operator F' G' X i.
Proof.
 split; intro h.
 - apply (monoF' X X (nested_container G X) (nested_container G' X));
     [intros k hk; exact hk|intros j hj; exact (fstS (nested_container_correspondence X j) hj)|].
   exact (fstS (sameF _ _ _) h).
 - apply (sndS (sameF _ _ _)).
   apply (monoF' X X (nested_container G' X) (nested_container G X));
     [intros k hk; exact hk|intros j hj; exact (sndS (nested_container_correspondence X j) hj)|exact h].
Qed.

Theorem nested_main_correspondence i :
 nested_main F G i ↔ nested_main F' G' i.
Proof. apply nested_lfp_correspondence. exact nested_operator_correspondence. Qed.

(** A set model can use its existing membership predicates unchanged. The
    container equation is transported at those actual main values. *)
Theorem nested_realization_correspondence (Main : nested_pred I) (Container : nested_pred J) :
 (forall i, Main i ↔ nested_main F' G' i) ->
 (forall j, Container j ↔ nested_container G' Main j) ->
 (forall i, Main i ↔ nested_main F G i) ∧
 (forall j, Container j ↔ nested_container G Main j).
Proof.
 intros main container. split.
 - intro i. split; intro h.
   + exact (sndS (nested_main_correspondence i) (fstS (main i) h)).
   + exact (sndS (main i) (fstS (nested_main_correspondence i) h)).
 - intro j. split; intro h.
   + exact (sndS (nested_container_correspondence Main j) (fstS (container j) h)).
   + exact (sndS (container j) (fstS (nested_container_correspondence Main j) h)).
Qed.

Theorem specialized_container_correspondence
 (monoG' : forall X X' Y Y', nested_le X X' -> nested_le Y Y' ->
   nested_le (G' X Y) (G' X' Y')) j :
 specialized_container F G j ↔ specialized_container F' G' j.
Proof.
 split; intro h.
 - apply (nested_container_mono G' monoG' (nested_main F G) (nested_main F' G'));
     [intros i hi; exact (fstS (nested_main_correspondence i) hi)|].
   exact (fstS (nested_container_correspondence _ j) h).
 - apply (sndS (nested_container_correspondence _ j)).
   apply (nested_container_mono G' monoG' (nested_main F' G') (nested_main F G));
     [intros i hi; exact (sndS (nested_main_correspondence i) hi)|exact h].
Qed.
End NestedCorrespondence.
End NestedFixedPointTransport.

(* ---- run 212: merged from NestedObservationMutual.v ---- *)
Module NestedObservationMutual.
(** Replace source capture indices by their observations before mutualization.
    Observations need not be injective or surjective. The operator equation is
    the obligation to derive from source constructors; this module does not
    assume typing of a generated PCUIC block or context strengthening. *)
Import MetaRocq.SetModel.SetLogic.
Set Default Goal Selector "!".

Section Reindex.
Context {I J : Set} (observe : I -> J).
Definition observation_pull (Q : nested_pred J) : nested_pred I := fun i => Q (observe i).
Definition observation_all (P : nested_pred I) : nested_pred J :=
 fun j => forall i, observe i ≡ j -> P i.
Lemma observation_all_counit P : nested_le (observation_pull (observation_all P)) P.
Proof. intros i h. exact (h i (eqS_refl _)). Qed.

Context (F : nested_pred I -> nested_pred I) (G : nested_pred J -> nested_pred J)
 (Fmono : nested_mono F) (Gmono : nested_mono G)
 (commute : forall Q i, F (observation_pull Q) i ↔ G Q (observe i)).

Lemma observation_lfp_forward : nested_le (nested_lfp F) (observation_pull (nested_lfp G)).
Proof.
 apply nested_lfp_least. intros i h.
 apply (nested_lfp_closed G Gmono).
 exact (fstS (commute _ i) h).
Qed.
Lemma observation_lfp_backward : nested_le (observation_pull (nested_lfp G)) (nested_lfp F).
Proof.
 intros i h P closed. refine ((h (observation_all P) _) i (eqS_refl _)).
 intros j step k same.
 assert (at_k : G (observation_all P) (observe k)).
 { exact (transpS (G (observation_all P)) (sym same) step). }
 apply closed. apply (Fmono _ _ (observation_all_counit P)).
 exact (sndS (commute _ k) at_k).
Qed.
Theorem observation_lfp i : nested_lfp F i ↔ nested_lfp G (observe i).
Proof. split; [exact (observation_lfp_forward i)|exact (observation_lfp_backward i)]. Qed.
End Reindex.

Lemma observation_operator_lfp {I : Set}
 (F G : nested_pred I -> nested_pred I)
 (Fmono : nested_mono F) (Gmono : nested_mono G)
 (same : forall P i, F P i ↔ G P i) i : nested_lfp F i ↔ nested_lfp G i.
Proof. exact (observation_lfp (fun i => i) F G Fmono Gmono same i). Qed.

Section Mutual.
Context {I S O : Set} (observe : S -> O)
 (F : nested_pred I -> nested_pred S -> nested_pred I)
 (G : nested_pred I -> nested_pred S -> nested_pred S)
 (H : nested_pred I -> nested_pred O -> nested_pred O)
 (Fmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (F X Y) (F X' Y'))
 (Gmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (G X Y) (G X' Y'))
 (Hmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (H X Y) (H X' Y'))
 (commute : forall X Y s, G X (observation_pull observe Y) s ↔ H X Y (observe s)).
Definition observed_main_step X Y := F X (observation_pull observe Y).
Lemma observed_main_step_mono X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (observed_main_step X Y) (observed_main_step X' Y').
Proof. intros xx yy. apply Fmono; [exact xx|intros s; apply yy]. Qed.
Lemma observation_container X s : nested_container G X s ↔ nested_container H X (observe s).
Proof.
 apply observation_lfp; [intros Y Y' yy; apply Gmono|intros Y Y' yy; apply Hmono|exact (commute X)];
 try exact yy; intros i h; exact h.
Qed.
Lemma observation_main_operator X i :
 nested_operator F G X i ↔ nested_operator observed_main_step H X i.
Proof.
 split; intro h.
 - refine (Fmono _ _ _ _ (fun _ h => h) _ i h).
   intros s hs. exact (fstS (observation_container X s) hs).
 - refine (Fmono _ _ _ _ (fun _ h => h) _ i h).
   intros s hs. exact (sndS (observation_container X s) hs).
Qed.
Lemma observation_main i : nested_main F G i ↔ nested_main observed_main_step H i.
Proof.
 apply observation_operator_lfp; [exact (nested_operator_mono F G Fmono Gmono)|
 exact (nested_operator_mono observed_main_step H observed_main_step_mono Hmono)|
 exact observation_main_operator].
Qed.
Theorem observation_source_mutual i : nested_main F G i ↔ mutual_main observed_main_step H i.
Proof.
 split; intro h.
 - apply (fstS (nested_mutual_main _ _ observed_main_step_mono Hmono i)).
   exact (fstS (observation_main i) h).
 - apply (sndS (observation_main i)).
   exact (sndS (nested_mutual_main _ _ observed_main_step_mono Hmono i) h).
Qed.
Theorem observation_source_container_mutual s :
 specialized_container F G s ↔ mutual_container observed_main_step H (observe s).
Proof.
 split; intro h.
 - apply (fstS (nested_mutual_container _ _ observed_main_step_mono Hmono (observe s))).
   apply (nested_container_mono H Hmono _ _ (fun i hi => fstS (observation_main i) hi)).
   exact (fstS (observation_container (nested_main F G) s) h).
 - apply (sndS (observation_container (nested_main F G) s)).
   apply (nested_container_mono H Hmono _ _ (fun i hi => sndS (observation_main i) hi)).
   exact (sndS (nested_mutual_container _ _ observed_main_step_mono Hmono (observe s)) h).
Qed.
End Mutual.
End NestedObservationMutual.

(* ---- run 212: merged from NestedGuardedObservation.v ---- *)
Module NestedGuardedObservation.
(** Forget administrative indices but preserve source membership constraints.
    Guards depend on the index/value, not on the recursive candidate. This
    permits shared auxiliary fibres for indexed source families without
    identifying their inhabitants. *)
Import Stdlib.ssr.ssreflect.
Import MetaRocq.SetModel.SetLogic NestedFixedPoint.NestedObservationMutual.
Set Default Goal Selector "!".
Section Reindex.
Context {I J : Set} (observe : I -> J) (guard : nested_pred I).
Definition guarded_observation_pull (Q : nested_pred J) : nested_pred I :=
 fun i => guard i ∧ Q (observe i).
Definition guarded_observation_all (P : nested_pred I) : nested_pred J :=
 fun j => forall i, observe i ≡ j -> guard i -> P i.
Lemma guarded_observation_counit P :
 nested_le (guarded_observation_pull (guarded_observation_all P)) P.
Proof. intros i [valid all]. exact (all i (eqS_refl _) valid). Qed.
Context (F : nested_pred I -> nested_pred I) (G : nested_pred J -> nested_pred J)
 (Fmono : nested_mono F) (Gmono : nested_mono G)
 (commute : forall Q i, F (guarded_observation_pull Q) i ↔ guard i ∧ G Q (observe i)).
Lemma guarded_observation_lfp_forward :
 nested_le (nested_lfp F) (guarded_observation_pull (nested_lfp G)).
Proof.
 apply nested_lfp_least. intros i step.
 destruct (fstS (commute _ i) step) as [valid out]. split; [exact valid|].
 exact (nested_lfp_closed G Gmono _ out).
Qed.
Lemma guarded_observation_lfp_backward :
 nested_le (guarded_observation_pull (nested_lfp G)) (nested_lfp F).
Proof.
 intros i [valid h] P closed.
 refine ((h (guarded_observation_all P) _) i (eqS_refl _) valid).
 intros j step k same hk. apply closed.
 apply (Fmono _ _ (guarded_observation_counit P)).
 apply (sndS (commute _ k)). split; [exact hk|].
 exact (transpS (G (guarded_observation_all P)) (sym same) step).
Qed.
Theorem guarded_observation_lfp i : nested_lfp F i ↔ guard i ∧ nested_lfp G (observe i).
Proof. split; [exact (guarded_observation_lfp_forward i)|exact (guarded_observation_lfp_backward i)]. Qed.
End Reindex.
(** Derive commutation from a reconstruction map, rather than assume it. *)
Section Retraction.
Context {I J : Set} (observe : I -> J) (restore : J -> I)
 (guard : nested_pred I) (F : nested_pred I -> nested_pred I)
 (Fmono : nested_mono F)
 (guarded : forall P i, F P i -> guard i)
 (restores : forall i, guard i -> restore (observe i) ≡ i).
Definition guarded_retraction_operator (Q : nested_pred J) : nested_pred J :=
 fun j => F (guarded_observation_pull observe guard Q) (restore j).
Lemma guarded_retraction_mono : nested_mono guarded_retraction_operator.
Proof.
 intros P Q incl j step. refine (Fmono _ _ _ _ step).
 intros i [valid h]. split; [exact valid|exact (incl _ h)].
Qed.
Theorem guarded_retraction_lfp i :
 nested_lfp F i ↔ guard i ∧ nested_lfp guarded_retraction_operator (observe i).
Proof.
 apply (guarded_observation_lfp observe guard F guarded_retraction_operator Fmono guarded_retraction_mono).
 intros Q k. split.
 - intro step. have valid := guarded _ _ step. split; [exact valid|].
   exact (transpS (F (guarded_observation_pull observe guard Q)) (sym (restores k valid)) step).
 - intros [valid step]. exact (transpS (F (guarded_observation_pull observe guard Q)) (restores k valid) step).
Qed.
End Retraction.
Section Mutual.
Context {I S O : Set} (observe : S -> O) (guard : nested_pred S)
 (F : nested_pred I -> nested_pred S -> nested_pred I)
 (G : nested_pred I -> nested_pred S -> nested_pred S)
 (H : nested_pred I -> nested_pred O -> nested_pred O)
 (Fmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (F X Y) (F X' Y'))
 (Gmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (G X Y) (G X' Y'))
 (Hmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (H X Y) (H X' Y'))
 (commute : forall X Y s, G X (guarded_observation_pull observe guard Y) s ↔ guard s ∧ H X Y (observe s)).
Definition guarded_observed_main X Y := F X (guarded_observation_pull observe guard Y).
Lemma guarded_observed_main_mono X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (guarded_observed_main X Y) (guarded_observed_main X' Y').
Proof. intros xx yy. apply Fmono; [exact xx|intros s [valid h]; split; [exact valid|exact (yy _ h)]]. Qed.
Lemma guarded_observation_container X s :
 nested_container G X s ↔ guard s ∧ nested_container H X (observe s).
Proof.
 apply guarded_observation_lfp; [intros Y Y' yy; apply Gmono|intros Y Y' yy; apply Hmono|exact (commute X)];
 try exact yy; intros i h; exact h.
Qed.
Lemma guarded_observation_main_operator X i :
 nested_operator F G X i ↔ nested_operator guarded_observed_main H X i.
Proof.
 split; intro h; refine (Fmono _ _ _ _ (fun _ h => h) _ i h); intros s hs.
 - exact (fstS (guarded_observation_container X s) hs).
 - exact (sndS (guarded_observation_container X s) hs).
Qed.
Lemma guarded_observation_main i : nested_main F G i ↔ nested_main guarded_observed_main H i.
Proof.
 apply observation_operator_lfp; [exact (nested_operator_mono F G Fmono Gmono)|
 exact (nested_operator_mono guarded_observed_main H guarded_observed_main_mono Hmono)|
 exact guarded_observation_main_operator].
Qed.
Theorem guarded_observation_source_mutual i : nested_main F G i ↔ mutual_main guarded_observed_main H i.
Proof.
 split; intro h.
 - exact (fstS (nested_mutual_main _ _ guarded_observed_main_mono Hmono i) (fstS (guarded_observation_main i) h)).
 - exact (sndS (guarded_observation_main i) (sndS (nested_mutual_main _ _ guarded_observed_main_mono Hmono i) h)).
Qed.
Theorem guarded_observation_source_container_mutual s :
 specialized_container F G s ↔ guard s ∧ mutual_container guarded_observed_main H (observe s).
Proof.
 split.
 - intro h. destruct (fstS (guarded_observation_container (nested_main F G) s) h) as [valid inside].
   split; [exact valid|]. apply (fstS (nested_mutual_container _ _ guarded_observed_main_mono Hmono (observe s))).
   refine (nested_container_mono H Hmono _ _ _ _ inside).
   intros i hi. exact (fstS (guarded_observation_main i) hi).
 - intros [valid h]. apply (sndS (guarded_observation_container (nested_main F G) s)). split; [exact valid|].
   refine (nested_container_mono H Hmono _ _ _ _
     (sndS (nested_mutual_container _ _ guarded_observed_main_mono Hmono (observe s)) h)).
   intros i hi. exact (sndS (guarded_observation_main i) hi).
Qed.
End Mutual.
End NestedGuardedObservation.
