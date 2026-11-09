(* Distributed under the terms of the MIT license. *)
(** Captured nonrecursive parameters become indices of a specialized container
    (Lamiaux et al., Section 3.1). Each recursive container call keeps the same
    capture. Fixed [E] excludes inductive-inductive index dependencies.
    This is a semantic specialization theorem, not PCUIC context translation. *)
From Stdlib Require Import List.
From MetaRocq.SetModel Require Import SetLogic NestedFixedPoint.
Set Default Goal Selector "!".

Lemma nested_lfp_compare {I} (F G : nested_pred I -> nested_pred I)
 (mono : nested_mono G) (incl : forall P, nested_le (F P) (G P)) :
 nested_le (nested_lfp F) (nested_lfp G).
Proof.
 apply nested_lfp_least. intros i h. apply nested_lfp_closed; [exact mono|exact (incl _ i h)].
Qed.

Section Captures.
Context {I E J : Set}
 (G : nested_pred I -> E -> nested_pred J -> nested_pred J)
 (Gmono : forall X X' e Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (G X e Y) (G X' e Y')).
Definition captured_operator X (Y : nested_pred (E * J)) (ej : E * J) : SProp :=
 G X (fst ej) (fun j => Y (fst ej,j)) (snd ej).
Definition captured_local X (ej : E * J) := nested_lfp (G X (fst ej)) (snd ej).
Lemma captured_operator_mono X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (captured_operator X Y) (captured_operator X' Y').
Proof. intros inclX inclY [e j]. apply Gmono; [exact inclX|intros k hk; exact (inclY (e,k) hk)]. Qed.

(** Computing every capture's container simultaneously does not mix fibres. *)
Theorem captured_lfp_slice X e j :
 nested_lfp (G X e) j ↔ nested_lfp (captured_operator X) (e,j).
Proof.
 split.
 - intros h P closed. apply (h (fun j => P (e,j))). intros k hk. exact (closed (e,k) hk).
 - intro h. refine (nested_lfp_least _ (captured_local X) _ (e,j) h).
   intros [e' k] hk. refine (nested_lfp_closed (G X e') _ k hk).
   intros Y Y' incl. apply Gmono; [intros i hi; exact hi|exact incl].
Qed.
Lemma captured_local_mono : nested_mono captured_local.
Proof.
 intros X X' incl [e j]. apply nested_lfp_compare.
 - intros Y Y' le. apply Gmono; [intros i hi; exact hi|exact le].
 - intro Y. apply Gmono; [exact incl|intros k hk; exact hk].
Qed.

(** Substitution/renaming of a capture may be noninjective; fibre locality is
    sufficient. This is the semantic equation needed for captured arguments. *)
Theorem captured_lfp_reindex {E' : Set} (rho : E' -> E) X e j :
 nested_lfp (fun Y ej => G X (rho (fst ej)) (fun k => Y (fst ej,k)) (snd ej)) (e,j) ↔
 nested_lfp (captured_operator X) (rho e,j).
Proof.
 split; intro h.
 - apply captured_lfp_slice.
   refine (nested_lfp_least _ (fun ej => nested_lfp (G X (rho (fst ej))) (snd ej)) _ (e,j) h).
   intros [e' k] hk. refine (nested_lfp_closed (G X (rho e')) _ k hk).
   intros Y Y' le. apply Gmono; [intros i hi; exact hi|exact le].
 - apply captured_lfp_slice in h. intros P closed.
   apply (h (fun k => P (e,k))). intros k hk. exact (closed (e,k) hk).
Qed.

Context (F : nested_pred I -> nested_pred (E * J) -> nested_pred I)
 (Fmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (F X Y) (F X' Y')).
Definition captured_source_operator X := F X (captured_local X).
Definition captured_source := nested_lfp captured_source_operator.
Lemma captured_source_operator_mono : nested_mono captured_source_operator.
Proof. intros X X' incl. apply Fmono; [exact incl|exact (captured_local_mono _ _ incl)]. Qed.
Lemma captured_source_global i :
 captured_source i ↔ nested_main F captured_operator i.
Proof.
 split.
 - apply nested_lfp_compare; [exact (nested_operator_mono F captured_operator Fmono captured_operator_mono)|].
   intro X. apply Fmono; [intros k hk; exact hk|]. intros [e j] hj. apply captured_lfp_slice, hj.
 - apply nested_lfp_compare; [exact captured_source_operator_mono|].
   intro X. apply Fmono; [intros k hk; exact hk|]. intros [e j] hj. apply captured_lfp_slice in hj. exact hj.
Qed.
Theorem captured_source_mutual i : captured_source i ↔ mutual_main F captured_operator i.
Proof.
 split; intro h.
 - apply (fstS (nested_mutual_main F captured_operator Fmono captured_operator_mono i)).
   exact (fstS (captured_source_global i) h).
 - apply (sndS (captured_source_global i)).
   exact (sndS (nested_mutual_main F captured_operator Fmono captured_operator_mono i) h).
Qed.
Theorem captured_container_mutual e j :
 nested_lfp (G captured_source e) j ↔ mutual_container F captured_operator (e,j).
Proof.
 split; intro h.
 - apply (fstS (nested_mutual_container F captured_operator Fmono captured_operator_mono (e,j))).
   apply captured_lfp_slice in h.
   refine (nested_container_mono captured_operator captured_operator_mono _ _ _ (e,j) h).
   intros i hi. exact (fstS (captured_source_global i) hi).
 - apply (sndS (nested_mutual_container F captured_operator Fmono captured_operator_mono (e,j))) in h.
   apply captured_lfp_slice.
   refine (nested_container_mono captured_operator captured_operator_mono _ _ _ (e,j) h).
   intros i hi. exact (sndS (captured_source_global i) hi).
Qed.
End Captures.

(** Regression: a field [All (fun a => R (a,return_type)) args] must retain
    [return_type]. Its specialization gives exactly the original All predicate. *)
Section AllCapture.
Context {A E : Set}.
Definition captured_all_step (R : nested_pred (A * E)) e (L : nested_pred (list A)) xs : SProp :=
 match xs with nil => TrueS | cons a tail => R (a,e) ∧ L tail end.
Lemma captured_all_step_mono R R' e L L' : nested_le R R' -> nested_le L L' ->
 nested_le (captured_all_step R e L) (captured_all_step R' e L').
Proof.
 intros inclR inclL [|a tail] h; [exact ttS|]. split; [apply inclR; exact (fstS h)|apply inclL; exact (sndS h)].
Qed.
Fixpoint captured_all (R : nested_pred (A * E)) e xs : SProp :=
 match xs with nil => TrueS | cons a tail => R (a,e) ∧ captured_all R e tail end.
Lemma captured_all_lfp R e xs : nested_lfp (captured_all_step R e) xs ↔ captured_all R e xs.
Proof.
 split.
 - apply nested_lfp_least. intros [|a tail] h; exact h.
 - induction xs as [|a tail ih]; intro h; apply nested_lfp_closed.
   + intros L L' le. apply captured_all_step_mono; [intros i hi; exact hi|exact le].
   + exact ttS.
   + intros L L' le. apply captured_all_step_mono; [intros i hi; exact hi|exact le].
   + split; [exact (fstS h)|exact (ih (sndS h))].
Qed.
Theorem captured_all_specialization R e xs :
 nested_lfp (captured_operator captured_all_step R) (e,xs) ↔ captured_all R e xs.
Proof.
 split; intro h.
 - apply captured_all_lfp. exact (sndS (captured_lfp_slice captured_all_step captured_all_step_mono R e xs) h).
 - apply (fstS (captured_lfp_slice captured_all_step captured_all_step_mono R e xs)).
   apply captured_all_lfp. exact h.
Qed.
Theorem captured_all_singleton R e a :
 nested_lfp (captured_operator captured_all_step R) (e,cons a nil) ↔ R (a,e).
Proof.
 split; intro h.
 - exact (fstS (fstS (captured_all_specialization R e (cons a nil)) h)).
 - apply (sndS (captured_all_specialization R e (cons a nil))). split; [exact h|exact ttS].
Qed.
End AllCapture.
