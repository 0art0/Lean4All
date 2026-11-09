(* Distributed under the terms of the MIT license. *)
(** Indexed source families are subsets of shared observed fibres. Keeping
    their result guards costs no universe level and requires no small domain
    of source indices. *)
From Stdlib Require Import ssreflect.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint
 NestedGuardedObservation ModelNestedObservedTransport.
Module ModelNestedGuardedTransport (Import Z : IZFU).
Include ModelNestedObservedTransport.ModelNestedObservedTransport Z.
Import L.
Set Default Goal Selector "!".
Section Transport.
Context {I S O : Set} (observe : S -> O) (guard : nested_pred (S * ZFSet))
 (F : nested_pred (I * ZFSet) -> nested_pred (S * ZFSet) -> nested_pred (I * ZFSet))
 (G : nested_pred (I * ZFSet) -> nested_pred (S * ZFSet) -> nested_pred (S * ZFSet))
 (H : nested_pred (I * ZFSet) -> nested_pred (O * ZFSet) -> nested_pred (O * ZFSet))
 (Fmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (F X Y) (F X' Y'))
 (Gmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (G X Y) (G X' Y'))
 (Hmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (H X Y) (H X' Y'))
 (commute : forall X Y s, G X (guarded_observation_pull (observed_value observe) guard Y) s ↔
   guard s ∧ H X Y (observed_value observe s)).
Let target := guarded_observed_main (observed_value observe) guard F.
Let target_mono := guarded_observed_main_mono (observed_value observe) guard F Fmono.
Context (BI : I -> ZFSet) (BO : O -> ZFSet)
 (bound : nested_le (mutual_operator target H (nested_bound BI BO)) (nested_bound BI BO)).
Definition guarded_source_main := nested_set target H BI.
Definition guarded_source_copy s := ZFcomp (specialized_set target H BO (observe s)) (fun x => guard (s,x)).
Lemma guarded_source_main_values i x : x ∈ guarded_source_main i ↔ nested_main F G (i,x).
Proof.
 pose proof (in_nested_set target H target_mono Hmono BI BO bound i x) as member.
 pose proof (guarded_observation_main (observed_value observe) guard F G H Fmono Gmono Hmono commute (i,x)) as same.
 split; intro h; [exact (sndS same (fstS member h))|exact (sndS member (fstS same h))].
Qed.
Lemma guarded_source_copy_values s x : x ∈ guarded_source_copy s ↔ specialized_container F G (s,x).
Proof.
 pose proof (guarded_observation_source_container_mutual (observed_value observe) guard F G H
   Fmono Gmono Hmono commute (s,x)) as source.
 pose proof (nested_mutual_container target H target_mono Hmono (observe s,x)) as mutual.
 pose proof (in_specialized_set target H target_mono Hmono BI BO bound (observe s) x) as member.
 split.
 - intro h. apply ZFincomp in h as [inside valid]. apply (sndS source). split; [exact valid|].
   exact (fstS mutual (fstS member inside)).
 - intro h. destruct (fstS source h) as [valid inside]. apply ZFincomp. split; [|exact valid].
   exact (sndS member (sndS mutual inside)).
Qed.
Lemma guarded_source_main_small n i : BI i ∈ 𝕍 n -> guarded_source_main i ∈ 𝕍 n.
Proof. apply nested_set_small. Qed.
Lemma guarded_source_copy_small n s : BO (observe s) ∈ 𝕍 n -> guarded_source_copy s ∈ 𝕍 n.
Proof. intro small. apply setComp_sorting. apply specialized_set_small. exact small. Qed.
Lemma guarded_source_main_mutual i x :
 x ∈ guarded_source_main i ↔ mutual_main F G (i,x).
Proof.
 split; intro h.
 - exact (fstS (nested_mutual_main F G Fmono Gmono _) (fstS (guarded_source_main_values i x) h)).
 - exact (sndS (guarded_source_main_values i x) (sndS (nested_mutual_main F G Fmono Gmono _) h)).
Qed.
Lemma guarded_source_copy_mutual s x :
 x ∈ guarded_source_copy s ↔ mutual_container F G (s,x).
Proof.
 split; intro h.
 - exact (fstS (nested_mutual_container F G Fmono Gmono _) (fstS (guarded_source_copy_values s x) h)).
 - exact (sndS (guarded_source_copy_values s x) (sndS (nested_mutual_container F G Fmono Gmono _) h)).
Qed.
Lemma guarded_source_main_equation i x :
 x ∈ guarded_source_main i ↔
 F (fun ix => snd ix ∈ guarded_source_main (fst ix))
   (fun sx => snd sx ∈ guarded_source_copy (fst sx)) (i,x).
Proof.
 split; intro h.
 - pose proof (nested_lfp_unfold _ (mutual_operator_mono F G Fmono Gmono) (inl (i,x))
     (fstS (guarded_source_main_mutual i x) h)) as step.
   refine (Fmono _ _ _ _ _ _ (i,x) step).
   + intros [j y] hy. exact (sndS (guarded_source_main_mutual j y) hy).
   + intros [s y] hy. exact (sndS (guarded_source_copy_mutual s y) hy).
 - apply (sndS (guarded_source_main_mutual i x)).
   apply (nested_lfp_closed _ (mutual_operator_mono F G Fmono Gmono) (inl (i,x))).
   refine (Fmono _ _ _ _ _ _ (i,x) h).
   + intros [j y] hy. exact (fstS (guarded_source_main_mutual j y) hy).
   + intros [s y] hy. exact (fstS (guarded_source_copy_mutual s y) hy).
Qed.
Lemma guarded_source_copy_equation s x :
 x ∈ guarded_source_copy s ↔
 G (fun ix => snd ix ∈ guarded_source_main (fst ix))
   (fun sx => snd sx ∈ guarded_source_copy (fst sx)) (s,x).
Proof.
 split; intro h.
 - pose proof (nested_lfp_unfold _ (mutual_operator_mono F G Fmono Gmono) (inr (s,x))
     (fstS (guarded_source_copy_mutual s x) h)) as step.
   refine (Gmono _ _ _ _ _ _ (s,x) step).
   + intros [j y] hy. exact (sndS (guarded_source_main_mutual j y) hy).
   + intros [r y] hy. exact (sndS (guarded_source_copy_mutual r y) hy).
 - apply (sndS (guarded_source_copy_mutual s x)).
   apply (nested_lfp_closed _ (mutual_operator_mono F G Fmono Gmono) (inr (s,x))).
   refine (Gmono _ _ _ _ _ _ (s,x) h).
   + intros [j y] hy. exact (fstS (guarded_source_main_mutual j y) hy).
   + intros [r y] hy. exact (fstS (guarded_source_copy_mutual r y) hy).
Qed.
Theorem guarded_source_induction (Q : nested_pred (I * ZFSet)) (R : nested_pred (S * ZFSet)) :
 nested_le (F Q R) Q -> nested_le (G Q R) R ->
 (forall i x, x ∈ guarded_source_main i -> Q (i,x)) ∧
 (forall s x, x ∈ guarded_source_copy s -> R (s,x)).
Proof.
 intros main_step copy_step.
 destruct (nested_mutual_induction F G Fmono Gmono Q R main_step copy_step) as [main_ind copy_ind].
 split; intros i x h.
 - exact (main_ind _ (fstS (guarded_source_main_values i x) h)).
 - exact (copy_ind _ (fstS (guarded_source_copy_values i x) h)).
Qed.
Lemma guarded_source_copy_constraint s x : x ∈ guarded_source_copy s -> guard (s,x).
Proof. intro member. apply ZFincomp in member. exact (sndS member). Qed.
(** Equality of observations alone does not identify differently indexed
    source families: their guards must also agree on the shared fibre. *)
Lemma guarded_source_copy_ext s t : observe s ≡ observe t ->
 (forall x, x ∈ specialized_set target H BO (observe s) -> guard (s,x) ↔ guard (t,x)) ->
 guarded_source_copy s ≡ guarded_source_copy t.
Proof.
 intros same guards. have fibre := fequal (specialized_set target H BO) same.
 apply ZFext; intros x member; apply ZFincomp in member as [inside valid]; apply ZFincomp.
 - split; [exact (transpS (fun a => x ∈ a) fibre inside)|exact (fstS (guards x inside) valid)].
 - have original := transpS (fun a => x ∈ a) (sym fibre) inside.
   split; [exact original|exact (sndS (guards x original) valid)].
Qed.
End Transport.
End ModelNestedGuardedTransport.
