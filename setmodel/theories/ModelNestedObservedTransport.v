(* Distributed under the terms of the MIT license. *)
(** Transport an observed mutual model back to source families. Bounds are
    supplied only for observed fibres, never for raw captured contexts. The
    observation equation is a source-operator obligation, not a typing premise
    for generated declarations. *)
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint
 NestedObservationMutual ModelNested.
Module ModelNestedObservedTransport (Import Z : IZFU).
Include ModelNested.ModelNested Z.
Import L.
Set Default Goal Selector "!".
Section Transport.
Context {I S O : Set} (observe : S -> O).
Definition observed_value (sx : S * ZFSet) := (observe (fst sx),snd sx).
Context
 (F : nested_pred (I * ZFSet) -> nested_pred (S * ZFSet) -> nested_pred (I * ZFSet))
 (G : nested_pred (I * ZFSet) -> nested_pred (S * ZFSet) -> nested_pred (S * ZFSet))
 (H : nested_pred (I * ZFSet) -> nested_pred (O * ZFSet) -> nested_pred (O * ZFSet))
 (Fmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (F X Y) (F X' Y'))
 (Gmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (G X Y) (G X' Y'))
 (Hmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (H X Y) (H X' Y'))
 (commute : forall X Y s, G X (observation_pull observed_value Y) s ↔ H X Y (observed_value s)).
Let target := observed_main_step observed_value F.
Let target_mono := observed_main_step_mono observed_value F Fmono.
Context (BI : I -> ZFSet) (BO : O -> ZFSet)
 (bound : nested_le (mutual_operator target H (nested_bound BI BO)) (nested_bound BI BO)).
Definition observed_source_main := nested_set target H BI.
Definition observed_source_copy s := specialized_set target H BO (observe s).
Lemma observed_source_main_values i x :
 x ∈ observed_source_main i ↔ nested_main F G (i,x).
Proof.
 split; intro present.
 - apply (sndS (observation_main observed_value F G H Fmono Gmono Hmono commute (i,x))).
   exact (fstS (in_nested_set target H target_mono Hmono BI BO bound i x) present).
 - apply (sndS (in_nested_set target H target_mono Hmono BI BO bound i x)).
   exact (fstS (observation_main observed_value F G H Fmono Gmono Hmono commute (i,x)) present).
Qed.
Lemma observed_source_copy_values s x :
 x ∈ observed_source_copy s ↔ specialized_container F G (s,x).
Proof.
 pose proof (observation_source_container_mutual observed_value F G H Fmono Gmono Hmono commute (s,x)) as source.
 pose proof (nested_mutual_container target H target_mono Hmono (observe s,x)) as mutual.
 pose proof (in_specialized_set target H target_mono Hmono BI BO bound (observe s) x) as member.
 split; intro present.
 - exact (sndS source (fstS mutual (fstS member present))).
 - exact (sndS member (sndS mutual (fstS source present))).
Qed.
Lemma observed_source_main_small n i : BI i ∈ 𝕍 n -> observed_source_main i ∈ 𝕍 n.
Proof. apply nested_set_small. Qed.
Lemma observed_source_copy_small n s : BO (observe s) ∈ 𝕍 n -> observed_source_copy s ∈ 𝕍 n.
Proof. apply specialized_set_small. Qed.
Lemma observed_source_main_mutual i x :
 x ∈ observed_source_main i ↔ mutual_main F G (i,x).
Proof.
 split; intro h.
 - exact (fstS (nested_mutual_main F G Fmono Gmono _) (fstS (observed_source_main_values i x) h)).
 - exact (sndS (observed_source_main_values i x) (sndS (nested_mutual_main F G Fmono Gmono _) h)).
Qed.
Lemma observed_source_copy_mutual s x :
 x ∈ observed_source_copy s ↔ mutual_container F G (s,x).
Proof.
 split; intro h.
 - exact (fstS (nested_mutual_container F G Fmono Gmono _) (fstS (observed_source_copy_values s x) h)).
 - exact (sndS (observed_source_copy_values s x) (sndS (nested_mutual_container F G Fmono Gmono _) h)).
Qed.
Lemma observed_source_main_equation i x :
 x ∈ observed_source_main i ↔
 F (fun ix => snd ix ∈ observed_source_main (fst ix))
   (fun sx => snd sx ∈ observed_source_copy (fst sx)) (i,x).
Proof.
 split; intro h.
 - pose proof (nested_lfp_unfold _ (mutual_operator_mono F G Fmono Gmono) (inl (i,x))
     (fstS (observed_source_main_mutual i x) h)) as step.
   refine (Fmono _ _ _ _ _ _ (i,x) step).
   + intros [j y] hy. exact (sndS (observed_source_main_mutual j y) hy).
   + intros [s y] hy. exact (sndS (observed_source_copy_mutual s y) hy).
 - apply (sndS (observed_source_main_mutual i x)).
   apply (nested_lfp_closed _ (mutual_operator_mono F G Fmono Gmono) (inl (i,x))).
   refine (Fmono _ _ _ _ _ _ (i,x) h).
   + intros [j y] hy. exact (fstS (observed_source_main_mutual j y) hy).
   + intros [s y] hy. exact (fstS (observed_source_copy_mutual s y) hy).
Qed.
Lemma observed_source_copy_equation s x :
 x ∈ observed_source_copy s ↔
 G (fun ix => snd ix ∈ observed_source_main (fst ix))
   (fun sx => snd sx ∈ observed_source_copy (fst sx)) (s,x).
Proof.
 split; intro h.
 - pose proof (nested_lfp_unfold _ (mutual_operator_mono F G Fmono Gmono) (inr (s,x))
     (fstS (observed_source_copy_mutual s x) h)) as step.
   refine (Gmono _ _ _ _ _ _ (s,x) step).
   + intros [j y] hy. exact (sndS (observed_source_main_mutual j y) hy).
   + intros [r y] hy. exact (sndS (observed_source_copy_mutual r y) hy).
 - apply (sndS (observed_source_copy_mutual s x)).
   apply (nested_lfp_closed _ (mutual_operator_mono F G Fmono Gmono) (inr (s,x))).
   refine (Gmono _ _ _ _ _ _ (s,x) h).
   + intros [j y] hy. exact (fstS (observed_source_main_mutual j y) hy).
   + intros [r y] hy. exact (fstS (observed_source_copy_mutual r y) hy).
Qed.
Theorem observed_source_induction (Q : nested_pred (I * ZFSet)) (R : nested_pred (S * ZFSet)) :
 nested_le (F Q R) Q -> nested_le (G Q R) R ->
 (forall i x, x ∈ observed_source_main i -> Q (i,x)) ∧
 (forall s x, x ∈ observed_source_copy s -> R (s,x)).
Proof.
 intros main_step copy_step.
 destruct (nested_mutual_induction F G Fmono Gmono Q R main_step copy_step) as [main_ind copy_ind].
 split; intros i x h.
 - exact (main_ind _ (fstS (observed_source_main_values i x) h)).
 - exact (copy_ind _ (fstS (observed_source_copy_values i x) h)).
Qed.
(** Multiple captures may have the same observation, with no chosen inverse. *)
Lemma observed_source_copy_ext s t : observe s ≡ observe t -> observed_source_copy s ≡ observed_source_copy t.
Proof. exact (fequal (specialized_set target H BO)). Qed.
End Transport.
End ModelNestedObservedTransport.
