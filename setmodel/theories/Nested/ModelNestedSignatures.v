(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory MetaRocq.SetModel.Nested.NestedFixedPoint.
Require MetaRocq.SetModel.Nested.NestedFixedPoint MetaRocq.SetModel.Nested.ModelNested.
Require Stdlib.ssr.ssreflect MetaRocq.SetModel.Nested.NestedFixedPoint.

(* ---- run 212: merged from ModelNestedObservedTransport.v ---- *)
Module ModelNestedObservedTransport.
(** Transport an observed mutual model back to source families. Bounds are
    supplied only for observed fibres, never for raw captured contexts. The
    observation equation is a source-operator obligation, not a typing premise
    for generated declarations. *)
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory MetaRocq.SetModel.Nested.NestedFixedPoint MetaRocq.SetModel.Nested.NestedFixedPoint.NestedObservationMutual MetaRocq.SetModel.Nested.ModelNested.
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
End ModelNestedObservedTransport.

(* ---- run 212: merged from ModelNestedGuardedTransport.v ---- *)
Module ModelNestedGuardedTransport.
(** Indexed source families are subsets of shared observed fibres. Keeping
    their result guards costs no universe level and requires no small domain
    of source indices. *)
Import Stdlib.ssr.ssreflect.
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory MetaRocq.SetModel.Nested.NestedFixedPoint MetaRocq.SetModel.Nested.NestedFixedPoint.NestedGuardedObservation ModelNestedSignatures.ModelNestedObservedTransport.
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
End ModelNestedGuardedTransport.

(* ---- run 212: host file ModelNestedSignatures.v ---- *)
(** Bounds for indexed source families, derived from reachable observed
    signatures. Source result constraints remain attached to shared fibres;
    no universe bound is required for raw capture indices. *)
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint ModelNestedConstrainedStratified.
Import MetaRocq.SetModel.Nested.NestedFixedPoint.NestedGuardedObservation.
Import ModelNestedSignatures.ModelNestedGuardedTransport.
Module ModelNestedGuardedSignature (Import Z : IZFU).
Include ModelNestedConstrainedStratified.ModelNestedConstrainedStratified Z.
Module T := ModelNestedGuardedTransport.ModelNestedGuardedTransport Z.
Import L.
Set Default Goal Selector "!".
Section Signature.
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
Context {I S O : Set} (observe : S -> O) (guard : nested_pred (S * ZFSet))
 (main_code : I -> ZFSet) (container_code : O -> ZFSet)
 (main_level : I -> nat) (container_level : O -> nat)
 (main_valid : forall i, Valid (main_level i) (main_code i))
 (container_valid : forall o, Valid (container_level o) (container_code o)).
Let BI := stratified_main_bound C P NR Dom child mkv Valid Admissible main_code main_level.
Let BO := stratified_container_bound C P NR Dom child mkv Valid Admissible container_code container_level.
Let main_signature := stratified_main_operator C P NR Dom child mkv Admissible main_code container_code.
Let copy_signature := stratified_container_operator C P NR Dom child mkv Admissible main_code container_code.
Context
 (F : nested_pred (I * ZFSet) -> nested_pred (S * ZFSet) -> nested_pred (I * ZFSet))
 (G : nested_pred (I * ZFSet) -> nested_pred (S * ZFSet) -> nested_pred (S * ZFSet))
 (H : nested_pred (I * ZFSet) -> nested_pred (O * ZFSet) -> nested_pred (O * ZFSet))
 (Fmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (F X Y) (F X' Y'))
 (Gmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (G X Y) (G X' Y'))
 (Hmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (H X Y) (H X' Y'))
 (commute : forall X Y s, G X (guarded_observation_pull (T.observed_value observe) guard Y) s ↔
   guard s ∧ H X Y (T.observed_value observe s))
 (main_below : forall X Y, nested_le (F X (guarded_observation_pull (T.observed_value observe) guard Y)) (main_signature X Y))
 (copy_below : forall X Y, nested_le (H X Y) (copy_signature X Y)).
Let target := guarded_observed_main (T.observed_value observe) guard F.
Lemma guarded_signature_bound : nested_le
 (mutual_operator target H (N.nested_bound BI BO)) (N.nested_bound BI BO).
Proof.
 intros [[i x]|[o x]] step.
 - apply (stratified_mutual_bound C P NR Dom child mkv Valid Admissible child_valid value_small
     main_code container_code main_level container_level main_valid container_valid (inl (i,x))).
   exact (main_below _ _ _ step).
 - apply (stratified_mutual_bound C P NR Dom child mkv Valid Admissible child_valid value_small
     main_code container_code main_level container_level main_valid container_valid (inr (o,x))).
   exact (copy_below _ _ _ step).
Qed.
Theorem guarded_signature_source_model :
 exS (I -> ZFSet) (fun Main => exS (S -> ZFSet) (fun Copy =>
 (forall i, Main i ∈ 𝕍 (main_level i)) ∧
 (forall s, Copy s ∈ 𝕍 (container_level (observe s))) ∧
 (forall i x, x ∈ Main i ↔ nested_main F G (i,x)) ∧
 (forall s x, x ∈ Copy s ↔ nested_container G (fun ix => snd ix ∈ Main (fst ix)) (s,x)) ∧
 (forall s x, x ∈ Copy s -> guard (s,x)))).
Proof.
 pose (Main := T.guarded_source_main observe guard F H BI).
 pose (Copy := T.guarded_source_copy observe guard F H BO).
 assert (main : forall i x, x ∈ Main i ↔ nested_main F G (i,x)).
 { exact (T.guarded_source_main_values observe guard F G H Fmono Gmono Hmono commute BI BO guarded_signature_bound). }
 assert (copy : forall s x, x ∈ Copy s ↔ specialized_container F G (s,x)).
 { exact (T.guarded_source_copy_values observe guard F G H Fmono Gmono Hmono commute BI BO guarded_signature_bound). }
 exists Main, Copy. split.
 - intro i. apply T.guarded_source_main_small.
   exact (stratified_main_bound_small C P NR Dom child mkv Valid Admissible child_valid NR_small Dom_small
     value_ext value_small value_inj main_code main_level main_valid i).
 - split.
   + intro s. apply T.guarded_source_copy_small.
     exact (stratified_container_bound_small C P NR Dom child mkv Valid Admissible child_valid NR_small Dom_small
       value_ext value_small value_inj container_code container_level container_valid (observe s)).
   + split; [exact main|]. split; [|exact (T.guarded_source_copy_constraint observe guard F H BO)].
     intros s x. split; intro hx.
     * refine (nested_container_mono G Gmono _ _ _ _ (fstS (copy s x) hx)).
       intros [i y] hy. exact (sndS (main i y) hy).
     * apply (sndS (copy s x)). refine (nested_container_mono G Gmono _ _ _ _ hx).
       intros [i y] hy. exact (fstS (main i y) hy).
Qed.
End Signature.
End ModelNestedGuardedSignature.

(* ---- run 211: merged from ModelNestedObservedSignature.v ---- *)
(** Derive source bounds from a reachable observed signature. Raw capture
    indices need no bound, encoding, inverse, or pruned-context typing. *)
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint ModelNestedStratified.
Import MetaRocq.SetModel.Nested.NestedFixedPoint.NestedObservationMutual.
Import ModelNestedSignatures.ModelNestedObservedTransport.
Module ModelNestedObservedSignature (Import Z : IZFU).
Include ModelNestedStratified.ModelNestedStratified Z.
Module T := ModelNestedObservedTransport.ModelNestedObservedTransport Z.
Import L.
Set Default Goal Selector "!".
Section Signature.
Context (C P : nat) (NR : ZFSet -> nat -> ZFSet)
 (Dom : ZFSet -> nat -> nat -> ZFSet -> ZFSet)
 (child : ZFSet -> nat -> nat -> ZFSet -> ZFSet -> ZFSet)
 (mkv : ZFSet -> nat -> ZFSet -> (nat -> ZFSet -> ZFSet) -> ZFSet)
 (Valid : nat -> ZFSet -> SProp).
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
   nr ∈ NR i c -> nr' ∈ NR i c' ->
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ∈ 𝕍 n) ->
   (forall p d, p < P -> d ∈ Dom i c' p nr' -> h' p d ∈ 𝕍 n) ->
   mkv i c nr h ≡ mkv i c' nr' h' -> c ≡ c' ∧ nr ≡ nr' ∧
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ≡ h' p d)).
Context {I S O : Set} (observe : S -> O)
 (main_code : I -> ZFSet) (container_code : O -> ZFSet)
 (main_level : I -> nat) (container_level : O -> nat)
 (main_valid : forall i, Valid (main_level i) (main_code i))
 (container_valid : forall o, Valid (container_level o) (container_code o)).
Let BI := stratified_main_bound C P NR Dom child mkv Valid main_code main_level.
Let BO := stratified_container_bound C P NR Dom child mkv Valid container_code container_level.
Let main_signature := stratified_main_operator C P NR Dom child mkv main_code container_code.
Let copy_signature := stratified_container_operator C P NR Dom child mkv main_code container_code.
Context
 (F : nested_pred (I * ZFSet) -> nested_pred (S * ZFSet) -> nested_pred (I * ZFSet))
 (G : nested_pred (I * ZFSet) -> nested_pred (S * ZFSet) -> nested_pred (S * ZFSet))
 (H : nested_pred (I * ZFSet) -> nested_pred (O * ZFSet) -> nested_pred (O * ZFSet))
 (Fmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (F X Y) (F X' Y'))
 (Gmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (G X Y) (G X' Y'))
 (Hmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (H X Y) (H X' Y'))
 (commute : forall X Y s, G X (observation_pull (T.observed_value observe) Y) s ↔
   H X Y (T.observed_value observe s))
 (main_below : forall X Y, nested_le (F X (observation_pull (T.observed_value observe) Y)) (main_signature X Y))
 (copy_below : forall X Y, nested_le (H X Y) (copy_signature X Y)).
Let target := observed_main_step (T.observed_value observe) F.
Lemma observed_signature_bound : nested_le
 (mutual_operator target H (N.nested_bound BI BO)) (N.nested_bound BI BO).
Proof.
 intros [[i x]|[o x]] step.
 - apply (stratified_mutual_bound C P NR Dom child mkv Valid child_valid value_small
     main_code container_code main_level container_level main_valid container_valid (inl (i,x))).
   exact (main_below _ _ _ step).
 - apply (stratified_mutual_bound C P NR Dom child mkv Valid child_valid value_small
     main_code container_code main_level container_level main_valid container_valid (inr (o,x))).
   exact (copy_below _ _ _ step).
Qed.
Theorem observed_signature_source_model :
 exS (I -> ZFSet) (fun Main => exS (S -> ZFSet) (fun Copy =>
 (forall i, Main i ∈ 𝕍 (main_level i)) ∧
 (forall s, Copy s ∈ 𝕍 (container_level (observe s))) ∧
 (forall i x, x ∈ Main i ↔ nested_main F G (i,x)) ∧
 (forall s x, x ∈ Copy s ↔ nested_container G (fun ix => snd ix ∈ Main (fst ix)) (s,x)) ∧
 (forall s t, observe s ≡ observe t -> Copy s ≡ Copy t))).
Proof.
 pose (Main := T.observed_source_main observe F H BI).
 pose (Copy := T.observed_source_copy observe F H BO).
 assert (main : forall i x, x ∈ Main i ↔ nested_main F G (i,x)).
 { exact (T.observed_source_main_values observe F G H Fmono Gmono Hmono commute BI BO observed_signature_bound). }
 assert (copy : forall s x, x ∈ Copy s ↔ specialized_container F G (s,x)).
 { exact (T.observed_source_copy_values observe F G H Fmono Gmono Hmono commute BI BO observed_signature_bound). }
 exists Main, Copy. split.
 - intro i. apply T.observed_source_main_small.
   exact (stratified_main_bound_small C P NR Dom child mkv Valid child_valid NR_small Dom_small
     value_ext value_small value_inj main_code main_level main_valid i).
 - split.
   + intro s. apply T.observed_source_copy_small.
     exact (stratified_container_bound_small C P NR Dom child mkv Valid child_valid NR_small Dom_small
       value_ext value_small value_inj container_code container_level container_valid (observe s)).
   + split; [exact main|]. split; [|exact (T.observed_source_copy_ext observe F H BO)].
     intros s x. split; intro hx.
     * refine (nested_container_mono G Gmono _ _ _ _ (fstS (copy s x) hx)).
       intros [i y] hy. exact (sndS (main i y) hy).
     * apply (sndS (copy s x)). refine (nested_container_mono G Gmono _ _ _ _ hx).
       intros [i y] hy. exact (fstS (main i y) hy).
Qed.
End Signature.
End ModelNestedObservedSignature.
