(* Distributed under the terms of the MIT license. *)
(** Bounds for indexed source families, derived from reachable observed
    signatures. Source result constraints remain attached to shared fibres;
    no universe bound is required for raw capture indices. *)
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint
 NestedGuardedObservation ModelNestedConstrainedStratified ModelNestedGuardedTransport.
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
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint
 NestedObservationMutual ModelNestedStratified ModelNestedObservedTransport.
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
