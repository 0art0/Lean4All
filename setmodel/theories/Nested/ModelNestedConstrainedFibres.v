(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect MetaRocq.Utils.utils MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory.
(** Least fixed-point families retaining source constructor constraints.
    Injectivity is required only for admissible data/child combinations.
    Families have large administrative indices. Each fibre
    is small in the value universe; the index set and the union of all local
    constructor data need not be. Constructor values are supplied explicitly,
    so erased administrative prefixes need not be reintroduced. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint ModelNestedGuardedPathBound.
Module ModelNestedConstrainedFibres (Import Z : IZFU).
Include ModelNestedGuardedPathBound.ModelNestedGuardedPathBound Z.
Import L.
Set Default Goal Selector "!".
Section Fibres.
Context (C P : nat) (NR : ZFSet -> nat -> ZFSet)
 (Dom : ZFSet -> nat -> nat -> ZFSet -> ZFSet)
 (child : ZFSet -> nat -> nat -> ZFSet -> ZFSet -> ZFSet)
 (mkv : ZFSet -> nat -> ZFSet -> (nat -> ZFSet -> ZFSet) -> ZFSet)
 (Valid : ZFSet -> SProp)
 (Admissible : ZFSet -> nat -> ZFSet -> (nat -> ZFSet -> ZFSet) -> SProp).
Definition nested_fibre_operator (R : nested_pred (ZFSet * ZFSet)) : nested_pred (ZFSet * ZFSet) :=
 fun ix => Valid ix.1 ∧ exS nat (fun c => ltS c C ∧ (∃ nr ∈ NR ix.1 c,
 exS (nat -> ZFSet -> ZFSet) (fun h => Admissible ix.1 c nr h ∧
 (forall p d, p < P -> d ∈ Dom ix.1 c p nr -> R (child ix.1 c p nr d, h p d)) ∧
 ix.2 ≡ mkv ix.1 c nr h))).
Lemma nested_fibre_operator_mono : nested_mono nested_fibre_operator.
Proof.
 intros R S included [i x] [valid [c [hc [nr [hnr [h [admissible [children value]]]]]]]].
 split; [exact valid|]. exists c. split; [exact hc|]. exists nr. split; [exact hnr|].
 exists h. split; [exact admissible|]. split; [intros p d hp hd; exact (included _ (children _ _ hp hd))|exact value].
Qed.
Context (n : nat)
 (child_valid : forall i c p nr d, Valid i -> c < C -> p < P -> nr ∈ NR i c ->
   d ∈ Dom i c p nr -> Valid (child i c p nr d))
 (NR_small : forall i c, Valid i -> c < C -> NR i c ∈ 𝕍 n)
 (Dom_small : forall i c p nr, Valid i -> c < C -> p < P -> nr ∈ NR i c -> Dom i c p nr ∈ 𝕍 n)
 (value_ext : forall i c nr h h', Valid i -> c < C -> nr ∈ NR i c ->
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ∈ 𝕍 n) ->
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ≡ h' p d) -> mkv i c nr h ≡ mkv i c nr h')
 (value_small : forall i c nr h, Valid i -> c < C -> nr ∈ NR i c ->
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ∈ 𝕍 n) -> mkv i c nr h ∈ 𝕍 n)
 (value_inj : forall i c c' nr nr' h h', Valid i -> c < C -> c' < C -> nr ∈ NR i c -> nr' ∈ NR i c' -> Admissible i c nr h -> Admissible i c' nr' h' ->
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ∈ 𝕍 n) ->
   (forall p d, p < P -> d ∈ Dom i c' p nr' -> h' p d ∈ 𝕍 n) ->
   mkv i c nr h ≡ mkv i c' nr' h' -> c ≡ c' ∧ nr ≡ nr' ∧
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ≡ h' p d)).
Lemma nested_fibre_values_small :
 nested_le (nested_lfp nested_fibre_operator) (fun ix => ix.2 ∈ 𝕍 n).
Proof.
 apply nested_lfp_least. intros [i x] [valid [c [hc [nr [hnr [h [admissible [children value]]]]]]]].
 refine (transpS (fun X => X ∈ 𝕍 n) (sym value) _).
 exact (value_small _ _ _ _ valid (ltS_lt _ _ hc) hnr children).
Qed.
Definition nested_fibre_set i := ZFcomp (𝕍 n) (fun x => nested_lfp nested_fibre_operator (i,x)).
Lemma nested_fibre_membership i x : x ∈ nested_fibre_set i ↔ nested_lfp nested_fibre_operator (i,x).
Proof.
 split; [intro present; apply ZFincomp in present; exact (sndS present)|].
 intro present. apply ZFincomp. split; [exact (nested_fibre_values_small _ present)|exact present].
Qed.
Lemma nested_fibre_path_bound root B
 (closed : forall k path c nr h, path ∈ nested_paths C P NR Dom child root k -> c < C ->
   nr ∈ NR (nested_path_index C P child root k path) c ->
   Admissible (nested_path_index C P child root k path) c nr h ->
   (forall p d, p < P -> d ∈ Dom (nested_path_index C P child root k path) c p nr ->
     h p d ∈ B (S k) (nested_path_step path c nr p d)) ->
   mkv (nested_path_index C P child root k path) c nr h ∈ B k path) :
 nested_le (nested_lfp nested_fibre_operator) (fun ix => forall k path,
 path ∈ nested_paths C P NR Dom child root k -> nested_path_index C P child root k path ≡ ix.1 ->
 ix.2 ∈ B k path).
Proof.
 apply nested_lfp_least. intros [i x] [valid [c [hc [nr [hnr [h [admissible [children value]]]]]]]].
 intros k path path_in equal. cbn in equal |- *. destruct equal.
 refine (transpS (fun X => X ∈ B k path) (sym value) _).
 apply closed; [exact path_in|exact (ltS_lt _ _ hc)|exact hnr|exact admissible|].
 intros p d hp hd. apply (children p d hp hd (S k) (nested_path_step path c nr p d)).
 - exact (nested_path_step_in C P NR Dom child root k path c nr p d path_in (ltS_lt _ _ hc) hp hnr hd).
 - exact (nested_path_index_step C P child root k path c nr p d (ltS_lt _ _ hc) hp).
Qed.
Theorem nested_fibre_set_small i : Valid i -> nested_fibre_set i ∈ 𝕍 n.
Proof.
 intro valid. destruct (nested_reachable_bound C P NR Dom child mkv i Admissible Valid valid child_valid n
   NR_small Dom_small value_ext value_small value_inj) as [B [bounded closed]].
 assert (root_in : ∅ ∈ nested_paths C P NR Dom child i 0) by (apply inSetSingl; reflexivity).
 assert (bound : forall x, nested_lfp nested_fibre_operator (i,x) -> x ∈ B 0 ∅).
 { intros x hx. exact (nested_fibre_path_bound i B closed _ hx 0 ∅ root_in ltac:(reflexivity)). }
 assert (equal : nested_fibre_set i ≡ ZFcomp (B 0 ∅) (fun x => nested_lfp nested_fibre_operator (i,x))).
 { apply ZFext; intros x hx.
   - apply nested_fibre_membership in hx. apply ZFincomp. split; [exact (bound _ hx)|exact hx].
   - apply ZFincomp in hx. apply nested_fibre_membership. exact (sndS hx). }
 exact (transpS (fun X => X ∈ 𝕍 n) (sym equal) (setComp_sorting n (bounded 0 ∅))).
Qed.
Theorem nested_fibre_set_equation i x : x ∈ nested_fibre_set i ↔
 nested_fibre_operator (fun ix => ix.2 ∈ nested_fibre_set ix.1) (i,x).
Proof.
 split; intro hx.
 - apply nested_fibre_membership in hx.
   refine (nested_fibre_operator_mono _ _ _ _ (nested_lfp_unfold _ nested_fibre_operator_mono _ hx)).
   intros [j y] hy. apply nested_fibre_membership. exact hy.
 - apply nested_fibre_membership. apply (nested_lfp_closed _ nested_fibre_operator_mono).
   refine (nested_fibre_operator_mono _ _ _ _ hx).
   intros [j y] hy. apply nested_fibre_membership in hy. exact hy.
Qed.
Theorem nested_fibre_set_induction (Q : ZFSet -> ZFSet -> SProp) :
 (forall i x, nested_fibre_operator (fun ix => ix.2 ∈ nested_fibre_set ix.1 ∧ Q ix.1 ix.2) (i,x) -> Q i x) ->
 forall i x, x ∈ nested_fibre_set i -> Q i x.
Proof.
 intros step i x hx. apply nested_fibre_membership in hx.
 refine (nested_lfp_ind _ nested_fibre_operator_mono (fun ix => Q ix.1 ix.2) _ _ hx).
 intros [j y] hy. apply step. refine (nested_fibre_operator_mono _ _ _ _ hy).
 intros [a b] [hb hQ]. split; [apply nested_fibre_membership; exact hb|exact hQ].
Qed.
End Fibres.

(** Restricting the bound construction to an invariant set of indices does
    not restrict the inductive family at those indices. In particular, a
    small copy need not bound an unreachable, larger original family. *)
Section GuardErasure.
Context (C P : nat) (NR : ZFSet -> nat -> ZFSet)
 (Dom : ZFSet -> nat -> nat -> ZFSet -> ZFSet)
 (child : ZFSet -> nat -> nat -> ZFSet -> ZFSet -> ZFSet)
 (mkv : ZFSet -> nat -> ZFSet -> (nat -> ZFSet -> ZFSet) -> ZFSet)
 (Valid : ZFSet -> SProp)
 (Admissible : ZFSet -> nat -> ZFSet -> (nat -> ZFSet -> ZFSet) -> SProp)
 (child_valid : forall i c p nr d, Valid i -> c < C -> p < P -> nr ∈ NR i c ->
   d ∈ Dom i c p nr -> Valid (child i c p nr d)).
Let guarded := nested_fibre_operator C P NR Dom child mkv Valid Admissible.
Let full := nested_fibre_operator C P NR Dom child mkv (fun _ => TrueS) Admissible.
Lemma nested_fibre_forget_guard : nested_le (nested_lfp guarded) (nested_lfp full).
Proof.
 apply nested_lfp_least. intros ix [valid constructors].
 apply (nested_lfp_closed full (nested_fibre_operator_mono C P NR Dom child mkv (fun _ => TrueS) Admissible)).
 split; [exact ttS|exact constructors].
Qed.
Lemma nested_fibre_restore_guard : nested_le (nested_lfp full)
 (fun ix => Valid ix.1 -> nested_lfp guarded ix).
Proof.
 apply nested_lfp_least.
 intros [i x] [_ [c [hc [nr [hnr [h [admissible [children value]]]]]]]] valid.
 apply (nested_lfp_closed guarded (nested_fibre_operator_mono C P NR Dom child mkv Valid Admissible)).
 split; [exact valid|]. exists c. split; [exact hc|]. exists nr. split; [exact hnr|].
 exists h. split; [exact admissible|]. split; [|exact value]. intros p d hp hd. apply (children _ _ hp hd).
 exact (child_valid _ _ _ _ _ valid (ltS_lt _ _ hc) hp hnr hd).
Qed.
Theorem nested_fibre_guard_irrelevant i x : Valid i ->
 nested_lfp guarded (i,x) ↔ nested_lfp full (i,x).
Proof.
 intro valid. split; [exact (nested_fibre_forget_guard _)|].
 intro present. exact (nested_fibre_restore_guard _ present valid).
Qed.
Theorem nested_fibre_source_membership n
 (small : forall i c nr h, Valid i -> c < C -> nr ∈ NR i c ->
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ∈ 𝕍 n) -> mkv i c nr h ∈ 𝕍 n)
 i x : Valid i ->
 x ∈ nested_fibre_set C P NR Dom child mkv Valid Admissible n i ↔ nested_lfp full (i,x).
Proof.
 intro valid. split; intro present.
 - apply (fstS (nested_fibre_guard_irrelevant i x valid)).
   exact (fstS (nested_fibre_membership C P NR Dom child mkv Valid Admissible n small i x) present).
 - apply (sndS (nested_fibre_membership C P NR Dom child mkv Valid Admissible n small i x)).
   exact (sndS (nested_fibre_guard_irrelevant i x valid) present).
Qed.
End GuardErasure.
End ModelNestedConstrainedFibres.

(* ---- run 212: merged from ModelNestedObservationRecovery.v ---- *)
Module ModelNestedObservationRecovery.
(** Observation data may be duplicated from recursive values. Such data need
    not occur as extra fields in the source encoding: a source constraint
    recovers it from the original constructor value. *)
Import Stdlib.ssr.ssreflect.
Import MetaRocq.Utils.utils.
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory.
Module ModelNestedObservationRecovery (Import Z : IZFU).
Include ModelNestedConstrainedFibres.ModelNestedConstrainedFibres Z.
Import L.
Set Default Goal Selector "!".
Section Recovery.
Context (P : nat) (fields : nat -> nat)
 (assemble : ZFSet -> nat -> ZFSet -> (nat -> ZFSet -> ZFSet) -> list ZFSet)
 (observe : ZFSet -> nat -> list ZFSet -> ZFSet)
 (Dom : ZFSet -> nat -> nat -> ZFSet -> ZFSet)
 (lengths : forall i c nr h, #|assemble i c nr h| = fields c).
Definition observation_node i c nr h := ⟨tag c;enc (assemble i c nr h)⟩.
Definition observation_node_constraint i c nr h : SProp :=
 nr ≡ observe i c (dec (fields c) (psnd (observation_node i c nr h))).
Lemma observation_node_decode i c nr h :
 dec (fields c) (psnd (observation_node i c nr h)) ≡ assemble i c nr h.
Proof.
 unfold observation_node. refine (trans (fequal (dec (fields c)) (psnd_pair _ _)) _).
 rw -(lengths i c nr h). apply dec_enc.
Qed.
Lemma observation_node_constraint_fields i c nr h :
 observation_node_constraint i c nr h ↔ nr ≡ observe i c (assemble i c nr h).
Proof.
 have same := fequal (observe i c) (observation_node_decode i c nr h).
 split; intro ready; [exact (trans ready same)|exact (trans ready (sym same))].
Qed.
Lemma observation_node_inj i c c' nr nr' h h' :
 observation_node_constraint i c nr h -> observation_node_constraint i c' nr' h' ->
 (forall c nr h h', assemble i c nr h ≡ assemble i c nr h' ->
   forall p d, p < P -> d ∈ Dom i c p nr -> h p d ≡ h' p d) ->
 observation_node i c nr h ≡ observation_node i c' nr' h' ->
 c ≡ c' ∧ nr ≡ nr' ∧ (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ≡ h' p d).
Proof.
 intros stored stored' children equal.
 destruct (pair_inj _ _ _ _ equal) as [ctors values]. destruct (tag_inj _ _ ctors).
 have data : nr ≡ nr' := trans stored (trans (fequal (fun x => observe i c (dec (fields c) (psnd x))) equal) (sym stored')).
 destruct data. split; [reflexivity|]. split; [reflexivity|].
 apply children. apply enc_inj; [now rw !lengths|exact values].
Qed.
End Recovery.
End ModelNestedObservationRecovery.
End ModelNestedObservationRecovery.
