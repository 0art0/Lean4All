(* Distributed under the terms of the MIT license. *)
(** Kernel-checked direct mutual encoding with value-indexed copies.
    The actual observation [f 0] stays at its use site. Both translations
    are inverse without any context-strengthening theorem. This is an
    example, not the generic generated-declaration translation. *)
Module DirectObservedEncoding.
Local Set Warnings "-register-all".
Inductive Box (A : Type) : Type := pack : A -> Box A.
Arguments pack {A} _.

Inductive Source : Type :=
| leaf : Source
| node : forall f : nat -> Set, Source -> Box (f 0 * Source) -> Source.

(* The copies take the value f 0, rather than capturing f and its context. *)
Inductive Target : Type :=
| leaf' : Target
| node' : forall f : nat -> Set, Target -> CopyBox (f 0) -> Target
with CopyBox : Set -> Type :=
| pack' : forall A : Set, CopyPair A -> CopyBox A
with CopyPair : Set -> Type :=
| pair' : forall A : Set, A -> Target -> CopyPair A.

Fixpoint restore (t : Target) : Source :=
 match t with
 | leaf' => leaf
 | node' f x b => node f (restore x) (restore_box _ b)
 end
with restore_box (A : Set) (b : CopyBox A) : Box (A * Source) :=
 match b with pack' A p => pack (restore_pair A p) end
with restore_pair (A : Set) (p : CopyPair A) : A * Source :=
 match p with pair' A a t => (a, restore t) end.

Fixpoint encode (t : Source) : Target :=
 match t with
 | leaf => leaf'
 | node f x (pack (a,y)) => node' f (encode x) (pack' (f 0) (pair' (f 0) a (encode y)))
 end.

Fixpoint restore_encode (t : Source) : restore (encode t) = t.
Proof.
 destruct t as [|f x [[a y]]]; cbn.
 - reflexivity.
 - rewrite (restore_encode x), (restore_encode y). reflexivity.
Defined.

Definition encode_pair (A : Set) (p : A * Source) : CopyPair A :=
 let '(a,t) := p in pair' A a (encode t).
Definition encode_box (A : Set) (b : Box (A * Source)) : CopyBox A :=
 match b with pack p => pack' A (encode_pair A p) end.

Lemma encode_node f x b : encode (node f x b) = node' f (encode x) (encode_box (f 0) b).
Proof. destruct b as [[a y]]. reflexivity. Qed.

Fixpoint encode_restore (t : Target) : encode (restore t) = t
with encode_restore_box (A : Set) (b : CopyBox A) : encode_box A (restore_box A b) = b
with encode_restore_pair (A : Set) (p : CopyPair A) : encode_pair A (restore_pair A p) = p.
Proof.
 - destruct t as [|f x b].
   + reflexivity.
   + change (encode (node f (restore x) (restore_box (f 0) b)) = node' f x b).
     rewrite encode_node.
     rewrite (encode_restore x), (encode_restore_box (f 0) b). reflexivity.
 - destruct b as [A p].
   change (pack' A (encode_pair A (restore_pair A p)) = pack' A p).
   rewrite (encode_restore_pair A p). reflexivity.
 - destruct p as [A a t]. cbn.
   rewrite (encode_restore t). reflexivity.
Defined.
End DirectObservedEncoding.

(* ---- run 211: merged from NestedGuardedObservationTests.v ---- *)
(** Indexed sequences share an unindexed auxiliary fixed point. Dropping the
    length index is sound only when its value constraint remains attached. *)
From Stdlib Require Import List.
From MetaRocq.SetModel Require Import SetLogic NestedFixedPoint.
Import MetaRocq.SetModel.Nested.NestedFixedPoint.NestedGuardedObservation.
Import ListNotations.
Set Default Goal Selector "!".
Module IndexedObservation.
Definition source (P : nested_pred (nat * list nat)) (i : nat * list nat) : SProp :=
 match i with
 | (0,[]) => TrueS
 | (S n,a::xs) => P (n,xs)
 | _ => FalseS
 end.
Definition target (Q : nested_pred (list nat)) (xs : list nat) : SProp :=
 match xs with [] => TrueS | _::tail => Q tail end.
Definition observe := @snd nat (list nat).
Definition guard (i : nat * list nat) := length (snd i) ≡ fst i.
Lemma source_mono : nested_mono source.
Proof. intros P Q incl [n xs]. destruct n, xs; cbn; try exact (fun h => h). exact (incl _). Qed.
Lemma target_mono : nested_mono target.
Proof. intros P Q incl [|x xs]; cbn; [exact (fun h => h)|exact (incl _)]. Qed.
Lemma commute Q i : source (guarded_observation_pull observe guard Q) i ↔ guard i ∧ target Q (observe i).
Proof.
 destruct i as [n xs]. destruct n as [|n], xs as [|a xs]; cbn [source target observe guard guarded_observation_pull fst snd length].
 - split; [intro h; split; [reflexivity|exact h]|intros [_ h]; exact h].
 - split; [intro bad; destruct bad|]. intros [impossible _].
   exact (transpS (fun n => match n with 0 => TrueS | S _ => FalseS end) (sym impossible) ttS).
 - split; [intro bad; destruct bad|]. intros [impossible _].
   exact (transpS (fun n => match n with 0 => TrueS | S _ => FalseS end) impossible ttS).
 - split; intros [same h]; split; try exact h.
   + exact (fequal S same).
   + exact (fequal Nat.pred same).
Qed.
Lemma auxiliary_all xs : nested_lfp target xs.
Proof.
 induction xs as [|a xs ih]; apply (nested_lfp_closed target target_mono); [exact ttS|exact ih].
Qed.
Theorem source_exact n xs : nested_lfp source (n,xs) ↔ length xs ≡ n.
Proof.
 pose proof (guarded_observation_lfp observe guard source target source_mono target_mono commute (n,xs)) as exact.
 split; [intro h; exact (fstS (fstS exact h))|].
 intro count. apply (sndS exact). split; [exact count|apply auxiliary_all].
Qed.
Example matching_index : nested_lfp source (2,[7;9]).
Proof. apply (sndS (source_exact _ _)). reflexivity. Qed.
Example wrong_index_refused : nested_lfp source (2,[7]) -> FalseS.
Proof.
 intro h. pose proof (fequal Nat.pred (fstS (source_exact _ _) h)) as impossible.
 exact (transpS (fun n => match n with 0 => TrueS | S _ => FalseS end) impossible ttS).
Qed.
Example same_auxiliary_for_wrong_index : nested_lfp target (observe (2,[7])).
Proof. apply auxiliary_all. Qed.
End IndexedObservation.

Module PrefixRetraction.
Definition guard (i : nat * list nat) := fst i ≡ 7.
Definition step (P : nested_pred (nat * list nat)) (i : nat * list nat) :=
 guard i ∧ match snd i with [] => TrueS | _::xs => P (fst i,xs) end.
Definition observe := @snd nat (list nat).
Definition restore (xs : list nat) := (7,xs).
Lemma restores i : guard i -> restore (observe i) ≡ i.
Proof. destruct i as [n xs]. intro same. exact (fequal (fun k => (k,xs)) (sym same)). Qed.
Lemma step_mono : nested_mono step.
Proof.
 intros P Q incl [n xs] [valid h]. split; [exact valid|]. destruct xs; [exact h|exact (incl _ h)].
Qed.
Definition specialized := guarded_retraction_operator observe restore guard step.
Lemma specialized_all xs : nested_lfp specialized xs.
Proof.
 induction xs as [|a xs ih]; apply (nested_lfp_closed specialized (guarded_retraction_mono observe restore guard step step_mono));
 split; [reflexivity|exact ttS|reflexivity|split; [reflexivity|exact ih]].
Qed.
Theorem source_exact n xs : nested_lfp step (n,xs) ↔ n ≡ 7.
Proof.
 pose proof (guarded_retraction_lfp observe restore guard step step_mono
   (fun _ _ h => fstS h) restores (n,xs)) as bridge.
 split; [intro h; exact (fstS (fstS bridge h))|].
 intro same. apply (sndS bridge). split; [exact same|apply specialized_all].
Qed.
Example fixed_prefix_keeps_recursive_values : nested_lfp step (7,[1;2;3]).
Proof. apply (sndS (source_exact _ _)). reflexivity. Qed.
Example foreign_prefix_refused : nested_lfp step (0,[1;2;3]) -> FalseS.
Proof. intro h. pose proof (fstS (source_exact _ _) h) as impossible. inversion impossible. Qed.
End PrefixRetraction.

(* ---- run 211: merged from NestedObservationMutualTests.v ---- *)
(** Recursive calls change a discarded capture. The observation map is neither
    injective nor surjective; unreachable target indices may contain junk. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic NestedFixedPoint.
Import MetaRocq.SetModel.Nested.NestedFixedPoint.NestedObservationMutual.
Set Default Goal Selector "!".
Definition observation_test_source (R : nested_pred ((nat * bool) * list nat)) (s : (nat * bool) * list nat) : SProp :=
 s.2 ≡ [] ∨ exS (list nat) (fun rest => s.2 ≡ s.1.1 :: rest ∧ R ((s.1.1,negb s.1.2),rest)).
Definition observation_test_target (R : nested_pred ((nat * bool) * list nat)) (s : (nat * bool) * list nat) : SProp :=
 if s.1.2 then TrueS else
 s.2 ≡ [] ∨ exS (list nat) (fun rest => s.2 ≡ s.1.1 :: rest ∧ R ((s.1.1,false),rest)).
Definition observation_test_map (s : (nat * bool) * list nat) := ((s.1.1,false),s.2).
Lemma observation_test_source_mono : nested_mono observation_test_source.
Proof.
 intros P Q incl s [empty|[rest[same children]]]; [now left|].
 right. exists rest. split; [exact same|exact (incl _ children)].
Qed.
Lemma observation_test_target_mono : nested_mono observation_test_target.
Proof.
 intros P Q incl [[n b] values]. destruct b; [intros h; exact h|].
 intros[empty|[rest[same children]]]; [now left|].
 right. exists rest. split; [exact same|exact (incl _ children)].
Qed.
Lemma observation_test_commutes Q s :
 observation_test_source (observation_pull observation_test_map Q) s ↔
 observation_test_target Q (observation_test_map s).
Proof. split; intro h; exact h. Qed.
Example observation_changing_capture n payload values :
 nested_lfp observation_test_source ((n,payload),values) ↔
 nested_lfp observation_test_target ((n,false),values).
Proof.
 exact (observation_lfp observation_test_map observation_test_source observation_test_target
 observation_test_source_mono observation_test_target_mono observation_test_commutes ((n,payload),values)).
Qed.
Example observation_unreachable_target n values :
 nested_lfp observation_test_target ((n,true),values).
Proof. apply (nested_lfp_closed _ observation_test_target_mono). exact ttS. Qed.
Example observation_payload_does_not_matter n values :
 nested_lfp observation_test_source ((n,true),values) ↔
 nested_lfp observation_test_source ((n,false),values).
Proof.
 split; intro h.
 - exact (sndS (observation_changing_capture n false values)
    (fstS (observation_changing_capture n true values) h)).
 - exact (sndS (observation_changing_capture n true values)
    (fstS (observation_changing_capture n false values) h)).
Qed.
Example observation_recursive_value n payload :
 nested_lfp observation_test_source ((n,payload),[n;n]).
Proof.
 apply (nested_lfp_closed _ observation_test_source_mono). right.
 exists [n]. split; [reflexivity|].
 apply (nested_lfp_closed _ observation_test_source_mono). right.
 exists []. split; [reflexivity|].
 apply (nested_lfp_closed _ observation_test_source_mono). left. reflexivity.
Qed.

(* ---- run 211: merged from NestedFixedPointLocalityTests.v ---- *)
(** Restriction below the modeled family can hold even when arbitrary
    predicates expose a dependency on an unreachable parameter slice. *)
From MetaRocq.SetModel Require Import SetLogic NestedFixedPoint.
Import MetaRocq.SetModel.Nested.NestedFixedPoint.NestedFixedPointLocality.
Set Default Goal Selector "!".
Module BoundedSlice.
Definition step (P : nested_pred nat) i : SProp :=
 match i with 0 => TrueS | 1 | 2 => P 2 | _ => FalseS end.
Definition reachable i : SProp := match i with 0 => TrueS | _ => FalseS end.
Definition region i : SProp := match i with 0 | 1 => TrueS | _ => FalseS end.
Lemma step_mono : nested_mono step.
Proof. intros P Q le i. destruct i as [|[|[|i]]]; cbn; [exact (fun h => h)|exact (le 2)|exact (le 2)|exact (fun h => h)]. Qed.
Lemma source_reachable : nested_le (nested_lfp step) reachable.
Proof. apply nested_lfp_least. intros i h. destruct i as [|[|[|i]]]; exact h. Qed.
Lemma unreachable_cycle : nested_lfp step 2 -> FalseS.
Proof. exact (source_reachable 2). Qed.
Lemma bounded_locality P : nested_le P (nested_lfp step) -> forall i,
 region i -> step P i -> step (fun j => region j ∧ P j) i.
Proof.
 intros bounded i inside h. destruct i as [|[|i]]; cbn in *.
 - exact h.
 - destruct (unreachable_cycle (bounded 2 h)).
 - destruct inside.
Qed.
Lemma unrestricted_locality_fails :
 (forall P i, region i -> step P i -> step (restrict_candidate region P) i) -> FalseS.
Proof.
 intro local. exact (fstS (local (fun _ => TrueS) 1 ttS ttS)).
Qed.
Theorem restricted_source_exact i :
 nested_lfp (bounded_restricted_operator step region) i ↔ region i ∧ nested_lfp step i.
Proof. apply bounded_restricted_lfp_exact; [exact step_mono|exact bounded_locality]. Qed.
End BoundedSlice.
