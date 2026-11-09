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
