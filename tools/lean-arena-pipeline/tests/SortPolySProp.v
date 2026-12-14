Declare ML Module "rocq4all-arena.plugin".
From Stdlib Require Import ssreflect.
Module Generic.
Set Universe Polymorphism.
Unset Elimination Schemes.
Definition id@{s;u} (A:Univ@{s;u}) (x:A) : A := x.
Definition id__sort_P := O.
Definition twice@{s;u} (A:Univ@{s;u}) (x:A) : A := id A (id A x).
Inductive Box@{s;u} (A:Univ@{s;u}) : Univ@{s;u} := box : A -> Box A.
Definition unbox@{s;u} (A:Univ@{s;u}) (b:Box A) : A :=
  match b with box _ x => x end.
Set Primitive Projections.
Record R@{s;u} (A:Univ@{s;u}) : Univ@{s;u} := mkR { out : A }.
Definition project@{s;u} (A:Univ@{s;u}) (r:R A) : A := out A r.
Inductive Chain@{s;u} (A:Univ@{s;u}) : Univ@{s;u} :=
| nil : Chain A | cons : A -> Chain A -> Chain A.
Fixpoint copy@{s;u} (A:Univ@{s;u}) (c:Chain A) : Chain A :=
 match c with nil _ => nil A | cons _ x xs => cons A x (copy A xs) end.
Inductive Left@{s;u} (A:Univ@{s;u}) : Univ@{s;u} :=
| left : A -> Right A -> Left A
with Right (A:Univ@{s;u}) : Univ@{s;u} :=
| right : A -> Right A.
Theorem opaque@{s;u} (A:Univ@{s;u}) (x:A) : A.
Proof. exact (id A x). Qed.
End Generic.
Definition type_id (A:Type) (x:A) := Generic.twice A x.
Definition prop_id (A:SProp) (x:A) := Generic.twice A x.
Definition type_box (A:Type) (x:A) := Generic.unbox A (Generic.box A x).
Definition prop_box (A:SProp) (x:A) := Generic.unbox A (Generic.box A x).
Definition type_record (A:Type) (x:A) := Generic.project A (Generic.mkR A x).
Definition prop_record (A:SProp) (x:A) := Generic.project A (Generic.mkR A x).
Definition have_prop (P:SProp) (p:P) : P := @ssr_have_upoly P P p (fun x => x).
Definition type_copy (A:Type) (x:A) := Generic.copy A (Generic.cons A x (Generic.nil A)).
Definition prop_copy (A:SProp) (x:A) := Generic.copy A (Generic.cons A x (Generic.nil A)).
Definition type_mutual (A:Type) (x:A) := Generic.left A x (Generic.right A x).
Definition prop_mutual (A:SProp) (x:A) := Generic.left A x (Generic.right A x).
Definition type_opaque (A:Type) (x:A) := Generic.opaque A x.
Definition prop_opaque (A:SProp) (x:A) := Generic.opaque A x.
Rocq4All Check Library.
