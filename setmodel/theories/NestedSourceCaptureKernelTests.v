(* Distributed under the terms of the MIT license. *)
(** Source-kernel tests distinguish ordinary and primitive projections.
    These tests invoke Rocq itself, not our extracted checker. *)
Module NestedSourceCaptureKernelTests.
Local Unset Primitive Projections.
Universe capture_u.
Constraint Set < capture_u.
Record Capsule (A : Type@{capture_u}) : Type@{capture_u} := {
  code : Set;
  payload : A
}.
Inductive Family (A : Type@{capture_u}) (c : Capsule A) : Set :=
| family : code A c -> Family A c.
Inductive Outer (A : Type@{capture_u}) : Type@{capture_u} :=
| outer : forall c : Capsule A, Family A c -> Outer A.
Fail Inductive RejectedTree : Type@{capture_u} :=
| rejected_leaf : RejectedTree
| rejected_node : Outer RejectedTree -> RejectedTree.

Inductive Phantom (A : Type@{capture_u}) (x : A) : Type@{capture_u} :=
| phantom : A -> Phantom A x.
Inductive PhantomOuter (A : Type@{capture_u}) : Type@{capture_u} :=
| phantom_outer : forall x : A, Phantom A x -> PhantomOuter A.
Inductive PhantomTree : Type@{capture_u} :=
| phantom_leaf : PhantomTree
| phantom_node : PhantomOuter PhantomTree -> PhantomTree.

Inductive Beta (A : Type@{capture_u}) (x : A) : Type@{capture_u} :=
| beta : (fun _ : A => A) x -> Beta A x.
Inductive BetaOuter (A : Type@{capture_u}) : Type@{capture_u} :=
| beta_outer : forall x : A, Beta A x -> BetaOuter A.
Inductive BetaTree : Type@{capture_u} :=
| beta_leaf : BetaTree
| beta_node : BetaOuter BetaTree -> BetaTree.
End NestedSourceCaptureKernelTests.

(** Primitive projections change the source result: this is the representation
    of the target fixture, and source Rocq accepts it. *)
Module PrimitiveCaptureKernelTests.
Local Set Primitive Projections.
Universe primitive_u.
Constraint Set < primitive_u.
Record Capsule (A : Type@{primitive_u}) : Type@{primitive_u} := {
  code : Set;
  payload : A
}.
Inductive Family (A : Type@{primitive_u}) (c : Capsule A) : Set :=
| family : code A c -> Family A c.
Inductive Outer (A : Type@{primitive_u}) : Type@{primitive_u} :=
| outer : forall c : Capsule A, Family A c -> Outer A.
Inductive Tree : Type@{primitive_u} :=
| leaf : Tree
| node : Outer Tree -> Tree.
Definition witness : Tree :=
 node (outer Tree (Build_Capsule Tree unit leaf)
   (family Tree (Build_Capsule Tree unit leaf) tt)).
End PrimitiveCaptureKernelTests.

(** A container may itself use nested recursion. Opening [Rose Tree] exposes
    [Box rose_copy], which is owner-free but still depends on an active head. *)
Module NestedContainerKernelTests.
Inductive Box (A : Type) : Type := box : A -> Box A.
Inductive Rose (A : Type) : Type :=
| rose_leaf : A -> Rose A
| rose_node : Box (Rose A) -> Rose A.
Inductive Tree : Type :=
| tree_leaf : Tree
| tree_node : Rose Tree -> Tree.
Definition witness : Tree :=
 tree_node (rose_node Tree (box (Rose Tree) (rose_leaf Tree tree_leaf))).
End NestedContainerKernelTests.
