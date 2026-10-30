/- Single and repeated nested eliminators, with checked computation rules. -/
namespace NestedPipeline
inductive Box (A : Type) : Type where
  | mk (value : A)
inductive Tree : Type where
  | leaf
  | node (children : Box Tree)
inductive RepeatedTree : Type where
  | leaf
  | node (children : Box (Box RepeatedTree))

noncomputable def treeTag : Tree → Bool :=
  Tree.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool)
    true (fun _ ih => ih) (fun _ ih => ih)
noncomputable def repeatedTag : RepeatedTree → Bool :=
  RepeatedTree.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool)
    (motive_3 := fun _ => Bool) true (fun _ ih => ih) (fun _ ih => ih) (fun _ ih => ih)
theorem tree_reduce : treeTag (.node (.mk .leaf)) = true := rfl
theorem repeated_reduce : repeatedTag (.node (.mk (.mk .leaf))) = true := rfl
inductive ListTree : Type where
  | leaf
  | node (children : List ListTree)
noncomputable def listTag : ListTree → Bool :=
  ListTree.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool)
    true (fun _ ih => ih) false (fun _ _ ih _ => ih)
theorem list_reduce : listTag (.node [.leaf]) = true := rfl

inductive RepeatedListTree : Type where
  | leaf
  | node (children : List (List RepeatedListTree))
noncomputable def repeatedListTag : RepeatedListTree → Bool :=
  RepeatedListTree.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool)
    (motive_3 := fun _ => Bool)
    true (fun _ ih => ih) false (fun _ _ ih _ => ih) false (fun _ _ ih _ => ih)
theorem repeated_list_reduce : repeatedListTag (.node [[.leaf]]) = true := rfl
inductive Vec (A : Type) : Nat → Type where
  | nil : Vec A 0
  | cons {n : Nat} : A → Vec A n → Vec A (n + 1)
inductive IndexedTree : Type where
  | leaf
  | node {n : Nat} (children : Vec IndexedTree n)
noncomputable def indexedTag : IndexedTree → Bool :=
  IndexedTree.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ _ => Bool)
    true (fun {_} _ ih => ih) false (fun {_} _ _ ih _ => ih)
theorem indexed_reduce : indexedTag (.node (.cons .leaf .nil)) = true := rfl

inductive PolyTree (A : Type u) : Type u where
  | leaf (value : A)
  | node (children : List (PolyTree A))
noncomputable def polyTag {A : Type u} : PolyTree A → Bool :=
  PolyTree.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool)
    (fun _ => true) (fun _ ih => ih) false (fun _ _ ih _ => ih)
theorem poly_reduce : polyTag (.node [.leaf true]) = true := rfl
noncomputable def boxHelperTag : Box Tree → Bool :=
  Tree.rec_1 (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool)
    true (fun _ ih => ih) (fun _ ih => ih)
theorem box_helper_reduce : boxHelperTag (.mk .leaf) = true := rfl

noncomputable def listHelperTag : List ListTree → Bool :=
  ListTree.rec_1 (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool)
    true (fun _ ih => ih) true (fun _ _ ih tailIH => ih && tailIH)
theorem list_helper_reduce : listHelperTag [.leaf, .leaf] = true := rfl
end NestedPipeline
