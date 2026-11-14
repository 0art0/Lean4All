/-
Lean 4.34.0 regression: mutual families nested through Array and List.
The exported fixture includes all five recursors and the open equations below.
-/
import Init
universe u
mutual
  inductive NestedTree (A : Type u) : Type u where
    | leaf : A → NestedTree A
    | node : Array (NestedForest A) → NestedTree A
  inductive NestedForest (A : Type u) : Type u where
    | nil : NestedForest A
    | trees : List (NestedTree A) → NestedForest A
end
noncomputable def treeTag {A : Type u} : NestedTree A → Nat
  | .leaf _ => 0
  | .node _ => 1
theorem treeTag_node {A : Type u} (xs : Array (NestedForest A)) :
    treeTag (.node xs) = 1 := rfl

noncomputable def treeCount {A : Type u} : NestedTree A → Nat :=
  @NestedTree.rec A (fun _ => Nat) (fun _ => Nat) (fun _ => Nat) (fun _ => Nat) (fun _ => Nat)
    (fun _ => 1) (fun _ n => n + 1) 0 (fun _ n => n) (fun _ n => n)
    0 (fun _ _ n m => n + m) 0 (fun _ _ n m => n + m)

noncomputable def forestCount {A : Type u} : NestedForest A → Nat :=
  @NestedForest.rec A (fun _ => Nat) (fun _ => Nat) (fun _ => Nat) (fun _ => Nat) (fun _ => Nat)
    (fun _ => 1) (fun _ n => n + 1) 0 (fun _ n => n) (fun _ n => n)
    0 (fun _ _ n m => n + m) 0 (fun _ _ n m => n + m)

noncomputable def arrayCount {A : Type u} : Array (NestedForest A) → Nat :=
  @NestedTree.rec_1 A (fun _ => Nat) (fun _ => Nat) (fun _ => Nat) (fun _ => Nat) (fun _ => Nat)
    (fun _ => 1) (fun _ n => n + 1) 0 (fun _ n => n) (fun _ n => n)
    0 (fun _ _ n m => n + m) 0 (fun _ _ n m => n + m)

noncomputable def listTreeCount {A : Type u} : List (NestedTree A) → Nat :=
  @NestedTree.rec_2 A (fun _ => Nat) (fun _ => Nat) (fun _ => Nat) (fun _ => Nat) (fun _ => Nat)
    (fun _ => 1) (fun _ n => n + 1) 0 (fun _ n => n) (fun _ n => n)
    0 (fun _ _ n m => n + m) 0 (fun _ _ n m => n + m)

noncomputable def listForestCount {A : Type u} : List (NestedForest A) → Nat :=
  @NestedTree.rec_3 A (fun _ => Nat) (fun _ => Nat) (fun _ => Nat) (fun _ => Nat) (fun _ => Nat)
    (fun _ => 1) (fun _ n => n + 1) 0 (fun _ n => n) (fun _ n => n)
    0 (fun _ _ n m => n + m) 0 (fun _ _ n m => n + m)

theorem treeCount_node {A : Type u} (xs : Array (NestedForest A)) :
    treeCount (.node xs) = arrayCount xs + 1 := rfl
theorem forestCount_trees {A : Type u} (xs : List (NestedTree A)) :
    forestCount (.trees xs) = listTreeCount xs := rfl
theorem arrayCount_mk {A : Type u} (xs : List (NestedForest A)) :
    arrayCount ⟨xs⟩ = listForestCount xs := rfl
theorem listTreeCount_cons {A : Type u} (x : NestedTree A) (xs : List (NestedTree A)) :
    listTreeCount (x :: xs) = treeCount x + listTreeCount xs := rfl
theorem listForestCount_cons {A : Type u} (x : NestedForest A) (xs : List (NestedForest A)) :
    listForestCount (x :: xs) = forestCount x + listForestCount xs := rfl
