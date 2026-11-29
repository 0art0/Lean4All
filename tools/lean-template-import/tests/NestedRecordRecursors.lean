-- Lean nightly-2026-11-17; export this module with roots
-- MiniInfoTree.rec_4 and MiniMutualTree.rec.
import Init

-- The nightly InfoTree container pattern: both Array Tree and Array (Node Tree).
-- Its Array-of-nodes recursor must use an inductive helper, not fix on Array.
inductive MiniNode (α : Type) where
  | node (cs : Array (MiniNode α))
  | leaf (vs : Array α)

structure MiniArray (α : Type) where
  root : MiniNode α
  tail : Array α
  size : Nat
  shift : Nat
  tailOff : Nat

inductive MiniInfoTree where
  | context (i : Nat) (t : MiniInfoTree)
  | node (i : Nat) (children : MiniArray MiniInfoTree)
  | hole (i : Nat)

mutual
  inductive MiniMutualTree where
    | node (children : MiniArray MiniMutualForest)
    | leaf
  inductive MiniMutualForest where
    | tree (value : MiniMutualTree)
    | both (first : MiniMutualForest) (rest : List MiniMutualForest)
end
