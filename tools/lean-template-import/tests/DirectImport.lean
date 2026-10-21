universe u

inductive EmptyBox (A : Sort u) : Type where
  | mk

opaque point : EmptyBox Nat := .mk

theorem emptyEta (x : EmptyBox Nat) : x = EmptyBox.mk := rfl

theorem opaqueEta : point = EmptyBox.mk := rfl

structure PairBox (A : Type u) where
  left : A
  right : A

theorem pairEta (p : PairBox Nat) : PairBox.mk p.left p.right = p := rfl

inductive Chain where
  | nil
  | next (tail : Chain)

noncomputable def copyChain : Chain → Chain :=
  Chain.rec Chain.nil (fun _ copied => Chain.next copied)

theorem copyNext : copyChain (.next .nil) = .next .nil := rfl

inductive ProofBeforeData : Prop where
  | mk (proof : True) (data : Nat)

theorem projectProof (h : ProofBeforeData) : True :=
  ProofBeforeData.rec (fun proof _ => proof) h

inductive IndexProof : Nat → Nat → Prop where
  | mk (a b : Nat) : IndexProof b a

noncomputable def readIndex (n m : Nat) (h : IndexProof n m) : Nat :=
  IndexProof.rec (motive := fun _ _ _ => Nat) (fun _ b => b) h

theorem readIndexMk : readIndex 2 3 (IndexProof.mk 3 2) = 2 := rfl
