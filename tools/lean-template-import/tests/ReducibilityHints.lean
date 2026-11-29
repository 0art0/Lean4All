@[irreducible] def hiddenNat : Nat := 7

def ordinaryNat : Nat := 7

-- The proof term requires conversion to unfold an irreducible definition.
theorem hiddenNat_eq : hiddenNat = 7 := by
  unfold hiddenNat
  rfl

@[irreducible] def hiddenId {α : Sort u} (a : α) : α := a

-- Abstract arguments require delta unfolding independently of native arithmetic.
theorem hiddenId_eq (α : Sort u) (a : α) : hiddenId a = a := by
  unfold hiddenId
  rfl
