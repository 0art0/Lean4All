namespace ProjectionOrderTests

structure Dictionary where
  payload : Nat
  noise : Nat

def select (d : Dictionary) (_ignored : Nat) : Nat := d.payload

def retag (d : Dictionary) (noise : Nat) : Dictionary :=
  ⟨d.payload, noise⟩

@[irreducible] def heldSelect (d : Dictionary) : Nat := d.payload

theorem discardBeforeCongruence (n leftNoise rightNoise : Nat) :
    select ⟨n, leftNoise⟩ 37 = select ⟨n, rightNoise⟩ 42 := by
  rfl

theorem projectedRetag (n noise : Nat) : (retag ⟨n, 1⟩ noise).payload = n := by
  rfl

theorem markedFallback (n noise : Nat) : heldSelect ⟨n, noise⟩ = n := by
  unfold heldSelect
  rfl

theorem payloadControl : select ⟨7, 99⟩ 42 = 7 := by
  rfl

end ProjectionOrderTests
