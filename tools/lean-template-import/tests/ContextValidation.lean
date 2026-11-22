import Init

namespace ContextValidation

def family (n : Nat) : Type := if Nat.beq n 100000000 then Nat else Nat

-- A large closed computation in a local declaration's type must not force
-- unary evaluation when arithmetic validates the surrounding context.
theorem largeIndex (u : Nat) :
    let y : family 99999999 := (0 : Nat)
    Nat.beq 20000000 30000000 = false := by
  intro y
  rfl

end ContextValidation
