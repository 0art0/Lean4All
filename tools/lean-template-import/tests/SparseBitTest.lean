import Init.Data.Nat.Bitwise.Basic

/-- Lean 4.34.0: the closed Boolean constraint produced by sparse matching. -/
theorem sparseBitTest : (Nat.land 1 (Nat.shiftRight 97 1) == 1) = false := rfl
