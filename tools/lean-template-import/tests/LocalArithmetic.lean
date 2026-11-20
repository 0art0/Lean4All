import Init.Grind.Ring.Kronecker

namespace LocalArithmetic
open Lean.Grind.CommRing
theorem certify (b : Bool) (h : b = true) : b = true := h

-- The proof value is checked while m is a local definition. Its apparent free
-- variable must not force unary reduction of the shifted magnitude.
theorem monomial : let m : Mon := .unit;
    Nat.beq (Nat.shiftLeft 1 (8 + Mon.code_k 2 m)) 256 = true := by
  let m : Mon := .unit
  have certificate : Nat.beq (Nat.shiftLeft 1 (8 + Mon.code_k 2 m)) 256 = true := by exact certify _ (eagerReduce (Eq.refl true))
  exact certificate

theorem numeral : let n := 8;
    Nat.beq (Nat.shiftLeft 1 n) 256 = true := by
  let n := 8
  have certificate : Nat.beq (Nat.shiftLeft 1 n) 256 = true := by exact certify _ (eagerReduce (Eq.refl true))
  exact certificate

-- An unused Prop proof stays opaque while the data candidate is observed.
theorem opaqueProof : True := True.intro
theorem withProof : let _h : True := opaqueProof; let n := 8;
    Nat.beq (Nat.shiftLeft 1 n) 256 = true := by
  let _h : True := opaqueProof
  let n := 8
  have certificate : Nat.beq (Nat.shiftLeft 1 n) 256 = true := by exact certify _ (eagerReduce (Eq.refl true))
  exact certificate
end LocalArithmetic
