structure Pw where
  x : Nat
  k : Nat
-- control: literals only
theorem c_lit : Nat.add (Nat.mul 1 (Nat.pow 10 5)) 3 = 100003 := rfl
-- projections of a constructor as operands
theorem p3 : Nat.add (Nat.mul (Pw.k ⟨3, 1⟩) (Nat.pow 10 (Pw.x ⟨3, 1⟩))) 3 = 1003 := rfl
theorem p4 : Nat.add (Nat.mul (Pw.k ⟨4, 1⟩) (Nat.pow 10 (Pw.x ⟨4, 1⟩))) 3 = 10003 := rfl
theorem p5 : Nat.add (Nat.mul (Pw.k ⟨5, 1⟩) (Nat.pow 10 (Pw.x ⟨5, 1⟩))) 3 = 100003 := rfl
-- single projection operand
theorem q4 : Nat.mul (Pw.k ⟨4, 1⟩) 10000 = 10000 := rfl
theorem q5 : Nat.mul (Pw.k ⟨5, 1⟩) 100000 = 100000 := rfl
theorem r5 : Nat.pow 10 (Pw.x ⟨5, 1⟩) = 100000 := rfl
theorem a5 : Nat.add 100000 (Pw.k ⟨5, 3⟩) = 100003 := rfl
theorem b5 : Nat.add (Pw.k ⟨5, 3⟩) 100000 = 100003 := rfl
open Lean.Grind.CommRing in
theorem m3 : Mon.code_k 10 (.mult ⟨3, 1⟩ (.mult ⟨0, 3⟩ .unit)) = 1003 := rfl
open Lean.Grind.CommRing in
theorem m4 : Mon.code_k 10 (.mult ⟨4, 1⟩ (.mult ⟨0, 3⟩ .unit)) = 10003 := rfl
open Lean.Grind.CommRing in
theorem m5 : Mon.code_k 10 (.mult ⟨5, 1⟩ (.mult ⟨0, 3⟩ .unit)) = 100003 := rfl
