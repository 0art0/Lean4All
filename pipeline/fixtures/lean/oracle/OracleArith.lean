structure Pw where
  x : Nat
  k : Nat
theorem d0 : Nat.div 987654 (Pw.x ⟨0, 1⟩) = 0 := rfl
theorem d1 : Nat.div 987654 (Pw.x ⟨7, 1⟩) = 141093 := rfl
theorem m0 : Nat.mod 987654 (Pw.x ⟨0, 1⟩) = 987654 := rfl
theorem m1 : Nat.mod 987654 (Pw.x ⟨1000, 1⟩) = 654 := rfl
theorem s0 : Nat.sub (Pw.x ⟨5, 1⟩) 987654 = 0 := rfl
theorem s1 : Nat.sub 987654 (Pw.x ⟨654, 1⟩) = 987000 := rfl
theorem p00 : Nat.pow (Pw.x ⟨0, 1⟩) 0 = 1 := rfl
theorem p0 : Nat.pow 0 (Pw.x ⟨77, 1⟩) = 0 := rfl
theorem p1 : Nat.pow 3 (Pw.x ⟨40, 1⟩) = 12157665459056928801 := rfl
theorem sl : Nat.shiftLeft 5 (Pw.x ⟨70, 1⟩) = 5902958103587056517120 := rfl
theorem sr : Nat.shiftRight 5902958103587056517121 (Pw.x ⟨70, 1⟩) = 5 := rfl
theorem sr0 : Nat.shiftRight 59029 (Pw.x ⟨7000, 1⟩) = 0 := rfl
theorem be1 : Nat.beq 123456789 (Pw.x ⟨123456789, 1⟩) = true := rfl
theorem be0 : Nat.beq 123456789 (Pw.x ⟨123456788, 1⟩) = false := rfl
theorem bl1 : Nat.ble 123456789 (Pw.x ⟨123456789, 1⟩) = true := rfl
theorem bl0 : Nat.ble 123456789 (Pw.x ⟨123456788, 1⟩) = false := rfl
theorem dc1 : (123456789 ≤ Pw.x ⟨223456788, 1⟩) := by decide
theorem dc2 : ¬ (123456789 = Pw.x ⟨223456788, 1⟩) := by decide
theorem dc3 : (decide (1000003 < Pw.x ⟨1000004, 1⟩)) = true := rfl
theorem h1 : (987654 - Pw.x ⟨987655, 1⟩) / 0 + 100 % 0 = 100 := rfl
theorem h2 : (2 ^ Pw.x ⟨100, 1⟩) % 1000007 = 698635 := by decide
theorem big : Nat.shiftRight (Nat.pow 2 (Pw.x ⟨211, 1⟩)) 201 = 1024 := rfl
theorem cap1 : Nat.shiftRight (Nat.pow 2 (Pw.x ⟨213, 1⟩)) 203 = 1024 := rfl
theorem su : Nat.succ (Nat.add (Pw.x ⟨41, 1⟩) 0) = 42 := rfl
