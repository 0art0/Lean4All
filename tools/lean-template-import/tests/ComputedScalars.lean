import Init.Grind.Ring.Kronecker

namespace ComputedScalarTests

def transparentId (n : Nat) : Nat := n

theorem wrappedShift : Nat.shiftLeft 2 (transparentId 105) = 81129638414606681695789005144064 := rfl

theorem nestedIdShift : Nat.shiftLeft 2 (id (id 105)) = 81129638414606681695789005144064 := rfl

theorem monomialShift : Nat.shiftLeft 2 (5 * ((Lean.Grind.CommRing.Mon.mult (.mk 0 1) (.mult (.mk 1 1) (.mult (.mk 2 1) .unit))).code_k 4)) = 81129638414606681695789005144064 := rfl

theorem originalKron : (
let e_1 : Lean.Grind.CommRing.Expr := Lean.Grind.CommRing.Expr.mul (Lean.Grind.CommRing.Expr.num (Int.ofNat 2)) (Lean.Grind.CommRing.Expr.var 1); let e_2 : Lean.Grind.CommRing.Expr := Lean.Grind.CommRing.Expr.num (Int.ofNat 1); let e_3 : Lean.Grind.CommRing.Expr := Lean.Grind.CommRing.Expr.mul (Lean.Grind.CommRing.Expr.sub (Lean.Grind.CommRing.Expr.sub (Lean.Grind.CommRing.Expr.var 0) (Lean.Grind.CommRing.Expr.mul (Lean.Grind.CommRing.Expr.var 0) (Lean.Grind.CommRing.Expr.var 1))) (Lean.Grind.CommRing.Expr.mul (Lean.Grind.CommRing.Expr.var 0) (Lean.Grind.CommRing.Expr.var 1))) (Lean.Grind.CommRing.Expr.var 2); let m_1 : Lean.Grind.CommRing.Mon := Lean.Grind.CommRing.Mon.mult (Lean.Grind.CommRing.Power.mk 0 1) (Lean.Grind.CommRing.Mon.mult (Lean.Grind.CommRing.Power.mk 2 1) Lean.Grind.CommRing.Mon.unit); let p_1 : Lean.Grind.CommRing.Poly := Lean.Grind.CommRing.Poly.add (Int.ofNat 2) (Lean.Grind.CommRing.Mon.mult (Lean.Grind.CommRing.Power.mk 1 1) Lean.Grind.CommRing.Mon.unit) (Lean.Grind.CommRing.Poly.num (Int.negSucc 0)); let p_2 : Lean.Grind.CommRing.Poly := Lean.Grind.CommRing.Poly.num (Int.negSucc 0); let p_3 : Lean.Grind.CommRing.Poly := Lean.Grind.CommRing.Poly.add (Int.negSucc 1) (Lean.Grind.CommRing.Mon.mult (Lean.Grind.CommRing.Power.mk 0 1) (Lean.Grind.CommRing.Mon.mult (Lean.Grind.CommRing.Power.mk 1 1) (Lean.Grind.CommRing.Mon.mult (Lean.Grind.CommRing.Power.mk 2 1) Lean.Grind.CommRing.Mon.unit))) (Lean.Grind.CommRing.Poly.add (Int.ofNat 1) (Lean.Grind.CommRing.Mon.mult (Lean.Grind.CommRing.Power.mk 0 1) (Lean.Grind.CommRing.Mon.mult (Lean.Grind.CommRing.Power.mk 2 1) Lean.Grind.CommRing.Mon.unit)) (Lean.Grind.CommRing.Poly.num (Int.negSucc 0)));
Int.beq' ((Lean.Grind.CommRing.Expr.sub e_3 e_2).kronEval_k 5 4) (p_3.kron_k 5 4)) = true := rfl


end ComputedScalarTests


namespace ComputedScalarTests
-- Open operands must retain the ordinary symbolic comparison path.
theorem openBoolean (a b : Nat) :
    Nat.ble (transparentId a) (transparentId b) = Nat.ble a b := rfl

end ComputedScalarTests


namespace ComputedScalarTests
theorem proofId (p : True) : True := p
def proofIgnored (_ : True) : Nat := 105
theorem proofIgnoredShift :
    Nat.shiftLeft 2 (proofIgnored (proofId True.intro)) = 2^106 := rfl

theorem nestedWorkerDivision : Nat.add (Nat.div 1000000 7) 1 = 142858 := by rfl

theorem workerDivision : Nat.div 1000000 7 = 142857 := by rfl

end ComputedScalarTests
