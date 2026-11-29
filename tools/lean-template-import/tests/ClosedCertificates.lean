import Init.Grind.Ordered.Linarith
import Init.Grind.Ring.CommSolver

set_option maxRecDepth 10000

namespace ClosedCertificates
open Lean.Grind.Linarith

theorem certify (b : Bool) (h : b = true) : b = true := h
theorem certifyFalse (b : Bool) (h : b = false) : b = false := h
theorem hiddenProof : True := True.intro

theorem localCombine :
    le_lt_combine_cert (.add 494 1 .nil) (.add (-1) 1 .nil) .nil = true := by
  let p : Poly := .add 494 1 .nil
  let q : Poly := .add (-1) 1 .nil
  exact certify (le_lt_combine_cert p q .nil) (eagerReduce (Eq.refl true))

theorem transitiveData :
    le_lt_combine_cert (.add 16 1 .nil) (.add (-1) 1 .nil) .nil = true := by
  let p : Poly := .add 16 1 .nil
  let p' := p
  let q : Poly := .add (-1) 1 .nil
  let _proof : True := hiddenProof
  exact certify (le_lt_combine_cert p' q .nil) (eagerReduce (Eq.refl true))

theorem falseCertificate :
    le_lt_combine_cert (.add 16 1 .nil) (.add (-1) 1 .nil) (.add 1 0 .nil) = false := by
  let p : Poly := .add 16 1 .nil
  let q : Poly := .add (-1) 1 .nil
  exact certifyFalse (le_lt_combine_cert p q (.add 1 0 .nil)) (eagerReduce (Eq.refl false))

theorem magnitude : Nat.shiftLeft 1 (Int.natAbs_k (-6)) = 64 := rfl

theorem modulo : Int.beq' (Int.emod_k (-600) 6) 0 = true := rfl

theorem computedRemainder :
    let m : Lean.Grind.CommRing.Mon := .mult (.mk 1 1) .unit
    Int.beq' (Int.emod_k (-600)
      (Int.pow_k 6 (Lean.Grind.CommRing.Mon.degreeOf_k m 1))) 0 = true := by
  exact certify _ (eagerReduce (Eq.refl true))
end ClosedCertificates
