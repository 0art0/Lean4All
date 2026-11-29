import Init.Omega.Constraint
set_option maxRecDepth 10000
set_option maxHeartbeats 0
open Lean.Omega
namespace OmegaConstraintSharing
-- Exact closed computations captured in the original link2 and rotation proofs.
theorem operation : tidyConstraint ⟨some 3, none⟩ [0, 0, -3, -3, 4] = ⟨none, some (-3)⟩ := by rfl
theorem rotation : tidyConstraint ⟨some 2, none⟩ [-8, 1, 1, 0] = ⟨none, some (-2)⟩ := by rfl
end OmegaConstraintSharing
