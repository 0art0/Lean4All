import Init

namespace NightlyDecisionFrame
-- These computations use the actual nightly div/mod workers and Decidable.
theorem quotient : 8804 / 64 = 137 := rfl
theorem remainder : 8804 % 64 = 36 := rfl
theorem quotient_zero : 8804 / 0 = 0 := rfl
theorem remainder_zero : 8804 % 0 = 8804 := rfl
end NightlyDecisionFrame
