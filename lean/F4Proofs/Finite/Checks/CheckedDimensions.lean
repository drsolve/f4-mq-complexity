import F4Proofs.Closure.RowCheck
import Mathlib.Tactic.IntervalCases

namespace F4Support.SquareMQ

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- Evaluate each dimension separately so the kernel can release the
    intermediate row computations between certificates. -/
theorem checkedDimensions {m : ℕ} (lo : 24 ≤ m) (hi : m ≤ 251) :
    checkDimension m = true := by
  interval_cases m <;> decide +kernel

end F4Support.SquareMQ
