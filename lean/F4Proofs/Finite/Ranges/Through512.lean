import F4Proofs.Finite.Ranges.Through500
import F4Proofs.Finite.Checks.LongOrders

namespace F4Support.SquareMQ

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem checkedLongRanks_501_512 (m : ℕ) (lo : 501 ≤ m) (hi : m ≤ 512) :
    checkLongRanks m = true := by
  interval_cases m <;> decide +kernel

end F4Support.SquareMQ
