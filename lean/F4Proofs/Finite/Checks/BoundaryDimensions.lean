import F4Proofs.Finite.Ranges.Through512

namespace F4Support.SquareMQ

set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- Full eligible-order scan in dimension 760. -/
theorem checkedRanks_760 : checkFiniteRanks 760 = true := by decide +kernel

private theorem orderBlocks_882 (b : ℕ) (hb : b < 7) :
    checkRankOrders 882 (1+18*b) 18 = true := by
  interval_cases b <;> decide +kernel

theorem checkedRanks_882 {J : Set (Mono 882)} (hJ : SquareStaircase J) :
    checkFiniteRanks 882 = true := by
  apply checkFiniteRanks_of_order_blocks hJ (by decide)
  intro k hk high
  let b := (k-1)/18
  have hb : b < 7 := by dsimp [b]; omega
  refine ⟨1+18*b,18,by omega,by omega,?_,?_,orderBlocks_882 b hb⟩ <;>
    dsimp [b] <;> omega

end F4Support.SquareMQ
