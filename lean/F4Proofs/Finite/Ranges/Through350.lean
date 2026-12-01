import F4Proofs.Finite.Checks.FiniteRows

namespace F4Support.SquareMQ

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem firstHalf : RankCheckBlock 301 325 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem secondHalf : RankCheckBlock 326 350 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checkedRanks_through_350 : RankCheckBlock 301 350 :=
  RankCheckBlock.join firstHalf secondHalf

end F4Support.SquareMQ
