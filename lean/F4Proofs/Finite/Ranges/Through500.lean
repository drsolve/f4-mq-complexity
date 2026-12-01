import F4Proofs.Finite.Ranges.Through450

namespace F4Support.SquareMQ

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem firstHalf : RankCheckBlock 451 475 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem secondHalf : RankCheckBlock 476 500 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checkedRanks_through_500 : RankCheckBlock 301 500 :=
  RankCheckBlock.join checkedRanks_through_450 (RankCheckBlock.join firstHalf secondHalf)

end F4Support.SquareMQ
