import F4Proofs.Finite.Ranges.Through350

namespace F4Support.SquareMQ

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem firstHalf : RankCheckBlock 351 375 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem secondHalf : RankCheckBlock 376 400 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checkedRanks_through_400 : RankCheckBlock 301 400 :=
  RankCheckBlock.join checkedRanks_through_350 (RankCheckBlock.join firstHalf secondHalf)

end F4Support.SquareMQ
