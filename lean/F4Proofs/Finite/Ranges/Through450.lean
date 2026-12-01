import F4Proofs.Finite.Ranges.Through400

namespace F4Support.SquareMQ

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem firstHalf : RankCheckBlock 401 425 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem secondHalf : RankCheckBlock 426 450 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checkedRanks_through_450 : RankCheckBlock 301 450 :=
  RankCheckBlock.join checkedRanks_through_400 (RankCheckBlock.join firstHalf secondHalf)

end F4Support.SquareMQ
