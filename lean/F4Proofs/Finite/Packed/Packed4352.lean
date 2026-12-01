import F4Proofs.Finite.Checks.PackedRanks

namespace F4Support.SquareMQ.Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

private theorem block4225 : Checked 4225 4256 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block4257 : Checked 4257 4288 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block4289 : Checked 4289 4320 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block4321 : Checked 4321 4352 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checked4225_4352 : Checked 4225 4352 :=
  block4225.join (block4257.join (block4289.join block4321))

end F4Support.SquareMQ.Packed
