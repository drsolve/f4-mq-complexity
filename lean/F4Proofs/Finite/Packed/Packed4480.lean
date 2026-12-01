import F4Proofs.Finite.Packed.Packed4352

namespace F4Support.SquareMQ.Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

private theorem block4353 : Checked 4353 4384 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block4385 : Checked 4385 4416 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block4417 : Checked 4417 4448 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block4449 : Checked 4449 4480 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checked4225_4480 : Checked 4225 4480 :=
  checked4225_4352.join (block4353.join (block4385.join (block4417.join block4449)))

end F4Support.SquareMQ.Packed
