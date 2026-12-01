import F4Proofs.Finite.Packed.Packed4480

namespace F4Support.SquareMQ.Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

private theorem block4481 : Checked 4481 4512 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block4513 : Checked 4513 4544 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block4545 : Checked 4545 4576 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block4577 : Checked 4577 4608 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checked4225_4608 : Checked 4225 4608 :=
  checked4225_4480.join (block4481.join (block4513.join (block4545.join block4577)))

end F4Support.SquareMQ.Packed
