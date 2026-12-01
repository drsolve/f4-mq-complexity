import F4Proofs.Finite.Packed.Packed4736

namespace F4Support.SquareMQ.Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

private theorem block4737 : Checked 4737 4768 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block4769 : Checked 4769 4800 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block4801 : Checked 4801 4832 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block4833 : Checked 4833 4864 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checked4225_4864 : Checked 4225 4864 :=
  checked4225_4736.join (block4737.join (block4769.join (block4801.join block4833)))

end F4Support.SquareMQ.Packed
