import F4Proofs.Finite.Packed.Packed4608

namespace F4Support.SquareMQ.Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

private theorem block4609 : Checked 4609 4640 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block4641 : Checked 4641 4672 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block4673 : Checked 4673 4704 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block4705 : Checked 4705 4736 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checked4225_4736 : Checked 4225 4736 :=
  checked4225_4608.join (block4609.join (block4641.join (block4673.join block4705)))

end F4Support.SquareMQ.Packed
