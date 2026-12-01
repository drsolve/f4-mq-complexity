import F4Proofs.Finite.Packed.Packed4032

namespace F4Support.SquareMQ.Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

private theorem block4033 : Checked 4033 4064 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block4065 : Checked 4065 4096 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block4097 : Checked 4097 4128 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block4129 : Checked 4129 4160 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block4161 : Checked 4161 4192 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block4193 : Checked 4193 4224 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checked3073_4224 : Checked 3073 4224 :=
  checked3073_4032.join (block4033.join (block4065.join (block4097.join (block4129.join (block4161.join block4193)))))

end F4Support.SquareMQ.Packed
