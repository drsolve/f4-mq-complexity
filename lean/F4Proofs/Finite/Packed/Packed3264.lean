import F4Proofs.Finite.Checks.PackedRanks

namespace F4Support.SquareMQ.Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

private theorem block3073 : Checked 3073 3104 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3105 : Checked 3105 3136 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3137 : Checked 3137 3168 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3169 : Checked 3169 3200 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3201 : Checked 3201 3232 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3233 : Checked 3233 3264 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checked3073_3264 : Checked 3073 3264 :=
  block3073.join (block3105.join (block3137.join (block3169.join (block3201.join block3233))))

end F4Support.SquareMQ.Packed
