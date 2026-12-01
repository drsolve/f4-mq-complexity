import F4Proofs.Finite.Packed.Packed4864

namespace F4Support.SquareMQ.Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

private theorem block4865 : Checked 4865 4896 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block4897 : Checked 4897 4928 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block4929 : Checked 4929 4960 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block4961 : Checked 4961 4992 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block4993 : Checked 4993 4999 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checked4225_4999 : Checked 4225 4999 :=
  checked4225_4864.join (block4865.join (block4897.join (block4929.join (block4961.join block4993))))

end F4Support.SquareMQ.Packed
