import F4Proofs.Finite.Packed.Packed3840

namespace F4Support.SquareMQ.Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

private theorem block3841 : Checked 3841 3872 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3873 : Checked 3873 3904 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3905 : Checked 3905 3936 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3937 : Checked 3937 3968 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3969 : Checked 3969 4000 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block4001 : Checked 4001 4032 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checked3073_4032 : Checked 3073 4032 :=
  checked3073_3840.join (block3841.join (block3873.join (block3905.join (block3937.join (block3969.join block4001)))))

end F4Support.SquareMQ.Packed
