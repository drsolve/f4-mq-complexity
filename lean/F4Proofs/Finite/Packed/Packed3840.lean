import F4Proofs.Finite.Packed.Packed3648

namespace F4Support.SquareMQ.Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

private theorem block3649 : Checked 3649 3680 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3681 : Checked 3681 3712 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3713 : Checked 3713 3744 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3745 : Checked 3745 3776 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3777 : Checked 3777 3808 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3809 : Checked 3809 3840 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checked3073_3840 : Checked 3073 3840 :=
  checked3073_3648.join (block3649.join (block3681.join (block3713.join (block3745.join (block3777.join block3809)))))

end F4Support.SquareMQ.Packed
