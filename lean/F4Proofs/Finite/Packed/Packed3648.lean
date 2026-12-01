import F4Proofs.Finite.Packed.Packed3456

namespace F4Support.SquareMQ.Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

private theorem block3457 : Checked 3457 3488 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3489 : Checked 3489 3520 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3521 : Checked 3521 3552 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3553 : Checked 3553 3584 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3585 : Checked 3585 3616 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3617 : Checked 3617 3648 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checked3073_3648 : Checked 3073 3648 :=
  checked3073_3456.join (block3457.join (block3489.join (block3521.join (block3553.join (block3585.join block3617)))))

end F4Support.SquareMQ.Packed
