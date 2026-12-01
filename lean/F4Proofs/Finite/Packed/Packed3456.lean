import F4Proofs.Finite.Packed.Packed3264

namespace F4Support.SquareMQ.Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

private theorem block3265 : Checked 3265 3296 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3297 : Checked 3297 3328 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3329 : Checked 3329 3360 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3361 : Checked 3361 3392 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3393 : Checked 3393 3424 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3425 : Checked 3425 3456 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checked3073_3456 : Checked 3073 3456 :=
  checked3073_3264.join (block3265.join (block3297.join (block3329.join (block3361.join (block3393.join block3425)))))

end F4Support.SquareMQ.Packed
