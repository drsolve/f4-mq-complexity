import F4Proofs.Finite.Packed.Packed2304

namespace F4Support.SquareMQ.Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

private theorem block2305 : Checked 2305 2336 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2337 : Checked 2337 2368 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2369 : Checked 2369 2400 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2401 : Checked 2401 2432 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2433 : Checked 2433 2464 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2465 : Checked 2465 2496 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2497 : Checked 2497 2528 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2529 : Checked 2529 2560 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checked513_2560 : Checked 513 2560 :=
  checked513_2304.join (block2305.join (block2337.join (block2369.join (block2401.join (block2433.join (block2465.join (block2497.join block2529)))))))

end F4Support.SquareMQ.Packed
