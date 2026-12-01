import F4Proofs.Finite.Packed.Packed2560

namespace F4Support.SquareMQ.Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

private theorem block2561 : Checked 2561 2592 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2593 : Checked 2593 2624 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2625 : Checked 2625 2656 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2657 : Checked 2657 2688 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2689 : Checked 2689 2720 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2721 : Checked 2721 2752 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2753 : Checked 2753 2784 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2785 : Checked 2785 2816 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checked513_2816 : Checked 513 2816 :=
  checked513_2560.join (block2561.join (block2593.join (block2625.join (block2657.join (block2689.join (block2721.join (block2753.join block2785)))))))

end F4Support.SquareMQ.Packed
