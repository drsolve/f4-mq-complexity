import F4Proofs.Finite.Packed.Packed2816

namespace F4Support.SquareMQ.Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

private theorem block2817 : Checked 2817 2848 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2849 : Checked 2849 2880 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2881 : Checked 2881 2912 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2913 : Checked 2913 2944 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2945 : Checked 2945 2976 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2977 : Checked 2977 3008 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3009 : Checked 3009 3040 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block3041 : Checked 3041 3072 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checked513_3072 : Checked 513 3072 :=
  checked513_2816.join (block2817.join (block2849.join (block2881.join (block2913.join (block2945.join (block2977.join (block3009.join block3041)))))))

end F4Support.SquareMQ.Packed
