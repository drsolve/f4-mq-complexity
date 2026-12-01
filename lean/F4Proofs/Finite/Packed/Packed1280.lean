import F4Proofs.Finite.Packed.Packed1024

namespace F4Support.SquareMQ.Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

private theorem block1025 : Checked 1025 1056 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1057 : Checked 1057 1088 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1089 : Checked 1089 1120 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1121 : Checked 1121 1152 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1153 : Checked 1153 1184 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1185 : Checked 1185 1216 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1217 : Checked 1217 1248 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1249 : Checked 1249 1280 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checked513_1280 : Checked 513 1280 :=
  checked513_1024.join (block1025.join (block1057.join (block1089.join (block1121.join (block1153.join (block1185.join (block1217.join block1249)))))))

end F4Support.SquareMQ.Packed
