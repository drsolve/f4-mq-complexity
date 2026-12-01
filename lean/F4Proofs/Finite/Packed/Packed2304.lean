import F4Proofs.Finite.Packed.Packed2048

namespace F4Support.SquareMQ.Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

private theorem block2049 : Checked 2049 2080 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2081 : Checked 2081 2112 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2113 : Checked 2113 2144 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2145 : Checked 2145 2176 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2177 : Checked 2177 2208 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2209 : Checked 2209 2240 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2241 : Checked 2241 2272 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2273 : Checked 2273 2304 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checked513_2304 : Checked 513 2304 :=
  checked513_2048.join (block2049.join (block2081.join (block2113.join (block2145.join (block2177.join (block2209.join (block2241.join block2273)))))))

end F4Support.SquareMQ.Packed
