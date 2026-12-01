import F4Proofs.Finite.Packed.Packed1792

namespace F4Support.SquareMQ.Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

private theorem block1793 : Checked 1793 1824 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1825 : Checked 1825 1856 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1857 : Checked 1857 1888 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1889 : Checked 1889 1920 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1921 : Checked 1921 1952 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1953 : Checked 1953 1984 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1985 : Checked 1985 2016 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block2017 : Checked 2017 2048 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checked513_2048 : Checked 513 2048 :=
  checked513_1792.join (block1793.join (block1825.join (block1857.join (block1889.join (block1921.join (block1953.join (block1985.join block2017)))))))

end F4Support.SquareMQ.Packed
