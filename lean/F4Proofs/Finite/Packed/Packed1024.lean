import F4Proofs.Finite.Ranges.Through768

namespace F4Support.SquareMQ.Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

private theorem block769 : Checked 769 800 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block801 : Checked 801 832 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block833 : Checked 833 864 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block865 : Checked 865 896 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block897 : Checked 897 928 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block929 : Checked 929 960 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block961 : Checked 961 992 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block993 : Checked 993 1024 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checked513_1024 : Checked 513 1024 :=
  checked513_768.join (block769.join (block801.join (block833.join (block865.join (block897.join (block929.join (block961.join block993)))))))

end F4Support.SquareMQ.Packed
