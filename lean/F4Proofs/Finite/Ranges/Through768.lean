import F4Proofs.Finite.Checks.PackedRanks

namespace F4Support.SquareMQ.Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

private theorem block513 : Checked 513 544 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block545 : Checked 545 576 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block577 : Checked 577 608 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block609 : Checked 609 640 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block641 : Checked 641 672 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block673 : Checked 673 704 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block705 : Checked 705 736 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block737 : Checked 737 768 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checked513_768 : Checked 513 768 :=
  block513.join (block545.join (block577.join (block609.join (block641.join (block673.join (block705.join block737))))))

end F4Support.SquareMQ.Packed
