import F4Proofs.Finite.Packed.Packed1536

namespace F4Support.SquareMQ.Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

private theorem block1537 : Checked 1537 1568 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1569 : Checked 1569 1600 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1601 : Checked 1601 1632 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1633 : Checked 1633 1664 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1665 : Checked 1665 1696 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1697 : Checked 1697 1728 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1729 : Checked 1729 1760 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1761 : Checked 1761 1792 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checked513_1792 : Checked 513 1792 :=
  checked513_1536.join (block1537.join (block1569.join (block1601.join (block1633.join (block1665.join (block1697.join (block1729.join block1761)))))))

end F4Support.SquareMQ.Packed
