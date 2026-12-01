import F4Proofs.Finite.Packed.Packed1280

namespace F4Support.SquareMQ.Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

private theorem block1281 : Checked 1281 1312 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1313 : Checked 1313 1344 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1345 : Checked 1345 1376 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1377 : Checked 1377 1408 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1409 : Checked 1409 1440 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1441 : Checked 1441 1472 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1473 : Checked 1473 1504 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block1505 : Checked 1505 1536 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

theorem checked513_1536 : Checked 513 1536 :=
  checked513_1280.join (block1281.join (block1313.join (block1345.join (block1377.join (block1409.join (block1441.join (block1473.join block1505)))))))

end F4Support.SquareMQ.Packed
