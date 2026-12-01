import F4Proofs.Affine.SquarePrice45Data

namespace F4Support.AffineReturns.SquareReplay.PriceEval

open Finset

private theorem table_sizes : learningData.size = 45 ∧ replayData.size = 45 := by decide +kernel

def sample (aff : Bool) (j : Fin 45) : PriceWitness :=
  if aff then replayData[j.val]'(by rw [table_sizes.2]; exact j.isLt)
  else learningData[j.val]'(by rw [table_sizes.1]; exact j.isLt)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem roots_valid : ∀ (aff : Bool) (j : Fin 45), (sample aff j).Valid := by decide +kernel

theorem input_valid : RootOK 45 inputRoot := by decide +kernel

def totalBound (e : ℕ) :=
  (Nat.choose 46 2 + Nat.choose 47 2)*45*(inputRoot+e) +
    (∑ j : Fin 45, (sample false j).bound e) + ∑ j : Fin 45, (sample true j).bound e

-- The upper comparison also bounds the cost by the displayed power of two.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem endpoints :
    scale^1000*2^131979 < (totalBound 0)^1000 ∧
    (totalBound 1)^1000 < scale^1000*2^131980 := by decide +kernel

/-- All eight integer budget fields agree with the application at each of
the 45 non-input degrees in both stages. This bulk reduction uses the compiler. -/
theorem budgets_agree : ∀ (aff : Bool) (j : Fin 45),
    budget 44 aff (j.val+3) = (sample aff j).row := by native_decide

end F4Support.AffineReturns.SquareReplay.PriceEval
