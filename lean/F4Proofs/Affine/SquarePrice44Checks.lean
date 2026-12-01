import F4Proofs.Affine.SquarePrice44Data

namespace F4Support.AffineReturns.SquareReplay.PriceEval44

open Finset PriceEval

private theorem table_sizes : learningData.size = 44 ∧ replayData.size = 44 := by decide +kernel

def sample (aff : Bool) (j : Fin 44) : PriceWitness :=
  if aff then replayData[j.val]'(by rw [table_sizes.2]; exact j.isLt)
  else learningData[j.val]'(by rw [table_sizes.1]; exact j.isLt)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem roots_valid : ∀ (aff : Bool) (j : Fin 44), (sample aff j).Valid := by decide +kernel

theorem input_valid : RootOK 44 inputRoot := by decide +kernel

def totalBound (e : ℕ) :=
  (Nat.choose 45 2 + Nat.choose 46 2)*44*(inputRoot+e) +
    (∑ j : Fin 44, (sample false j).bound e) + ∑ j : Fin 44, (sample true j).bound e

-- The upper comparison also bounds the cost by the displayed power of two.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem endpoints :
    scale^1000*2^128964 < (totalBound 0)^1000 ∧
    (totalBound 1)^1000 < scale^1000*2^128965 := by decide +kernel

/-- All eight integer budget fields agree with the application at each of
the 44 non-input degrees in both stages. This bulk reduction uses the compiler. -/
theorem budgets_agree : ∀ (aff : Bool) (j : Fin 44),
    budget 43 aff (j.val+3) = (sample aff j).row := by native_decide

end F4Support.AffineReturns.SquareReplay.PriceEval44
