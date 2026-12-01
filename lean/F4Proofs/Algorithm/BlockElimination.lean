import Mathlib.Data.Matrix.Block

namespace F4Support
open Matrix

variable {K r g c : Type*} [Field K]
    [Fintype r] [DecidableEq r] [Fintype g] [DecidableEq g] 

/-- Eliminate every pair row against the reducer block. The matrix B may
have arbitrary rank, so zero and dependent rows are included. -/
theorem block_elimination (U : Matrix r r K) (V : Matrix r c K)
    (A : Matrix g r K) (B : Matrix g c K) [Invertible U] :
    fromBlocks (1 : Matrix r r K) 0 (-(A * ⅟U)) (1 : Matrix g g K) *
      fromBlocks U V A B = fromBlocks U V 0 (B - A * ⅟U * V) := by
  simp [fromBlocks_multiply, Matrix.mul_assoc, sub_eq_add_neg, add_comm]

/-- The row operation has an explicit inverse independently of the rank of
its lower block. This is the algebraic basis for preservation of row space. -/
theorem block_row_operation_inverse (X : Matrix g r K) :
    fromBlocks (1 : Matrix r r K) 0 X (1 : Matrix g g K) *
      fromBlocks (1 : Matrix r r K) 0 (-X) (1 : Matrix g g K) = 1 ∧
    fromBlocks (1 : Matrix r r K) 0 (-X) (1 : Matrix g g K) *
      fromBlocks (1 : Matrix r r K) 0 X (1 : Matrix g g K) = 1 := by
  constructor <;> simp [fromBlocks_multiply, fromBlocks_one]

/-- Invertible left operations preserve all linear combinations of rows. -/
theorem row_combinations_preserved (E F : Matrix r r K) (M : Matrix r c K)
    (hFE : F * E = 1) :
    Set.range (fun x => x ᵥ* (E * M)) = Set.range (fun x => x ᵥ* M) := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x ᵥ* E, vecMul_vecMul x E M⟩
  · rintro ⟨x, rfl⟩
    refine ⟨x ᵥ* F, ?_⟩
    change (x ᵥ* F) ᵥ* (E * M) = x ᵥ* M
    rw [← vecMul_vecMul, vecMul_vecMul x F E, hFE, vecMul_one]

/-- Full row-space equality for the Schur reduction, with all pair rows. -/
theorem block_row_space (U : Matrix r r K) (V : Matrix r c K)
    (A : Matrix g r K) (B : Matrix g c K) [Invertible U] :
    Set.range (fun x => x ᵥ* fromBlocks U V 0 (B - A * ⅟U * V)) =
      Set.range (fun x => x ᵥ* fromBlocks U V A B) := by
  rw [← block_elimination U V A B]
  apply row_combinations_preserved _ (fromBlocks 1 0 (A * ⅟U) 1)
  exact (block_row_operation_inverse (A * ⅟U)).1

end F4Support
