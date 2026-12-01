import F4Proofs.Affine.AffineReturnTrace
import F4Proofs.Algorithm.BlockElimination

namespace F4Support.AffineReturns

open Matrix
variable {K : Type*} [Field K] {r : ℕ}

private theorem decode_product {ι κ ν W : Type*} [Fintype κ] [AddCommGroup W] [Module K W]
    (decode : (ν → K) →ₗ[K] W) (A : Matrix ι κ K) (B : Matrix κ ν K) (i : ι) :
    decode ((A * B) i) = ∑ j, A i j • decode (B j) := by
  have eq : (A * B) i = ∑ j, A i j • B j := by
    ext c
    simp [Matrix.mul_apply, Finset.sum_apply]
  simp [eq]

/-- Build a polynomial return step from the coefficient blocks of a batch.
The two linear maps interpret pivot and residual columns as polynomials.
The clearing coefficients are computed from the invertible pivot block. -/
noncomputable def ReturnReduction.ofSchurBlock {F : Fin (r+1) → Poly K r} {t : ℕ}
    {old newRows : List (Poly K r)} {n : ℕ} {c : Type*}
    (U : Matrix (Fin n) (Fin n) K) [Invertible U] (V : Matrix (Fin n) c K)
    (A : Matrix (Fin r × Fin old.length) (Fin n) K)
    (B : Matrix (Fin r × Fin old.length) c K)
    (left : (Fin n → K) →ₗ[K] Poly K r) (right : (c → K) →ₗ[K] Poly K r)
    (reducer multiplier : Fin n → Poly K r) (degree : Fin n → ℕ)
    (cert : ∀ i, reducer i ∈ certificates F (degree i))
    (budget : ∀ i, degree i + (multiplier i).totalDegree ≤ t)
    (top : ∀ i, left (U i) + right (V i) = multiplier i * reducer i)
    (bottom : ∀ p : Fin r × Fin old.length,
      left (A p) + right (B p) = MvPolynomial.X p.1 * old.get p.2)
    (echelon : Submodule.span K (Set.range newRows.get) =
      Submodule.span K (Set.range (fun p => right ((B - A * ⅟U * V) p)))) :
    ReturnReduction F t old newRows := by
  refine ⟨n,reducer,multiplier,degree,cert,budget,A * ⅟U, echelon.trans ?_⟩
  congr 1
  apply congrArg Set.range
  funext p
  let C := A * ⅟U
  have clears : C * U = A := by simp [C, Matrix.mul_assoc]
  have hleft := decode_product left C U p
  rw [clears] at hleft
  change right (B p - (C * V) p) = _
  rw [map_sub, decode_product, ← bottom]
  simp_rw [← top, smul_add]
  rw [Finset.sum_add_distrib, ← hleft]
  abel

end F4Support.AffineReturns
