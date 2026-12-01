import F4Proofs.Affine.AffineReturnSequence

namespace F4Support.AffineReturns

open Finset MvPolynomial
variable {K : Type*} [Field K] {r : ℕ}

/-- The polynomial rows of a completed return matrix. Reducer multiples
are common to the matrix; their linear coefficients can vary by extra row. -/
structure ReturnReduction (F : Fin (r+1) → Poly K r) (t : ℕ)
    (old newRows : List (Poly K r)) where
  count : ℕ
  reducer : Fin count → Poly K r
  multiplier : Fin count → Poly K r
  degree : Fin count → ℕ
  cert : ∀ i, reducer i ∈ certificates F (degree i)
  budget : ∀ i, degree i + (multiplier i).totalDegree ≤ t
  coeff : (Fin r × Fin old.length) → Fin count → K
  echelon : Submodule.span K (Set.range newRows.get) =
    Submodule.span K (Set.range (fun p : Fin r × Fin old.length =>
      X p.1 * old.get p.2 - ∑ i, coeff p i • (multiplier i * reducer i)))

/-- The class span of the retained polynomial rows in one certificate degree. -/
noncomputable def rowClasses (F : Fin (r+1) → Poly K r) (a : ℕ) (L : List (Poly K r))
    (fits : ∀ p ∈ L, p.totalDegree ≤ a) : Submodule K (piece F a) :=
  Submodule.span K (Set.range (fun i : Fin L.length => atDegree F a (L.get i)
    (fits _ (List.get_mem ..))))

private theorem mapped_span_range {U V : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] {ι : Type*} (f : U →ₗ[K] V) (v : ι → U) :
    (Submodule.span K (Set.range v)).map f = Submodule.span K (Set.range (fun i => f (v i))) := by
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,rfl⟩

/-- Schur clearing and ordinary echelon extraction propagate the class
span exactly, even with dependent extra rows or zero reductions. -/
theorem ReturnReduction.class_step {F : Fin (r+1) → Poly K r} {a : ℕ}
    {old newRows : List (Poly K r)} (M : ReturnReduction F (a+1) old newRows)
    (oldFit : ∀ p ∈ old, p.totalDegree ≤ a) (newFit : ∀ p ∈ newRows, p.totalDegree ≤ a+1) :
    rowClasses F (a+1) newRows newFit = ⨆ i, (rowClasses F a old oldFit).map (mulVariable F a i) := by
  let g := fun i : Fin old.length => atDegree F a (old.get i) (oldFit _ (List.get_mem ..))
  let newG := fun i : Fin newRows.length => atDegree F (a+1) (newRows.get i) (newFit _ (List.get_mem ..))
  let prodG := fun p : Fin r × Fin old.length => mulVariable F a p.1 (g p.2)
  rw [← variable_products_span (mulVariable F a) g _ (show Submodule.span K (Set.range g) =
    rowClasses F a old oldFit from rfl)]
  change Submodule.span K (Set.range newG) = Submodule.span K (Set.range prodG)
  apply (Submodule.map_injective_of_injective (piece F (a+1)).subtype_injective)
  rw [mapped_span_range,mapped_span_range]
  have mapped := congrArg (Submodule.map (certificates F (a+1)).mkQ) M.echelon
  rw [mapped_span_range,mapped_span_range] at mapped
  change Submodule.span K (Set.range (fun i => (certificates F (a+1)).mkQ (newRows.get i))) = _
  rw [mapped]
  congr 1
  apply congrArg Set.range
  funext p
  exact clear_certified_reducers F (a+1) _ M.multiplier M.reducer (M.coeff p) M.degree M.cert M.budget

/-- Induction along a trace of polynomial Schur blocks. Only the first
kernel is initialized; later kernel spans and all later ranks are derived
from actual polynomial row equations, without a rank hypothesis per batch. -/
theorem polynomial_trace_ranks {F : Fin (r+1) → Poly K r} (H : ReturnHypotheses F)
    (rows : ℕ → List (Poly K r))
    (fits : ∀ j p, p ∈ rows j → p.totalDegree ≤ (r+1)-(r+1)/2+j)
    (opening : rowClasses F ((r+1)-(r+1)/2) (rows 0) (fits 0) =
      LinearMap.ker (nextZ F ((r+1)-(r+1)/2)))
    (matrix : ∀ j < (r+1)/2, ReturnReduction F ((r+1)-(r+1)/2+j+1) (rows j) (rows (j+1)))
    (j : ℕ) (bound : j ≤ (r+1)/2) :
    let C := rowClasses F ((r+1)-(r+1)/2+j) (rows j) (fits j)
    C = LinearMap.ker (nextZ F ((r+1)-(r+1)/2+j)) ∧
      Module.finrank K C = layer (r+1) ((r+1)/2-j) := by
  have actual : rowClasses F ((r+1)-(r+1)/2+j) (rows j) (fits j) =
      returnClasses F ((r+1)-(r+1)/2) j := by
    induction j with
    | zero => exact opening
    | succ j ih =>
      refine ((matrix j (by omega)).class_step (fits j) (fits (j+1))).trans ?_
      rw [ih (by omega)]
      rfl
  dsimp only
  rw [actual]
  exact ⟨returnClasses_eq_kernel H j bound,return_class_ranks H j bound⟩

/-- The final input certificate in the manuscript's original formulation,
using degrees of the individual polynomial products. -/
theorem minimum_constant_representation {F : Fin (r+1) → Poly K r}
    (H : ReturnHypotheses F) (quadrics : ∀ i, (F i).totalDegree = 2) (a : ℕ) :
    (∃ c : Fin (r+1) → Poly K r,
      (∀ i, (c i * F i).totalDegree ≤ a) ∧ ∑ i, c i * F i = 1) ↔ r+2 ≤ a := by
  rw [← certificate_iff_representation quadrics]
  exact final_constant_degree H a

end F4Support.AffineReturns
