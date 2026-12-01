import F4Proofs.Affine.ReturnCoordinates

namespace F4Support.AffineReturns
open MvPolynomial Finset DegreeCompletion Pairs
variable {K : Type*} [Field K] {r b : ℕ}

/-- One Schur return with surviving coordinates of degree at most b. The
output rank, uniform degree, and certificate budget are conclusions; the
input class span supplies the inductive kernel hypothesis. -/
theorem ReturnReduction.layer_step {F : Fin (r+1) → Poly K r} (A : ReturnHypotheses F)
    (low : 2*(b+1) ≤ r+1) (S : Submodule K (Poly K r))
    (separate : ∀ d ≤ b, ∀ p ∈ S, p ∈ certificates F d → p = 0)
    {old rows : List (Poly K r)} (M : ReturnReduction F (r+1-(b+1)+1) old rows)
    (oldFit : ∀ p ∈ old, p.totalDegree ≤ r+1-(b+1))
    (oldKernel : rowClasses F _ old oldFit = LinearMap.ker (nextZ F (r+1-(b+1))))
    (inside : ∀ p ∈ rows, p ∈ S) (small : ∀ p ∈ rows, p.totalDegree ≤ b)
    (m : MonomialOrder (Fin r)) (monic : ∀ i, m.Monic (rows.get i))
    (unique : Function.Injective (fun i => m.degree (rows.get i))) :
    rowClasses F (r+1-b) rows (fun p hp => (small p hp).trans (by omega)) =
      LinearMap.ker (nextZ F (r+1-b)) ∧ rows.length = layer (r+1) b ∧
    ∀ p ∈ Submodule.span K (Set.range rows.get), p ≠ 0 →
      p.totalDegree = b ∧ ∀ d, p ∈ certificates F d ↔ r+1-b+1 ≤ d := by
  let t := r+1-b
  have eqt : r+1-(b+1)+1 = t := by dsimp [t]; omega
  have fit (p) (hp : p ∈ rows) : p.totalDegree ≤ t := (small p hp).trans (by dsimp [t]; omega)
  have kernel : rowClasses F t rows fit = LinearMap.ker (nextZ F t) := by
    have transport := M.class_step oldFit (fun p hp => (small p hp).trans (by omega))
    rw [oldKernel,A.generate _ (by omega) (by omega)] at transport
    let P := fun j => ∀ h : ∀ p ∈ rows, p.totalDegree ≤ j, rowClasses F j rows h = LinearMap.ker (nextZ F j)
    have raw : P (r+1-(b+1)+1) := fun _ => transport
    exact (Eq.mp (congrArg P eqt) raw) fit
  have degrees := return_layer_degrees A S (show 2*b ≤ r+1 by omega) separate rows inside small kernel.le
  have independent := independent_of_distinct_monic_heads rows.get monic unique
  let v := fun i => atDegree F t (rows.get i) (fit _ (List.get_mem ..))
  have classes : LinearIndependent K v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c zero
    apply Fintype.linearIndependent_iff.mp independent
    let p := ∑ i, c i • rows.get i
    change p = 0
    by_contra nz
    have hit : p ∈ Submodule.span K (Set.range rows.get) :=
      Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
    have z := congrArg (piece F t).subtype zero
    have cert : p ∈ certificates F t := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change (certificates F t).mkQ p = 0
      simp only [map_sum,map_smul,map_zero] at z
      simpa only [p,map_sum,map_smul] using (show ∑ i, c i • (certificates F t).mkQ (rows.get i) = 0 from z)
    have := ((degrees p hit nz).2 t).mp cert
    dsimp [t] at this
    omega
  have dim := finrank_span_eq_card classes
  change Module.finrank K (rowClasses F t rows fit) = _ at dim
  rw [kernel, upper_kernel_size A t (by dsimp [t]; omega) (by dsimp [t]; omega),
      Fintype.card_fin] at dim
  rw [show r+1-t = b by dsimp [t]; omega] at dim
  exact ⟨kernel,dim.symm,degrees⟩

end F4Support.AffineReturns
