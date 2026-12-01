import F4Proofs.Homogeneous.DegreeCompletion
import F4Proofs.Homogeneous.HomogeneousRows

namespace F4Support.DegreeCompletion

open MvPolynomial

variable {K V ι σ : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Replace each echelon row by any matrix row with the same normalized pivot.
This preserves every initial segment of the echelon span. In F4 the replacement
is the preprocessing multiple at an old pivot and the echelon row at a new one. -/
theorem replace_pivots (row alt : ι → V) (head : ι → ℕ) (coeff : ℕ → V →ₗ[K] K)
    (unique : Function.Injective head) (monic : ∀ i, coeff (head i) (row i) = 1)
    (tri : ∀ i k, head i < k → coeff k (row i) = 0)
    (altMonic : ∀ i, coeff (head i) (alt i) = 1)
    (altTri : ∀ i k, head i < k → coeff k (alt i) = 0)
    (bound : ℕ) (fits : ∀ i, head i < bound)
    (inMatrix : ∀ i, alt i ∈ below (K := K) row head bound) (k : ℕ) :
    below (K := K) row head k ≤ below (K := K) alt head k := by
  induction k with
  | zero => simp [below]
  | succ k ih =>
    have grow : below (K := K) alt head k ≤ below (K := K) alt head (k+1) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact Submodule.subset_span ⟨i,by omega,rfl⟩
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have old (h : head i < k) : row i ∈ below (K := K) row head k :=
      Submodule.subset_span ⟨i,h,rfl⟩
    by_cases h : head i < k
    · exact grow (ih (old h))
    have eq : head i = k := by omega
    have diff : row i - alt i ∈ below (K := K) row head k := by
      apply echelon_lower row head coeff unique monic tri
        ((below (K := K) row head bound).sub_mem (Submodule.subset_span ⟨i,fits i,rfl⟩) (inMatrix i))
      intro l hl
      rw [map_sub,sub_eq_zero]
      rcases hl.eq_or_lt with rfl | lt
      · rw [← eq, monic, altMonic]
      · rw [tri i l (eq ▸ lt), altTri i l (eq ▸ lt)]
    have mem := (below (K := K) alt head (k+1)).add_mem (grow (ih diff))
      (Submodule.subset_span ⟨i,hi,rfl⟩ : alt i ∈ below (K := K) alt head (k+1))
    rw [sub_add_cancel] at mem
    exact mem

abbrev Label (σ K : Type*) [Field K] := (σ →₀ ℕ) × MvPolynomial σ K

/-- Read the matrix after symbolic preprocessing and ordinary echelonization.
A reducible pivot carries its preprocessing multiple; at all other pivots
the echelon row is inserted verbatim. -/
structure EchelonBatch (m : MonomialOrder σ) (G : Set (Label σ K)) (d : ℕ) (ι : Type*) where
  row : ι → MvPolynomial σ K
  pivot : ι → σ →₀ ℕ
  degree : ∀ i, (pivot i).degree = d
  column : (σ →₀ ℕ) → ℕ
  ordered : ∀ {u v}, u.degree = d → v.degree = d →
    column u < column v → m.toSyn u < m.toSyn v
  coeff : ℕ → MvPolynomial σ K →ₗ[K] K
  distinct : Function.Injective (fun i => column (pivot i))
  bound : ℕ
  fits : ∀ i, column (pivot i) < bound
  monic : ∀ i, coeff (column (pivot i)) (row i) = 1
  triangular : ∀ i k, column (pivot i) < k → coeff k (row i) = 0
  preprocess : ∀ i, (∃ g ∈ G, g.1 ≤ pivot i) →
    ∃ g ∈ G, ∃ a : σ →₀ ℕ, a + g.1 = pivot i ∧
      let v := monomial a 1 * g.2
      v ∈ below (K := K) row (fun j => column (pivot j)) bound ∧
      coeff (column (pivot i)) v = 1 ∧ ∀ k, column (pivot i) < k → coeff k v = 0

namespace EchelonBatch
variable {m : MonomialOrder σ} {G : Set (Label σ K)} {d : ℕ}
variable (B : EchelonBatch m G d ι)

def retained : Set (Label σ K) :=
  {p | ∃ i, (¬ ∃ g ∈ G, g.1 ≤ B.pivot i) ∧ (B.pivot i, B.row i) = p}

/-- Selected monic halves cancel at the lcm. All rows used to express their
difference are now explicitly multiples of old generators or retained rows. -/
theorem selected_difference (T : σ →₀ ℕ) (degree : T.degree = d)
    (x y : MvPolynomial σ K)
    (hx : x ∈ below (K := K) B.row (fun i => B.column (B.pivot i)) B.bound)
    (hy : y ∈ below (K := K) B.row (fun i => B.column (B.pivot i)) B.bound)
    (equal : B.coeff (B.column T) x = B.coeff (B.column T) y)
    (above : ∀ l, B.column T < l → B.coeff l x = 0 ∧ B.coeff l y = 0) :
    x-y ∈ lowerMultiples m (G ∪ B.retained) T := by
  classical
  let h := fun i => B.column (B.pivot i)
  let space := below (K := K) B.row h B.bound
  have pick (i : ι) : ∃ v ∈ space, B.coeff (h i) v = 1 ∧
      (∀ k, h i < k → B.coeff k v = 0) ∧
      ∃ g ∈ G ∪ B.retained, ∃ a : σ →₀ ℕ, a + g.1 = B.pivot i ∧ monomial a 1 * g.2 = v := by
    by_cases old : ∃ g ∈ G, g.1 ≤ B.pivot i
    · obtain ⟨g,hg,a,eq,mem,one,tri⟩ := B.preprocess i old
      exact ⟨_,mem,one,tri,g,Or.inl hg,a,eq,rfl⟩
    · refine ⟨B.row i,Submodule.subset_span ⟨i,B.fits i,rfl⟩,B.monic i,B.triangular i,
        (B.pivot i,B.row i),Or.inr ⟨i,old,rfl⟩,0,zero_add _,?_⟩
      simp
  choose alt mem one tri g hg a ha hv using pick
  apply processed_difference_of_echelon B.row h B.coeff B.distinct B.monic B.triangular
    hx hy equal above
  intro i lt
  have lower := replace_pivots B.row alt h B.coeff B.distinct B.monic B.triangular one tri
    B.bound B.fits mem (B.column T)
  apply (show below (K := K) alt h (B.column T) ≤ lowerMultiples m (G ∪ B.retained) T from ?_)
    (lower (Submodule.subset_span ⟨i,lt,rfl⟩))
  apply Submodule.span_le.mpr
  rintro _ ⟨j,lj,rfl⟩
  apply Submodule.subset_span
  exact ⟨g j,hg j,a j,ha j ▸ (B.degree j).trans degree.symm,
    ha j ▸ B.ordered (B.degree j) degree lj,hv j⟩

end EchelonBatch
end F4Support.DegreeCompletion
