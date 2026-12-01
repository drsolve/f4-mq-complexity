import F4Proofs.Homogeneous.BatchReduction
import F4Proofs.Affine.AffineHomogenization
import Mathlib.RingTheory.MvPolynomial.MonomialOrder

namespace F4Support.DegreeCompletion

open MvPolynomial AffineReturns Finset

variable {K : Type*} [Field K] {r n : ℕ}
abbrev Exp (r : ℕ) := Fin r →₀ ℕ

/-- Column numbering on one homogeneous slice; absent indices read as zero. -/
structure SliceColumns (m : MonomialOrder (Fin r)) (d : ℕ) where
  index : Exp r → ℕ
  read : ℕ → Option (Exp r)
  atIndex : ∀ T, T.degree = d → read (index T) = some T
  ofRead : ∀ {k T}, read k = some T → index T = k ∧ T.degree = d
  ordered : ∀ {u v}, u.degree = d → v.degree = d →
    index u < index v → m.toSyn u < m.toSyn v

variable {m : MonomialOrder (Fin r)} {d : ℕ}

noncomputable def SliceColumns.coordinate (C : SliceColumns m d) (k : ℕ) :
    MvPolynomial (Fin r) K →ₗ[K] K :=
  match C.read k with
  | none => 0
  | some T => lcoeff K T

theorem normalized_at (C : SliceColumns m d) {f : MvPolynomial (Fin r) K}
    {T : Exp r} (hT : T.degree = d) (head : m.degree f = T) (one : m.Monic f) :
    C.coordinate (C.index T) f = 1 ∧ ∀ k, C.index T < k → C.coordinate k f = 0 := by
  constructor
  · simp only [SliceColumns.coordinate,C.atIndex T hT,lcoeff_apply]
    exact head ▸ one.coeff_degree
  · intro k lt
    cases h : C.read k with
    | none => simp [SliceColumns.coordinate,h]
    | some v =>
      obtain ⟨eq,dv⟩ := C.ofRead h
      exact (show C.coordinate k f = coeff v f by simp [SliceColumns.coordinate,h]).trans
        (m.coeff_eq_zero_of_lt (head ▸ C.ordered hT dv (eq ▸ lt)))

variable (m) (F : Fin n → MvPolynomial (Fin r) K) (seed : Set (MvPolynomial (Fin r) K))

abbrev presentColumn (T : Exp r) : Prop :=
  PreColumn (fun i => (m.degree (F i) : Mono r))
    (fun i u => ∃ a ∈ (F i).support, (a : Mono r) = u)
    (fun u => ∃ f ∈ seed, ∃ a ∈ f.support, (a : Mono r) = u) T

noncomputable def halfRow (f : MvPolynomial (Fin r) K) (T : Exp r) :=
  monomial (T - m.degree f) 1 * f

/-- Matrix inputs consist exactly of the seed rows and the first divisor's
multiple at each reducible column of the recursive preprocessing closure. -/
def matrixRows : Set (MvPolynomial (Fin r) K) :=
  seed ∪ {v | ∃ T : Exp r, presentColumn m F seed T ∧ ∃ i,
    m.degree (F i) ≤ T ∧ (∀ j < i, ¬ m.degree (F j) ≤ T) ∧ halfRow m (F i) T = v}

private theorem present_of_support {v : MvPolynomial (Fin r) K} (hv : v ∈ matrixRows m F seed)
    {T : Exp r} (ht : T ∈ v.support) : presentColumn m F seed T := by
  classical
  rcases hv with hs | ⟨U,hu,i,div,first,rfl⟩
  · exact .seed ⟨v,hs,T,ht,rfl⟩
  · let q := U - m.degree (F i)
    rw [mem_support_iff] at ht
    change coeff T (monomial q 1 * F i) ≠ 0 at ht
    rw [coeff_monomial_mul'] at ht
    split_ifs at ht with le
    · have tail : T-q ∈ (F i).support := mem_support_iff.mpr (by simpa using ht)
      have same : (Pairs.mdiv U (m.degree (F i)) + (T-q : Exp r) : Mono r) = T := by
        funext j
        change q j + (T j - q j) = T j
        exact Nat.add_sub_of_le (le j)
      unfold presentColumn
      rw [← same]
      exact .reduce hu div (fun j hj h => first j hj h) ⟨_,tail,rfl⟩
    · exact (ht rfl).elim

theorem present_of_matrix_pivot {v : MvPolynomial (Fin r) K}
    (hv : v ∈ Submodule.span K (matrixRows m F seed)) {T : Exp r} (nz : coeff T v ≠ 0) :
    presentColumn m F seed T := by
  by_contra absent
  have vanish : Submodule.span K (matrixRows m F seed) ≤ LinearMap.ker (lcoeff K T) := by
    apply Submodule.span_le.mpr
    intro w hw
    by_contra ne
    exact absent (present_of_support m F seed hw (mem_support_iff.mpr ne))
  exact nz (vanish hv)

theorem half_head {f : MvPolynomial (Fin r) K} (one : m.Monic f)
    {T : Exp r} (div : m.degree f ≤ T) : m.degree (halfRow m f T) = T ∧ m.Monic (halfRow m f T) := by
  classical
  have mono : m.Monic (monomial (T-m.degree f) (1 : K)) := m.monic_monomial_one (R := K) (d := T-m.degree f)
  refine ⟨?_,mono.mul one⟩
  rw [halfRow,m.degree_mul mono.ne_zero one.ne_zero,m.degree_monomial]
  simp [tsub_add_cancel_of_le div]

noncomputable def oldLabels : Set (Label (Fin r) K) := Set.range (fun i => (m.degree (F i),F i))

/-- Ordinary echelon output of the preprocessed matrix supplies the required
reducer at every old pivot, including pivots introduced recursively by tails. -/
noncomputable def batchOfMatrix {ι : Type*} (C : SliceColumns m d)
    (oldMonic : ∀ i, m.Monic (F i)) (row : ι → MvPolynomial (Fin r) K)
    (one : ∀ i, m.Monic (row i)) (deg : ∀ i, (m.degree (row i)).degree = d)
    (unique : Function.Injective (fun i => C.index (m.degree (row i))))
    (bound : ℕ) (fits : ∀ i, C.index (m.degree (row i)) < bound)
    (spanRows : below (K := K) row (fun i => C.index (m.degree (row i))) bound =
      Submodule.span K (matrixRows m F seed)) : EchelonBatch m (oldLabels m F) d ι where
  row := row
  pivot i := m.degree (row i)
  degree := deg
  column := C.index
  ordered := C.ordered
  coeff := C.coordinate
  distinct := unique
  bound := bound
  fits := fits
  monic i := (normalized_at C (deg i) rfl (one i)).1
  triangular i := (normalized_at C (deg i) rfl (one i)).2
  preprocess i reducible := by
    classical
    let T := m.degree (row i)
    have mem : row i ∈ Submodule.span K (matrixRows m F seed) :=
      spanRows ▸ (Submodule.subset_span ⟨i,fits i,rfl⟩ :
        row i ∈ below (K := K) row (fun j => C.index (m.degree (row j))) bound)
    have present := present_of_matrix_pivot m F seed mem ((m.coeff_degree_ne_zero_iff).mpr (one i).ne_zero)
    obtain ⟨_,⟨a,rfl⟩,div⟩ := reducible
    let choices := univ.filter fun j => m.degree (F j) ≤ T
    have ne : choices.Nonempty := ⟨a,by simpa [choices] using div⟩
    let b := choices.min' ne
    have dvd := (mem_filter.mp (min'_mem choices ne)).2
    have first (j) (lt : j < b) (h : m.degree (F j) ≤ T) : False :=
      lt.not_ge (min'_le choices j (mem_filter.mpr ⟨mem_univ _,h⟩))
    have picked : halfRow m (F b) T ∈ matrixRows m F seed := Or.inr ⟨T,present,b,dvd,first,rfl⟩
    obtain ⟨hd,hm⟩ := half_head m (oldMonic b) dvd
    refine ⟨_,⟨b,rfl⟩,T-m.degree (F b),tsub_add_cancel_of_le dvd,?_,normalized_at C (deg i) hd hm⟩
    rw [spanRows]
    exact Submodule.subset_span picked

abbrev PolyPair (r : ℕ) (K : Type*) [Field K] :=
  MvPolynomial (Fin r) K × MvPolynomial (Fin r) K

noncomputable def pairLcm (p : PolyPair r K) := m.degree p.1 ⊔ m.degree p.2

def pairSeeds (selected : Set (PolyPair r K)) : Set (MvPolynomial (Fin r) K) :=
  {v | ∃ p ∈ selected, halfRow m p.1 (pairLcm m p) = v ∨ halfRow m p.2 (pairLcm m p) = v}

/-- A selected S-polynomial has a lower representation in the updated
generators. The hypotheses on the echelon output concern only its pivots
and ordinary row space; lower representations are derived here. -/
theorem selected_sPolynomial {selected : Set (PolyPair r K)} {ι : Type*} (C : SliceColumns m d)
    (oldMonic : ∀ i, m.Monic (F i)) (row : ι → MvPolynomial (Fin r) K)
    (one : ∀ i, m.Monic (row i)) (deg : ∀ i, (m.degree (row i)).degree = d)
    (unique : Function.Injective (fun i => C.index (m.degree (row i))))
    (bound : ℕ) (fits : ∀ i, C.index (m.degree (row i)) < bound)
    (spanRows : below (K := K) row (fun i => C.index (m.degree (row i))) bound =
      Submodule.span K (matrixRows m F (pairSeeds m selected)))
    {p : PolyPair r K} (hp : p ∈ selected) (lcmDegree : (pairLcm m p).degree = d)
    (left : m.Monic p.1) (right : m.Monic p.2) :
    let B := batchOfMatrix m F (pairSeeds m selected) C oldMonic row one deg unique bound fits spanRows
    m.sPolynomial p.1 p.2 ∈ lowerMultiples m (oldLabels m F ∪ B.retained) (pairLcm m p) := by
  let B := batchOfMatrix m F (pairSeeds m selected) C oldMonic row one deg unique bound fits spanRows
  let T := pairLcm m p
  have mem (v) (h : v ∈ pairSeeds m selected) :
      v ∈ below (K := K) row (fun i => C.index (m.degree (row i))) bound :=
    spanRows.symm ▸ Submodule.subset_span (Or.inl h : v ∈ matrixRows m F (pairSeeds m selected))
  have h₁ := half_head m left (le_sup_left : m.degree p.1 ≤ T)
  have h₂ := half_head m right (le_sup_right : m.degree p.2 ≤ T)
  have x := normalized_at C lcmDegree h₁.1 h₁.2
  have y := normalized_at C lcmDegree h₂.1 h₂.2
  have rep := B.selected_difference T lcmDegree _ _
    (mem _ ⟨p,hp,Or.inl rfl⟩) (mem _ ⟨p,hp,Or.inr rfl⟩)
    (x.1.trans y.1.symm) (fun k hk => ⟨x.2 k hk,y.2 k hk⟩)
  simpa only [MonomialOrder.sPolynomial_def, left.leadingCoeff_eq_one, right.leadingCoeff_eq_one,
    halfRow, T, pairLcm] using rep

end F4Support.DegreeCompletion
