import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Data.Finsupp.MonomialOrder

namespace F4Support.DegreeCompletion

open MvPolynomial

variable {K σ ι : Type*} [Field K] [Fintype ι]

/-- The Macaulay row space from all monomial multiples of the inputs in degree d. -/
noncomputable def macaulayRows (F : ι → MvPolynomial σ K) (e : ι → ℕ) (d : ℕ) :
    Submodule K (MvPolynomial σ K) :=
  Submodule.span K {v | ∃ (i : ι) (q : σ →₀ ℕ), q.degree + e i = d ∧ monomial q 1 * F i = v}

/-- The full degree-d row space contains every homogeneous degree-d ideal
element, even if the original ideal representation has cancellations above d. -/
theorem mem_macaulayRows_iff (F : ι → MvPolynomial σ K) (e : ι → ℕ)
    (homog : ∀ i, (F i).IsHomogeneous (e i)) {d : ℕ} {f : MvPolynomial σ K}
    (hf : f.IsHomogeneous d) : f ∈ macaulayRows F e d ↔ f ∈ Ideal.span (Set.range F) := by
  classical
  constructor
  · intro mem
    apply (show macaulayRows F e d ≤ (Ideal.span (Set.range F)).restrictScalars K from ?_) mem
    apply Submodule.span_le.mpr
    rintro _ ⟨i,q,_,rfl⟩
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))
  · intro mem
    obtain ⟨c,rep⟩ := Ideal.mem_span_range_iff_exists_fun.mp mem
    have component (i : ι) (a : MvPolynomial σ K) :
        homogeneousComponent d (a * F i) ∈ macaulayRows F e d := by
      induction a using MvPolynomial.induction_on' with
      | monomial q b =>
        have h := (isHomogeneous_monomial b (rfl : q.degree = q.degree)).mul (homog i)
        rw [homogeneousComponent_of_mem h]
        split_ifs with eq
        · have base : monomial q 1 * F i ∈ macaulayRows F e d :=
            Submodule.subset_span ⟨i,q,eq.symm,rfl⟩
          simpa only [smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one] using
            (macaulayRows F e d).smul_mem b base
        · exact Submodule.zero_mem _
      | add p q hp hq =>
        rw [add_mul, map_add]
        exact Submodule.add_mem _ hp hq
    have inRows := Submodule.sum_mem (t := Finset.univ)  (macaulayRows F e d) (fun i _ => component i (c i))
    rw [← map_sum, rep, homogeneousComponent_of_mem hf, if_pos rfl] at inRows
    exact inRows

/-- Lower representations in the homogeneous slice of the lcm T. Each
generator is recorded together with its leading exponent. -/
noncomputable def lowerMultiples (m : MonomialOrder σ)
    (G : Set ((σ →₀ ℕ) × MvPolynomial σ K)) (T : σ →₀ ℕ) : Submodule K (MvPolynomial σ K) :=
  Submodule.span K {v | ∃ g ∈ G, ∃ a : σ →₀ ℕ,
    (a + g.1).degree = T.degree ∧ m.toSyn (a + g.1) < m.toSyn T ∧ monomial a 1 * g.2 = v}

/-- A processed pair's lower representation persists after adjoining rows
and multiplying by the quotient of a later common multiple by its lcm. -/
theorem lowerMultiples_lift (m : MonomialOrder σ)
    {G H : Set ((σ →₀ ℕ) × MvPolynomial σ K)} (extendsRows : G ⊆ H)
    {T : σ →₀ ℕ} (q : σ →₀ ℕ) {f : MvPolynomial σ K} (rep : f ∈ lowerMultiples m G T) :
    monomial q 1 * f ∈ lowerMultiples m H (q + T) := by
  let shift := LinearMap.mulLeft K (monomial q (1 : K))
  apply (show lowerMultiples m G T ≤ (lowerMultiples m H (q + T)).comap shift from ?_) rep
  apply Submodule.span_le.mpr
  rintro _ ⟨g,hg,a,deg,lt,rfl⟩
  apply Submodule.subset_span
  refine ⟨g,extendsRows hg,q+a,?_,?_,?_⟩
  · simp only [add_assoc, map_add] at deg ⊢
    omega
  · simpa only [add_assoc, map_add] using add_lt_add_right lt (m.toSyn q)
  · change monomial (q+a) 1 * g.2 = monomial q 1 * (monomial a 1 * g.2)
    rw [← mul_assoc, monomial_mul, one_mul]

end F4Support.DegreeCompletion
