import F4Proofs.Affine.FirstFallBatch
import F4Proofs.Affine.AffineReturnTrace

namespace F4Support.AffineReturns

open MvPolynomial Finset DegreeCompletion

variable {K : Type*} [Field K] {r s : ℕ}

/-- Specialize the last homogeneous variable to 1. -/
noncomputable def setLastOne : Poly K (r+1) →ₐ[K] Poly K r :=
  aeval (Fin.lastCases 1 (fun i => X i))

private theorem multiplier_degree (q : Fin (r+1) →₀ ℕ) :
    (setLastOne (monomial q (1 : K))).totalDegree ≤ q.degree := by
  let var : Fin (r+1) → Poly K r := Fin.lastCases 1 (fun i => X i)
  have bound (j : Fin (r+1)) : (var j).totalDegree ≤ 1 := by
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [var]
  change ((aeval var) (monomial q 1)).totalDegree ≤ _
  rw [aeval_monomial,map_one,one_mul,Finsupp.prod]
  apply (totalDegree_finsetProd _ _).trans
  apply Finset.sum_le_sum
  intro j _
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left (q j) (bound j)).trans_eq (Nat.mul_one _))

/-- A homogeneous degree-d relation on quadratic inputs gives a degree-d
affine certificate on setting z=1, including when the affine degree drops. -/
theorem dehomogenize_certificate (H : Fin s → Poly K (r+1)) (F : Fin s → Poly K r)
    (quadrics : ∀ i, (H i).IsHomogeneous 2) (specialize : ∀ i, setLastOne (H i) = F i)
    {d : ℕ} {v : Poly K (r+1)} (hv : v.IsHomogeneous d) (hi : v ∈ Ideal.span (Set.range H)) :
    setLastOne v ∈ certificates F d := by
  classical
  have h := (mem_macaulayRows_iff H (fun _ => 2) quadrics hv).mpr hi
  apply (show macaulayRows H (fun _ => 2) d ≤ (certificates F d).comap setLastOne.toLinearMap from ?_) h
  apply Submodule.span_le.mpr
  rintro _ ⟨i,q,deg,rfl⟩
  change setLastOne (monomial q 1 * H i) ∈ certificates F d
  rw [map_mul,specialize]
  have gen : F i ∈ certificates F 2 := by
    refine ⟨Pi.single i 1,?_,?_⟩
    · intro j
      by_cases eq : j = i <;> simp [eq]
    · rw [Finset.sum_eq_single i] <;> simp_all
  change q.degree + 2 = d at deg
  exact certificates_mono F (by have := multiplier_degree (K := K) q; omega :
    2 + (setLastOne (monomial q (1 : K))).totalDegree ≤ d) (multiply_certificate F gen _)

theorem ideal_eq_of_input_echelon {R : Type*} [CommRing R] [Algebra K R] {S T : Set R}
    (h : Submodule.span K S = Submodule.span K T) : Ideal.span S = Ideal.span T := by
  have contain {U W : Set R} (eq : Submodule.span K U = Submodule.span K W) :
      Ideal.span U ≤ Ideal.span W := by
    apply Ideal.span_le.mpr
    intro x hx
    have inc : Submodule.span K W ≤ (Ideal.span W).restrictScalars K :=
      Submodule.span_le.mpr Ideal.subset_span
    exact inc (eq ▸ (Submodule.subset_span hx : x ∈ Submodule.span K U))
  exact le_antisymm (contain h) (contain h.symm)

/-- The opening containment for actual dehomogenized matrix rows. The
same-degree span identification accounts for the initial echelon operation. -/
theorem opening_rows_in_kernel {F : Fin (r+1) → Poly K r} (H : Fin (r+1) → Poly K (r+1))
    (quadrics : ∀ i, (H i).IsHomogeneous 2) (specialize : ∀ i, setLastOne (H i) = F i)
    {m : MonomialOrder (Fin (r+1))} {L : List (Poly K (r+1))} {state : RoundState (r+1) K}
    (run : MatrixRun m L state) (hom : ∀ f ∈ L, f.IsHomogeneous (m.degree f).degree)
    (one : ∀ f ∈ L, m.Monic f) (distinct : Set.InjOn m.degree {f | f ∈ L})
    (inputs : Submodule.span K (Set.range L.get) = Submodule.span K (Set.range H))
    {a : ℕ} (B : MatrixRound m state (a+1)) (rows : List (Poly K r))
    (fromMatrix : ∀ g ∈ rows, ∃ v ∈ B.newRows, setLastOne v = g)
    (fits : ∀ g ∈ rows, g.totalDegree ≤ a) :
    rowClasses F a rows fits ≤ LinearMap.ker (nextZ F a) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨v,hv,eq⟩ := fromMatrix _ (List.get_mem ..)
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_filter.mp hv).1
  have inv := run.invariant distinct one hom
  obtain ⟨vd,vi⟩ := B.output_mem inv.homogeneous j
  have cert := dehomogenize_certificate H F quadrics specialize vd (inv.ideal.trans (ideal_eq_of_input_echelon inputs) ▸ vi)
  change liftDegree F _ (atDegree F a _ _) = 0
  rw [liftDegree_atDegree,atDegree_zero_iff]
  exact eq ▸ cert

/-- Dehomogenize the retained matrix rows and keep precisely the degree drops. -/
noncomputable def openingRows (a : ℕ) (retained : List (Poly K (r+1))) : List (Poly K r) :=
  (retained.map setLastOne).filter (fun g => decide (g.totalDegree ≤ a))

theorem openingRows_fit (a : ℕ) (retained : List (Poly K (r+1))) :
    ∀ g ∈ openingRows a retained, g.totalDegree ≤ a :=
  fun _ h => of_decide_eq_true (List.mem_filter.mp h).2

theorem extracted_opening_in_kernel {F : Fin (r+1) → Poly K r} (H : Fin (r+1) → Poly K (r+1))
    (quadrics : ∀ i, (H i).IsHomogeneous 2) (specialize : ∀ i, setLastOne (H i) = F i)
    {m : MonomialOrder (Fin (r+1))} {L : List (Poly K (r+1))} {state : RoundState (r+1) K}
    (run : MatrixRun m L state) (hom : ∀ f ∈ L, f.IsHomogeneous (m.degree f).degree)
    (one : ∀ f ∈ L, m.Monic f) (distinct : Set.InjOn m.degree {f | f ∈ L})
    (inputs : Submodule.span K (Set.range L.get) = Submodule.span K (Set.range H))
    {a : ℕ} (B : MatrixRound m state (a+1)) :
    rowClasses F a (openingRows a B.newRows) (openingRows_fit a B.newRows) ≤
      LinearMap.ker (nextZ F a) := by
  apply opening_rows_in_kernel H quadrics specialize run hom one distinct inputs B
  intro g hg
  exact List.mem_map.mp (List.mem_filter.mp hg).1

end F4Support.AffineReturns
