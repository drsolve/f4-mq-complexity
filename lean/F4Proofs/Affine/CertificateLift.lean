import F4Proofs.Affine.OpeningCertificates

namespace F4Support.AffineReturns
open MvPolynomial Finset DegreeCompletion
variable {K : Type*} [Field K] {r s : ℕ}

noncomputable def dropExp (q : Exp (r+1)) : Exp r :=
  Finsupp.equivFunOnFinite.symm (fun i => q i.castSucc)

noncomputable def liftExp (d : ℕ) (u : Exp r) : Exp (r+1) :=
  Finsupp.equivFunOnFinite.symm (liftColumn d u)

theorem degree_liftExp {u : Exp r} {d : ℕ} (hu : u.degree ≤ d) : (liftExp d u).degree = d := by
  rw [← exp_degree]
  exact liftColumn_degree ((exp_degree u).trans_le hu)

@[simp] theorem drop_liftExp (d : ℕ) (u : Exp r) : dropExp (liftExp d u) = u := by
  ext i
  exact liftColumn_cast d _ i

theorem lift_dropExp {q : Exp (r+1)} {d : ℕ} (hq : q.degree = d) : liftExp d (dropExp q) = q := by
  have hd := (exp_degree q).trans hq
  change (∑ i, q i) = d at hd
  rw [Fin.sum_univ_castSucc] at hd
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change liftColumn d (dropExp q) (Fin.last r) = _
    rw [liftColumn_last]
    change d - (∑ j : Fin r, q j.castSucc) = _
    omega
  · exact liftColumn_cast d _ j

theorem setLastOne_monomial (q : Exp (r+1)) (c : K) :
    setLastOne (monomial q c) = monomial (dropExp q) c := by
  unfold setLastOne
  rw [aeval_monomial,monomial_eq, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_castSucc]
  simp [dropExp,algebraMap_eq]

private theorem term_degree {p : Poly K r} {d : ℕ} (h : p.IsHomogeneous d)
    {u : Exp r} (mem : u ∈ p.support) : u.degree = d := by
  simpa [Finsupp.degree_eq_weight_one,Pi.one_def] using h (mem_support_iff.mp mem)

/-- Specialization is injective in each fixed homogeneous degree. -/
theorem setLastOne_zero {v : Poly K (r+1)} {d : ℕ} (h : v.IsHomogeneous d)
    (zero : setLastOne v = 0) : v = 0 := by
  classical
  ext q
  by_contra ne
  have nz : coeff q v ≠ 0 := by simpa using ne
  have hq := term_degree h (mem_support_iff.mpr nz)
  have same {a : Exp (r+1)} (ha : a ∈ v.support) (eq : dropExp a = dropExp q) : a = q := by
    rw [← lift_dropExp (term_degree h ha),eq,lift_dropExp hq]
  have vanish := congrArg (coeff (dropExp q)) zero
  conv_lhs at vanish => rw [v.as_sum,map_sum]
  simp only [coeff_sum,setLastOne_monomial,coeff_zero] at vanish
  rw [Finset.sum_eq_single q] at vanish
  · exact nz (by simpa using vanish)
  · intro a ha diff
    have hne : dropExp a ≠ dropExp q := fun eq => diff (same ha eq)
    simp [coeff_monomial,hne]
  · intro out
    exact (out (mem_support_iff.mpr nz)).elim

/-- Lift a bounded affine multiplier by homogenizing each of its terms
to the same degree. -/
theorem exists_homogeneous_lift (p : Poly K r) (b : ℕ) (fit : p.totalDegree ≤ b) :
    ∃ v : Poly K (r+1), v.IsHomogeneous b ∧ setLastOne v = p := by
  classical
  refine ⟨∑ u ∈ p.support, monomial (liftExp b u) (coeff u p),?_,?_⟩
  · apply Submodule.sum_mem (homogeneousSubmodule _ _ b)
    intro u hu
    apply isHomogeneous_monomial
    apply degree_liftExp
    exact (show u.degree ≤ p.totalDegree from Finset.le_sup (f := fun a : Exp r => a.degree) hu).trans fit
  · simp only [map_sum,setLastOne_monomial,drop_liftExp,support_sum_monomial_coeff]

/-- Exact characterization of a bounded input certificate as specialization
of an ideal relation in that homogeneous degree. -/
theorem certificate_iff_homogeneous_relation (H : Fin s → Poly K (r+1)) (F : Fin s → Poly K r)
    (quad : ∀ i, (H i).IsHomogeneous 2) (spec : ∀ i, setLastOne (H i) = F i)
    (p : Poly K r) (d : ℕ) : p ∈ certificates F d ↔
      ∃ v ∈ Ideal.span (Set.range H), v.IsHomogeneous d ∧ setLastOne v = p := by
  classical
  constructor
  · rintro ⟨a,fit,rfl⟩
    have term (i) : ∃ w ∈ Ideal.span (Set.range H), w.IsHomogeneous d ∧ setLastOne w = a i * F i := by
      rcases fit i with z | small
      · exact ⟨0,Ideal.zero_mem _,isHomogeneous_zero _ _ _,by simp [z]⟩
      · obtain ⟨b,hb,eb⟩ := exists_homogeneous_lift (a i) (d-2) (by omega)
        refine ⟨b * H i,Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i)),?_,?_⟩
        · simpa only [show d-2+2=d by omega] using hb.mul (quad i)
        · rw [map_mul,eb,spec]
    choose w mem hw ew using term
    exact ⟨∑ i, w i,Submodule.sum_mem _ (fun i _ => mem i),
      Submodule.sum_mem (homogeneousSubmodule _ _ d) (fun i _ => hw i),by simp [ew]⟩
  · rintro ⟨v,mem,hv,rfl⟩
    exact dehomogenize_certificate H F quad spec hv mem

end F4Support.AffineReturns
