import F4Proofs.Affine.FirstKernel
import F4Proofs.Affine.ReturnPreprocessing

namespace F4Support.AffineReturns
open MvPolynomial DegreeCompletion Pairs Finset
variable {K : Type*} [Field K] {r : ℕ}

/-- The columns left after clearing all multiples of the projected old heads. -/
def clearedSpace (m : MonomialOrder (Fin (r+1))) (s : RoundState (r+1) K) :
    Submodule K (Poly K r) where
  carrier := {p | ∀ g ∈ s.rows, ∀ u : Exp r, dropExp (m.degree g) ≤ u → coeff u p = 0}
  zero_mem' := by simp
  add_mem' := by intro p q hp hq g hg u h; simp [coeff_add,hp g hg u h,hq g hg u h]
  smul_mem' := by intro c p hp g hg u h; simp [coeff_smul,hp g hg u h]

/-- On a homogeneous slice specializing the last variable cannot cancel
the coefficient of a supported monomial. -/
theorem coeff_specialize_at {w : Poly K (r+1)} {d : ℕ} (hw : w.IsHomogeneous d)
    {q : Exp (r+1)} (hq : q ∈ w.support) : coeff (dropExp q) (setLastOne w) = coeff q w := by
  classical
  have degree {u} (hu : u ∈ w.support) : Finsupp.degree u = d := by
    simpa [Finsupp.degree_eq_weight_one,Pi.one_def] using hw (mem_support_iff.mp hu)
  conv_lhs => rw [w.as_sum,map_sum,coeff_sum]
  simp only [setLastOne_monomial]
  rw [sum_eq_single q]
  · simp
  · intro u hu ne
    have dif : dropExp u ≠ dropExp q := fun eq => ne (by rw [← lift_dropExp (degree hu),eq,lift_dropExp (degree hq)])
    simp [coeff_monomial,dif]
  · exact fun no => (no hq).elim

/-- Before the first fall, a nonzero polynomial on cleared columns has no
certificate at a completed degree. The divisor supplied by completion would
force a nonzero coefficient in an old reducible column. -/
theorem cleared_certificate_zero {m : MonomialOrder (Fin (r+1))} {F : Fin (r+1) → Poly K r}
    (H : Fin (r+1) → Poly K (r+1)) (quad : ∀ i, (H i).IsHomogeneous 2)
    (spec : ∀ i, setLastOne (H i) = F i) {L : List (Poly K (r+1))} {s : RoundState (r+1) K}
    (run : MatrixRun m L s) (one : ∀ g ∈ L, m.Monic g) (distinct : Set.InjOn m.degree {g | g ∈ L})
    (inputs : Submodule.span K (Set.range L.get) = Submodule.span K (Set.range H))
    {d : ℕ} (later : ∀ e ∈ s.queue, d < (mlcm e.1 e.2).deg)
    {p : Poly K r} (std : p ∈ clearedSpace m s) (cert : p ∈ certificates F d) : p = 0 := by
  by_contra nz
  obtain ⟨w,wi,wh,ew⟩ := (certificate_iff_homogeneous_relation H F quad spec _ _).mp cert
  have wn : w ≠ 0 := fun z => nz (by simp [← ew,z])
  obtain ⟨hom,deg⟩ := quadratic_input_echelon H quad L one inputs
  obtain ⟨g,hg,dvd⟩ := run.complete_skipped_degree distinct one (fun g hg => deg g hg ▸ hom g hg)
    later wh wn ((ideal_eq_of_input_echelon inputs).symm ▸ wi)
  have hit := std g hg (dropExp (m.degree w)) (fun j => dvd j.castSucc)
  rw [← ew,coeff_specialize_at wh (m.degree_mem_support wn)] at hit
  exact (m.coeff_degree_ne_zero_iff.mpr wn) hit

/-- Reflect the low-degree exclusion through the symmetric isomorphism.
Only the support of the polynomial and its degree enter the conclusion. -/
theorem reflected_certificate_zero {F : Fin (r+1) → Poly K r} (A : ReturnHypotheses F)
    (S : Submodule K (Poly K r)) {b : ℕ} (low : 2*b ≤ r+1)
    (separate : ∀ p ∈ S, p ∈ certificates F b → p = 0)
    {p : Poly K r} (mem : p ∈ S) (fit : p.totalDegree ≤ b) (cert : p ∈ certificates F (r+1-b)) : p = 0 := by
  apply separate _ mem
  apply (atDegree_zero_iff F b p fit).mp
  apply (A.symmetric b low).1
  rw [map_zero,liftDegree_atDegree,atDegree_zero_iff]
  exact cert

/-- Rows extracted from a Schur space known to map into the next-z kernel
carry certificates one step later. Every nonzero combination supported on
the surviving columns has the specified ordinary and minimum certificate degrees. -/
theorem return_layer_degrees {F : Fin (r+1) → Poly K r} (A : ReturnHypotheses F)
    (S : Submodule K (Poly K r)) {b : ℕ} (low : 2*b ≤ r+1)
    (separate : ∀ d ≤ b, ∀ p ∈ S, p ∈ certificates F d → p = 0)
    (rows : List (Poly K r)) (inside : ∀ p ∈ rows, p ∈ S)
    (small : ∀ p ∈ rows, p.totalDegree ≤ b)
    (killed : rowClasses F (r+1-b) rows (fun p hp => (small p hp).trans (by omega)) ≤
      LinearMap.ker (nextZ F (r+1-b))) :
    ∀ p ∈ Submodule.span K (Set.range rows.get), p ≠ 0 →
      p.totalDegree = b ∧ ∀ d, p ∈ certificates F d ↔ r+1-b+1 ≤ d := by
  let T := Submodule.span K (Set.range rows.get)
  have incl : T ≤ S := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact inside _ (List.get_mem ..))
  have fits : T ≤ restrictTotalDegree (Fin r) K b := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩; exact (mem_restrictTotalDegree ..).mpr (small _ (List.get_mem ..)))
  have upper : T ≤ certificates F (r+1-b+1) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have fit := (small _ (List.get_mem rows i)).trans (by omega : b ≤ r+1-b)
    have h := killed (Submodule.subset_span ⟨i,rfl⟩ :
      atDegree F (r+1-b) (rows.get i) fit ∈ rowClasses F (r+1-b) rows (fun p hp => (small p hp).trans (by omega)))
    change liftDegree F _ (atDegree F _ _ fit) = 0 at h
    rwa [liftDegree_atDegree,atDegree_zero_iff] at h
  intro p hp nz
  have deg := (mem_restrictTotalDegree ..).mp (fits hp)
  have ceil := upper hp
  constructor
  · apply le_antisymm deg
    by_contra! short
    exact nz (reflected_certificate_zero A S (by omega : 2*p.totalDegree ≤ r+1)
      (separate _ deg) (incl hp) le_rfl (certificates_mono F (by omega) ceil))
  · intro d
    constructor
    · intro cert
      by_contra! short
      exact nz (reflected_certificate_zero A S low (separate b le_rfl) (incl hp) deg
        (certificates_mono F (by omega) cert))
    · exact fun le => certificates_mono F le ceil

end F4Support.AffineReturns
