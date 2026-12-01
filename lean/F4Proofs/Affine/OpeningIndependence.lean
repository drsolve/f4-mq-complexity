import F4Proofs.Affine.CertificateLift

namespace F4Support.AffineReturns
open MvPolynomial Finset DegreeCompletion SquareMQ

variable {K ι : Type*} [Field K] [Fintype ι] {r s a : ℕ}

/-- In a nontrivial combination of distinct monic echelon rows, the greatest
participating head survives with its original scalar coefficient. -/
theorem combination_head {m : MonomialOrder (Fin r)} (v : ι → Poly K r)
    (one : ∀ i, m.Monic (v i)) (unique : Function.Injective (fun i => m.degree (v i)))
    (c : ι → K) (nonzero : ∃ i, c i ≠ 0) :
    ∃ j, (∑ i, c i • v i) ≠ 0 ∧ m.degree (∑ i, c i • v i) = m.degree (v j) := by
  classical
  let active := univ.filter fun i => c i ≠ 0
  obtain ⟨i,hi⟩ := nonzero
  obtain ⟨j,hj,greatest⟩ := exists_max_image active (fun i => m.toSyn (m.degree (v i)))
    ⟨i,by simpa [active] using hi⟩
  let t := m.degree (v j)
  let w := ∑ i, c i • v i
  have cap (i) (h : c i ≠ 0) : m.toSyn (m.degree (v i)) ≤ m.toSyn t :=
    greatest i (by simpa [active] using h)
  have top : coeff t w ≠ 0 := by
    dsimp only [w]
    rw [coeff_sum,sum_eq_single j]
    · simpa [t,coeff_smul,(one j).coeff_degree] using (mem_filter.mp hj).2
    · intro b _ ne
      by_cases z : c b = 0
      · simp [z]
      · have lt := lt_of_le_of_ne (cap b z) (fun eq => ne (unique (m.toSyn.injective eq)))
        simp [coeff_smul,m.coeff_eq_zero_of_lt lt]
    · simp
  refine ⟨j,fun z => top (by change coeff t (∑ i, c i • v i) = 0; rw [z,coeff_zero]),m.toSyn.injective (le_antisymm ?_ (m.le_degree (mem_support_iff.mpr top)))⟩
  apply m.degree_le_iff.mpr
  intro e he
  by_contra! high
  apply mem_support_iff.mp he
  rw [coeff_sum]
  apply sum_eq_zero
  intro b _
  by_cases z : c b = 0
  · simp [z]
  · simp [coeff_smul,m.coeff_eq_zero_of_lt ((cap b z).trans_lt high)]

theorem independent_of_distinct_monic_heads {m : MonomialOrder (Fin r)} (v : ι → Poly K r)
    (one : ∀ i, m.Monic (v i)) (unique : Function.Injective (fun i => m.degree (v i))) :
    LinearIndependent K v := by
  apply Fintype.linearIndependent_iff.mpr
  intro c zero i
  by_contra nz
  obtain ⟨_,ne,_⟩ := combination_head v one unique c ⟨i,nz⟩
  exact ne zero

/-- A certificate one degree earlier would lift to w with z*w equal to the
homogeneous row combination. Its leading monomial would then have a proper
divisor in the homogeneous input ideal, contradicting minimality. -/
theorem minimal_pivot_classes_independent {m : MonomialOrder (Fin (r+1))}
    (H : Fin s → Poly K (r+1)) (F : Fin s → Poly K r)
    (quad : ∀ i, (H i).IsHomogeneous 2) (spec : ∀ i, setLastOne (H i) = F i)
    (v : ι → Poly K (r+1)) (one : ∀ i, m.Monic (v i))
    (hom : ∀ i, (v i).IsHomogeneous (a+1))
    (unique : Function.Injective (fun i => m.degree (v i)))
    (minimal : ∀ i, SquareMQ.Minimal (homogeneousHeads m (Ideal.span (Set.range H))) (m.degree (v i))) :
    LinearIndependent K (fun i => (certificates F a).mkQ (setLastOne (v i))) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c eq i
  by_contra nz
  obtain ⟨j,nonzero,head⟩ := combination_head v one unique c ⟨i,nz⟩
  let p := ∑ b, c b • v b
  have hp : p.IsHomogeneous (a+1) :=
    Submodule.sum_mem (homogeneousSubmodule _ _ _) (fun b _ => Submodule.smul_mem _ _ (hom b))
  have cert : setLastOne p ∈ certificates F a := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (certificates F a).mkQ (setLastOne p) = 0
    simpa only [p,map_sum,map_smul] using eq
  obtain ⟨w,wi,wh,ew⟩ := (certificate_iff_homogeneous_relation H F quad spec _ _).mp cert
  let z : Poly K (r+1) := X (Fin.last r)
  have zh : (z*w).IsHomogeneous (a+1) := by simpa [Nat.add_comm] using (isHomogeneous_X K (Fin.last r)).mul wh
  have lift : p = z*w := by
    apply sub_eq_zero.mp
    have hdiff : p-z*w ∈ homogeneousSubmodule (Fin (r+1)) K (a+1) := Submodule.sub_mem _ hp zh
    apply setLastOne_zero hdiff
    have ez : setLastOne z = (1 : Poly K r) := by simp [z,setLastOne]
    rw [map_sub,map_mul,ez,one_mul,ew,sub_self]
  have wn : w ≠ 0 := fun h => nonzero (by change p = 0; simp [lift,h])
  have proper : m.degree (v j) = Finsupp.single (Fin.last r) 1 + m.degree w := by
    rw [← head,show (∑ b, c b • v b) = z*w from lift,m.degree_mul (X_ne_zero _) wn,m.degree_X]
  have wd : Mono.deg (m.degree w : Mono (r+1)) = a := by
    rw [exp_degree]
    simpa [Finsupp.degree_eq_weight_one,Pi.one_def] using wh (m.coeff_degree_ne_zero_iff.mpr wn)
  have member : (m.degree w : Mono (r+1)) ∈ homogeneousHeads m (Ideal.span (Set.range H)) :=
    ⟨w,wi,wd ▸ wh,wn,rfl⟩
  have dvd : m.degree w ≤ m.degree (v j) := proper ▸ le_add_left le_rfl
  have same := (minimal j).2 _ member dvd
  have last := congrFun same (Fin.last r)
  simp [proper] at last

end F4Support.AffineReturns
