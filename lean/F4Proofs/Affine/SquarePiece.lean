import F4Proofs.Affine.OpeningInitialization

namespace F4Support.AffineReturns
open MvPolynomial Finset DegreeCompletion SquareMQ
open scoped Classical

variable {K : Type*} [Field K] {r : ℕ} {F : Fin (r+1) → Poly K r}
variable (C : ReturnBoundary F)

private abbrev heads := homogeneousHeads C.order (Ideal.span (Set.range C.start.get))

private noncomputable abbrev exponent (u : Mono (r+1)) : Exp (r+1) :=
  Finsupp.equivFunOnFinite.symm u

private noncomputable abbrev term {d : ℕ} (u : standardSlice (heads C) d) : Poly K (r+1) :=
  monomial (exponent u.val) 1

private theorem term_hom {d : ℕ} (u : standardSlice (heads C) d) :
    (term C u).IsHomogeneous d := by
  apply isHomogeneous_monomial
  rw [← exp_degree]
  exact (Over.standard_mem.mp u.property).1

theorem specialized_degree_le {d : ℕ} {p : Poly K (r+1)} (hp : p.IsHomogeneous d) :
    (setLastOne p).totalDegree ≤ d := by
  classical
  conv_lhs => rw [p.as_sum,map_sum]
  apply (mem_restrictTotalDegree _ _ _).mp
  apply Submodule.sum_mem
  intro q hq
  apply (mem_restrictTotalDegree _ _ _).mpr
  rw [setLastOne_monomial]
  have hd : q.degree = d := by
    simpa [Finsupp.degree_eq_weight_one,Pi.one_def] using hp (mem_support_iff.mp hq)
  exact (totalDegree_monomial_le _ _).trans ((Nat.le_add_right _ _).trans_eq ((drop_degree_add_last q).trans hd))

private noncomputable def standardClass {d : ℕ} (u : standardSlice (heads C) d) : piece F d :=
  atDegree F d (setLastOne (term C u)) (specialized_degree_le (term_hom C u))

private theorem standardClass_independent (d : ℕ) :
    LinearIndependent K (standardClass C (d := d)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra nz
  have one (j : standardSlice (heads C) d) : C.order.Monic (term C j) :=
    C.order.monic_monomial_one
  have head (j : standardSlice (heads C) d) : C.order.degree (term C j) = exponent j.val := by
    simp [term,C.order.degree_monomial]
  have inj : Function.Injective (fun j : standardSlice (heads C) d => C.order.degree (term C j)) := by
    intro j k h
    change C.order.degree (term C j) = C.order.degree (term C k) at h
    rw [head,head] at h
    exact Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h)
  obtain ⟨j,nonzero,lead⟩ := combination_head (term C) one inj c ⟨i,nz⟩
  let p := ∑ k, c k • term C k
  have ph : p.IsHomogeneous d := Submodule.sum_mem (homogeneousSubmodule _ _ d)
    (fun k _ => Submodule.smul_mem _ _ (term_hom C k))
  have cert : setLastOne p ∈ certificates F d := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    have eq := congrArg (fun x : piece F d => x.val) hc
    change (certificates F d).mkQ (setLastOne p) = 0
    simp only [p,map_sum,map_smul]
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,ZeroMemClass.coe_zero,standardClass,atDegree] using eq
  obtain ⟨v,mem,vh,eq⟩ := (certificate_iff_homogeneous_relation C.H F C.quadratic C.specialize _ _).mp cert
  have diff : v-p ∈ homogeneousSubmodule (Fin (r+1)) K d := Submodule.sub_mem _ vh ph
  have same : v = p := sub_eq_zero.mp (setLastOne_zero diff (by rw [map_sub,eq,sub_self]))
  apply (Over.standard_mem.mp j.property).2
  refine ⟨p,ideal_eq_of_input_echelon C.inputs ▸ same ▸ mem,?_,nonzero,?_⟩
  · exact (Over.standard_mem.mp j.property).1.symm ▸ ph
  · exact congrArg (fun q : Exp (r+1) => (q : Mono (r+1))) (lead.trans (head j))

private theorem standardClass_span (d : ℕ) :
    ⊤ ≤ Submodule.span K (Set.range (standardClass C (d := d))) := by
  classical
  let S := Submodule.span K (Set.range (standardClass C (d := d)))
  let W := (S.map (piece F d).subtype).comap
    (((certificates F d).mkQ).comp setLastOne.toLinearMap)
  have reduce (p : Poly K (r+1)) (ph : p.IsHomogeneous d) : p ∈ W := by
    induction he : C.order.toSyn (C.order.degree p) using WellFoundedLT.induction generalizing p with
    | ind t ih =>
      by_cases zero : p = 0
      · exact zero ▸ W.zero_mem
      let q := C.order.degree p
      have qd : Mono.deg (q : Mono (r+1)) = d := by
        rw [exp_degree]
        simpa [Finsupp.degree_eq_weight_one,Pi.one_def] using ph (C.order.coeff_degree_ne_zero_iff.mpr zero)
      have pivot : ∃ b : Poly K (r+1), b.IsHomogeneous d ∧ b ∈ W ∧ b ≠ 0 ∧ C.order.degree b = q := by
        by_cases mem : (q : Mono (r+1)) ∈ heads C
        · obtain ⟨b,bi,bh,bn,eq⟩ := mem
          have cert := dehomogenize_certificate C.H F C.quadratic C.specialize (qd ▸ bh)
            (ideal_eq_of_input_echelon C.inputs ▸ bi)
          refine ⟨b,qd ▸ bh,?_,bn,Finsupp.ext (congrFun eq)⟩
          change (certificates F d).mkQ (setLastOne b) ∈ S.map _
          rw [show (certificates F d).mkQ (setLastOne b) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr cert]
          exact Submodule.zero_mem _
        · let u : standardSlice (heads C) d := ⟨q,Over.standard_mem.mpr ⟨qd,mem⟩⟩
          refine ⟨term C u,term_hom C u,⟨standardClass C u,Submodule.subset_span ⟨u,rfl⟩,rfl⟩,
            C.order.monic_monomial_one.ne_zero,?_⟩
          simp [term,u,C.order.degree_monomial,exponent]
      obtain ⟨b,bh,bw,bn,head⟩ := pivot
      let k := C.order.leadingCoeff p / C.order.leadingCoeff b
      let rest := p - k • b
      have rw' : rest ∈ W := by
        by_cases rz : rest = 0
        · exact rz ▸ W.zero_mem
        have le := C.order.degree_sub_le (f := p) (g := k • b)
        have cap : C.order.toSyn (C.order.degree rest) ≤ C.order.toSyn q :=
          le.trans (sup_le le_rfl ((C.order.degree_smul_le).trans_eq (congrArg _ head)))
        have strict := lt_of_le_of_ne cap (by
          intro eq
          have h := C.order.coeff_degree_ne_zero_iff.mpr rz
          rw [C.order.toSyn.injective eq] at h
          apply h
          change coeff q (p-k • b) = 0
          rw [coeff_sub,coeff_smul,smul_eq_mul]
          change C.order.leadingCoeff p - k * coeff q b = 0
          rw [← head]
          exact sub_eq_zero.mpr (div_mul_cancel₀ _ (C.order.coeff_degree_ne_zero_iff.mpr bn)).symm)
        have rh : rest ∈ homogeneousSubmodule (Fin (r+1)) K d :=
          Submodule.sub_mem _ ph (Submodule.smul_mem _ _ bh)
        exact ih _ (he ▸ strict) rest rh rfl
      simpa [rest] using W.add_mem rw' (W.smul_mem k bw)
  rintro ⟨_,p,hp,rfl⟩ _
  obtain ⟨v,vh,eq⟩ := exists_homogeneous_lift p d ((mem_restrictTotalDegree _ _ _).mp hp)
  obtain ⟨u,hu,h⟩ := reduce v vh
  have same : u = atDegree F d p ((mem_restrictTotalDegree _ _ _).mp hp) :=
    Subtype.ext (h.trans (congrArg (certificates F d).mkQ eq))
  change atDegree F d p ((mem_restrictTotalDegree _ _ _).mp hp) ∈ S
  rw [← same]
  exact hu

noncomputable def standardPieceBasis (d : ℕ) : Module.Basis (standardSlice (heads C) d) K (piece F d) :=
  Module.Basis.mk (standardClass_independent C d) (standardClass_span C d)

namespace OpeningMatrix
variable {C} (O : OpeningMatrix C)

include O in
theorem piece_hilbert (d : ℕ) : Module.finrank K (piece F d) = (r+1).choose d := by
  rw [Module.finrank_eq_card_basis (standardPieceBasis C d),Fintype.card_coe]
  exact O.square.2.2 d

include O in
theorem piece_symmetric (b : ℕ) (low : 2*b ≤ r+1) :
    Function.Bijective (liftDegree F (show b ≤ r+1-b by omega)) := by
  apply reflected_multiplication_bijective O.square low (standardPieceBasis C b) (standardPieceBasis C _)
  intro u
  simp only [standardPieceBasis,Module.Basis.mk_apply,standardClass,liftDegree_atDegree]
  apply Subtype.ext
  apply congrArg (certificates F _).mkQ
  simp only [term,setLastOne_monomial]
  congr 1
  ext i
  simp [exponent,dropExp,string_apply]

end OpeningMatrix
end F4Support.AffineReturns
