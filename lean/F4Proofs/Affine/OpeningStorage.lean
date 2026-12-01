import F4Proofs.Affine.ReturnStorage

namespace F4Support.AffineReturns
open MvPolynomial Finset DegreeCompletion Pairs
variable {K : Type*} [Field K] {r : ℕ}

theorem drop_degree_add_last (u : Exp (r+1)) :
    (dropExp u).degree + u (Fin.last r) = u.degree := by
  rw [← exp_degree,← exp_degree]
  exact (Fin.sum_univ_castSucc (fun i => u i)).symm

/-- Both grevlex orders on a homogeneous slice compare exactly as they do
after specialization. This applies to the lower heads as well as the free ones. -/
theorem grevlex_drop_order (m : MonomialOrder (Fin (r+1))) (a : MonomialOrder (Fin r))
    (hom : ∀ u v : Exp (r+1), u.degree = v.degree → (m.toSyn u < m.toSyn v ↔ Mono.dlt u v))
    (aff : ∀ u v : Exp r, a.toSyn u < a.toSyn v ↔
      Mono.deg u < Mono.deg v ∨ (Mono.deg u = Mono.deg v ∧ Mono.dlt u v))
    (u v : Exp (r+1)) (deg : u.degree = v.degree) :
    m.toSyn u < m.toSyn v ↔ a.toSyn (dropExp u) < a.toSyn (dropExp v) := by
  rw [hom u v deg,aff]
  have small (x : Exp (r+1)) : Mono.deg (dropExp x) ≤ x.degree :=
    (exp_degree _).trans_le (by have := drop_degree_add_last x; omega)
  have eq := liftColumn_order (a := u.degree) (small u) ((small v).trans_eq deg.symm)
  change Mono.dlt (liftExp u.degree (dropExp u)) (liftExp u.degree (dropExp v)) ↔ _ at eq
  rwa [lift_dropExp rfl,lift_dropExp deg.symm] at eq

theorem support_specializes {p : Poly K (r+1)} {v : Exp r} (hv : v ∈ (setLastOne p).support) :
    ∃ u ∈ p.support, dropExp u = v := by
  classical
  rw [p.as_sum,map_sum] at hv
  obtain ⟨u,hu,h⟩ := mem_biUnion.mp (MvPolynomial.support_sum hv)
  rw [setLastOne_monomial,support_monomial] at h
  split_ifs at h with zero
  · simp at h
  · exact ⟨u,hu,(mem_singleton.mp h).symm⟩

/-- Specialization of a monic homogeneous matrix row preserves its leading
coefficient and projects its pivot to the affine pivot. -/
theorem specialize_monic_head {m : MonomialOrder (Fin (r+1))} {a : MonomialOrder (Fin r)}
    (order : ∀ u v : Exp (r+1), u.degree = v.degree →
      (m.toSyn u < m.toSyn v ↔ a.toSyn (dropExp u) < a.toSyn (dropExp v)))
    {p : Poly K (r+1)} {d : ℕ} (hom : p.IsHomogeneous d) (one : m.Monic p) :
    a.degree (setLastOne p) = dropExp (m.degree p) ∧ a.Monic (setLastOne p) := by
  have lead := m.degree_mem_support one.ne_zero
  have coeffOne := (coeff_specialize_at hom lead).trans one.coeff_degree
  have term (u) (hu : u ∈ p.support) : Finsupp.degree u = d := by
    simpa [Finsupp.degree_eq_weight_one,Pi.one_def] using hom (mem_support_iff.mp hu)
  have head : a.degree (setLastOne p) = dropExp (m.degree p) := by
    apply a.toSyn.injective
    apply le_antisymm
    · apply a.degree_le_iff.mpr
      intro v hv
      obtain ⟨u,hu,rfl⟩ := support_specializes hv
      exact le_of_not_gt (fun lt => (m.le_degree hu).not_gt
        ((order _ _ ((term _ lead).trans (term _ hu).symm)).mpr lt))
    · exact a.le_degree (mem_support_iff.mpr (coeffOne ▸ one_ne_zero))
  exact ⟨head,by change coeff (a.degree (setLastOne p)) _ = 1; rwa [head]⟩

namespace ReturnBoundary
variable {F : Fin (r+1) → Poly K r}

/-- At the first pending fall, every earlier row specializes with its
projected head and already has a certificate of exactly that head degree
as an upper bound. No storage certificate for these rows is assumed. -/
theorem ordinary_prefix (C : ReturnBoundary F) (A : ReturnHypotheses F) (hr : 2 ≤ r)
    (a : MonomialOrder (Fin r))
    (order : ∀ u v : Exp (r+1), u.degree = v.degree →
      (C.order.toSyn u < C.order.toSyn v ↔ a.toSyn (dropExp u) < a.toSyn (dropExp v)))
    (last : ∀ u v : Exp (r+1), u.degree = v.degree →
      v (Fin.last r) < u (Fin.last r) → C.order.toSyn u < C.order.toSyn v)
    (selected : (selectedEdges C.state ((r+1)-(r+1)/2+1)).Nonempty)
    (p : Poly K (r+1)) (hp : p ∈ C.state.rows) :
    a.Monic (setLastOne p) ∧ a.degree (setLastOne p) = dropExp (C.order.degree p) ∧
      setLastOne p ∈ certificates F (a.degree (setLastOne p)).degree := by
  obtain ⟨hh,hd⟩ := quadratic_input_echelon C.H C.quadratic C.start C.one C.inputs
  have inv := C.run.invariant C.distinct C.one (fun g hg => hd g hg ▸ hh g hg)
  obtain ⟨head,one⟩ := specialize_monic_head order (inv.homogeneous p hp) (inv.monic p hp)
  have bound : (C.order.degree p).degree ≤ (r+1)-(r+1)/2 := by
    rcases C.run.older_degrees p hp with input | earlier
    · rw [hd _ input]; omega
    · obtain ⟨q,hq⟩ := selected
      obtain ⟨mem,deg⟩ := mem_filter.mp hq
      have := earlier q mem
      omega
  have free := prefall_free_heads A hr C.H C.quadratic C.specialize C.run C.one C.distinct C.inputs
    last p hp bound
  have same := drop_degree_add_last (C.order.degree p)
  rw [free,add_zero] at same
  refine ⟨one,head,?_⟩
  rw [head,same]
  exact dehomogenize_certificate C.H F C.quadratic C.specialize (inv.homogeneous p hp)
    (inv.ideal.trans (ideal_eq_of_input_echelon C.inputs) ▸ Ideal.subset_span (List.mem_iff_get.mp hp))

/-- For each new opening row the loss of ordinary degree equals the
exponent of the homogenizing variable in its pivot. Thus a free opening
pivot can join the ordinary prefix at its own certificate degree. -/
theorem opening_row (C : ReturnBoundary F) (a : MonomialOrder (Fin r))
    (order : ∀ u v : Exp (r+1), u.degree = v.degree →
      (C.order.toSyn u < C.order.toSyn v ↔ a.toSyn (dropExp u) < a.toSyn (dropExp v)))
    (graded : ∀ p : Poly K r, (a.degree p).degree = p.totalDegree)
    {d : ℕ} (B : MatrixRound C.order C.state d) {p} (hp : p ∈ B.newRows) :
    a.Monic (setLastOne p) ∧ a.degree (setLastOne p) = dropExp (C.order.degree p) ∧
    (setLastOne p).totalDegree + C.order.degree p (Fin.last r) = d ∧
    setLastOne p ∈ certificates F d := by
  obtain ⟨hh,hd⟩ := quadratic_input_echelon C.H C.quadratic C.start C.one C.inputs
  have inv := C.run.invariant C.distinct C.one (fun g hg => hd g hg ▸ hh g hg)
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_filter.mp hp).1
  obtain ⟨hom,mem⟩ := B.output_mem inv.homogeneous i
  obtain ⟨head,one⟩ := specialize_monic_head order hom (B.monic i)
  refine ⟨one,head,?_,dehomogenize_certificate C.H F C.quadratic C.specialize hom
    (inv.ideal.trans (ideal_eq_of_input_echelon C.inputs) ▸ mem)⟩
  rw [← graded,head,drop_degree_add_last,B.degree]

/-- With the square staircase on the homogenized ideal, a degree drop
in the actual first-fall matrix has affine degree D, in either parity. -/
theorem opening_drop_degree (C : ReturnBoundary F) (a : MonomialOrder (Fin r))
    (order : ∀ u v : Exp (r+1), u.degree = v.degree →
      (C.order.toSyn u < C.order.toSyn v ↔ a.toSyn (dropExp u) < a.toSyn (dropExp v)))
    (graded : ∀ p : Poly K r, (a.degree p).degree = p.totalDegree)
    (hr : 2 ≤ r)
    (square : SquareMQ.SquareStaircase (homogeneousHeads C.order (Ideal.span (Set.range C.start.get))))
    (B : MatrixRound C.order C.state ((r+1)-(r+1)/2+1))
    (selected : (selectedEdges C.state ((r+1)-(r+1)/2+1)).Nonempty)
    (minimum : ∀ q ∈ C.state.queue, (r+1)-(r+1)/2+1 ≤ (mlcm q.1 q.2).deg)
    {p} (hp : p ∈ openingRows ((r+1)-(r+1)/2) B.newRows) :
    a.Monic p ∧ p.totalDegree = (r+1)/2 ∧ p ∈ certificates F ((r+1)-(r+1)/2+1) := by
  have small := openingRows_fit _ _ p hp
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
  obtain ⟨one,_,degs,cert⟩ := C.opening_row a order graded B hg
  let D := (r+1)/2
  let gap := r+1-2*D
  have center : 2*D+gap = r+1 := by dsimp [D,gap]; omega
  have shape : D+gap+1 = (r+1)-(r+1)/2+1 := by dsimp [D,gap]; omega
  have pos : 0 < C.order.degree g (Fin.last r) := by omega
  obtain ⟨hh,hd⟩ := quadratic_input_echelon C.H C.quadratic C.start C.one C.inputs
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp (List.mem_filter.mp hg).1
  have degree : Mono.deg (C.order.degree g) = D+gap+1 := by rw [← eq,exp_degree,B.degree,shape]
  have minimal := ((C.run.new_minimal B C.distinct C.one (fun p hp => hd p hp ▸ hh p hp)
    selected minimum (degree.trans shape)).mp (List.mem_map.mpr ⟨g,hg,rfl⟩)).1
  obtain ⟨v,hv,heq⟩ := (SquareMQ.reflected_affine_heads square (by dsimp [D]; omega : 0 < D)
    center (C.order.degree g)).mp ⟨minimal,degree,pos⟩
  have free : v (Fin.last r) = 0 := (SquareMQ.mem_prefixSlice.mp hv).2.2 _ le_rfl
  have power := congrFun heq (Fin.last r)
  simp [SquareMQ.string_apply,free] at power
  exact ⟨one,by dsimp [D,gap] at *; omega,cert⟩

end ReturnBoundary
end F4Support.AffineReturns
