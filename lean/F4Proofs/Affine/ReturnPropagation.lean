import F4Proofs.Affine.ReturnTable

namespace F4Support.AffineReturns
open MvPolynomial Finset DegreeCompletion Pairs
variable {K : Type*} [Field K] {r k b : ℕ}

namespace ReturnTable

/-- When the two input degrees are covered, Schur extraction produces rows of
degree at most b. Keeping a divisor of each opening head clears its entire
cone of columns in every linear combination of the extracted rows. -/
theorem surviving_span (B : ReturnTable K r k (b+1)) {rows : List (Poly K r)}
    (out : B.IsOutput rows) (m : MonomialOrder (Fin (r+1))) (s : RoundState (r+1) K)
    (kept : ∀ g ∈ s.rows, ∃ i, B.head i ≤ (dropExp (m.degree g) : Mono r))
    (covered : ∀ u : Mono r, b < u.deg → u.deg ≤ b+2 → ∃ i, B.head i ≤ u) :
    Submodule.span K (Set.range rows.get) ≤ clearedSpace m s ⊓ restrictTotalDegree (Fin r) K b := by
  apply B.output_space out
  intro j
  constructor
  · intro g hg u dvd
    obtain ⟨i,hi⟩ := kept g hg
    have ne : B.tail j ≠ u := by
      intro eq
      apply B.tail_irreducible j i
      rw [eq]
      exact hi.trans dvd
    simp [coeff_monomial,ne]
  · apply (mem_restrictTotalDegree ..).mpr
    apply (totalDegree_monomial_le _ _).trans
    change (B.tail j).degree ≤ b
    by_contra! large
    have td := B.tail_degree j
    obtain ⟨i,dvd⟩ := covered (B.tail j) (by simpa [exp_degree] using large)
      (by simpa [exp_degree] using td)
    exact B.tail_irreducible j i dvd

/-- Coverage at a given degree follows from the stored minimal generators
and the completed standard slice. The index predicate may restrict the
choice to the prefix preceding insertion of the active layer. -/
theorem covered_degree (B : ReturnTable K r k e) (J : Set (Mono r)) (d : ℕ)
    (prefixIndex : Fin k → Prop)
    (minimal : ∀ g, SquareMQ.Minimal J g → ∃ i, prefixIndex i ∧ B.head i ≤ g)
    (filled : ∀ u ∈ SquareMQ.standardSlice J d, ∃ i, prefixIndex i ∧ B.head i = u)
    (u : Mono r) (degree : u.deg = d) : ∃ i, prefixIndex i ∧ B.head i ≤ u := by
  classical
  by_cases mem : u ∈ J
  · obtain ⟨g,hg,dvd⟩ := SquareMQ.exists_minimal_divisor mem
    obtain ⟨i,hi,le⟩ := minimal g hg
    exact ⟨i,hi,le.trans dvd⟩
  · obtain ⟨i,hi,eq⟩ := filled u (mem_filter.mpr ⟨mem_degSlice.mpr degree,mem⟩)
    exact ⟨i,hi,eq.le⟩

/-- If the standard slice has the predicted Hilbert count, distinct output
heads of the computed degree fill the slice. Minimal generators retained in
storage already exclude every nonstandard monomial from the output. -/
theorem fills_standard_layer (B : ReturnTable K r k e) (J : Set (Mono r))
    {rows : List (Poly K r)} (out : B.IsOutput rows)
    (minimal : ∀ u, SquareMQ.Minimal J u → ∃ i, B.head i ≤ u)
    (hilbert : (SquareMQ.standardSlice J b).card = layer (r+1) b)
    (count : rows.length = layer (r+1) b)
    (degree : ∀ p ∈ Submodule.span K (Set.range rows.get), p ≠ 0 → p.totalDegree = b)
    (graded : ∀ i, (B.order.degree (rows.get i)).degree = (rows.get i).totalDegree)
    (one : ∀ i, B.order.Monic (rows.get i)) (unique : Function.Injective (fun i => B.order.degree (rows.get i))) :
    univ.image (fun i => (B.order.degree (rows.get i) : Mono r)) = SquareMQ.standardSlice J b := by
  classical
  let heads := fun i => (B.order.degree (rows.get i) : Mono r)
  have inj : Function.Injective heads := fun i j eq => unique (Finsupp.ext (congrFun eq))
  apply eq_of_subset_of_card_le
  · rintro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    have hi : rows.get i ∈ Submodule.span K (Set.range rows.get) :=
      Submodule.subset_span (Set.mem_range_self i)
    refine mem_filter.mpr ⟨mem_degSlice.mpr ((exp_degree _).trans ((graded i).trans
      (degree _ hi (one i).ne_zero))),?_⟩
    intro hit
    obtain ⟨g,hg,dvd⟩ := SquareMQ.exists_minimal_divisor hit
    obtain ⟨l,hl⟩ := minimal g hg
    let T := B.order.degree (rows.get i)
    have vanish := B.output_space out (LinearMap.ker (lcoeff K T)) (by
      intro j
      have ne : B.tail j ≠ T := fun eq => B.tail_irreducible j l (eq.symm ▸ hl.trans dvd)
      change coeff T (monomial (B.tail j) (1 : K)) = 0
      simp [coeff_monomial,ne]) hi
    exact (B.order.coeff_degree_ne_zero_iff.mpr (one i).ne_zero) vanish
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,hilbert,count]

/-- A polynomial return table propagates an initialized kernel through a
whole degree layer. The remaining state data describe storage, coverage,
and the ordinary echelon output; rank and minimum certificate degrees
are derived. -/
theorem propagate (B : ReturnTable K r k (b+1)) {F : Fin (r+1) → Poly K r}
    (A : ReturnHypotheses F) (low : 2*(b+1) ≤ r+1)
    {m : MonomialOrder (Fin (r+1))} (H : Fin (r+1) → Poly K (r+1))
    (quad : ∀ i, (H i).IsHomogeneous 2) (spec : ∀ i, setLastOne (H i) = F i)
    {L : List (Poly K (r+1))} {s : RoundState (r+1) K}
    (run : MatrixRun m L s) (one : ∀ g ∈ L, m.Monic g) (distinct : Set.InjOn m.degree {g | g ∈ L})
    (inputs : Submodule.span K (Set.range L.get) = Submodule.span K (Set.range H))
    (later : ∀ p ∈ s.queue, b < (mlcm p.1 p.2).deg)
    (kept : ∀ g ∈ s.rows, ∃ i, B.head i ≤ (dropExp (m.degree g) : Mono r))
    {oldEnd layerStart : ℕ} (certDegree : Fin k → ℕ)
    (cert : ∀ i, B.stored i ∈ certificates F (certDegree i))
    (ordinary : ∀ i : Fin k, i.val < oldEnd → certDegree i ≤ (B.head i).deg)
    (previous : ∀ i : Fin k, oldEnd ≤ i.val → i.val < layerStart →
      b+2 ≤ (B.head i).deg ∧ certDegree i ≤ r+1-b)
    (current : ∀ i : Fin k, layerStart ≤ i.val → (B.head i).deg = b+1 ∧ certDegree i ≤ r+1-b)
    (upper : ∀ u : Mono r, u.deg = b+2 → ∃ i : Fin k, i.val < layerStart ∧ B.head i ≤ u)
    (filled : ∀ u : Mono r, u.deg = b+1 → ∃ i, B.head i ≤ u)
    (oldFit : ∀ p ∈ B.active, p.totalDegree ≤ r+1-(b+1))
    (oldKernel : rowClasses F _ B.active oldFit = LinearMap.ker (nextZ F (r+1-(b+1))))
    {rows : List (Poly K r)} (out : B.IsOutput rows)
    (monic : ∀ i, B.order.Monic (rows.get i)) (unique : Function.Injective (fun i => B.order.degree (rows.get i))) :
    (∃ fit, rowClasses F (r+1-b) rows fit = LinearMap.ker (nextZ F (r+1-b))) ∧
    rows.length = layer (r+1) b ∧ ∀ p ∈ Submodule.span K (Set.range rows.get), p ≠ 0 →
      p.totalDegree = b ∧ ∀ d, p ∈ certificates F d ↔ r+1-b+1 ≤ d := by
  have space := B.surviving_span out m s kept (fun u lo hi => by
    by_cases eq : u.deg = b+1
    · exact filled u eq
    · obtain ⟨i,_,dvd⟩ := upper u (by omega)
      exact ⟨i,dvd⟩)
  have mem (p) (hp : p ∈ rows) := space (Submodule.subset_span (List.mem_iff_get.mp hp))
  have small (p) (hp : p ∈ rows) := (mem_restrictTotalDegree ..).mp (mem p hp).2
  have eqt : r+1-(b+1)+1 = r+1-b := by omega
  let M := B.reduction certDegree cert (by omega : b+1+1 ≤ r+1-(b+1)+1) ordinary
    (by simpa only [eqt] using previous) (by simpa only [eqt] using current) upper out
  obtain ⟨kernel,count,degrees⟩ := M.layer_step A low (clearedSpace m s)
    (fun d hd p hp hc => cleared_certificate_zero H quad spec run one distinct inputs
      (fun q hq => hd.trans_lt (later q hq)) hp hc) oldFit oldKernel
    (fun p hp => (mem p hp).1) small B.order monic unique
  exact ⟨⟨_,kernel⟩,count,degrees⟩

end ReturnTable
end F4Support.AffineReturns
