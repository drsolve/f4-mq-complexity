import F4Proofs.Affine.RegularHighestParts
import F4Proofs.Homogeneous.IdealCompletion
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

namespace F4Support.AffineReturns.SquareReplay

open MvPolynomial DegreeCompletion Finset

variable {K : Type*} [Field K] {r d : ℕ}

abbrev Reducer (K : Type*) [Field K] (r : ℕ) := Exp r × Poly K r

/-- Eliminate one target against monic reducer multiples in pivot order.
Targets can be processed independently until the residual echelon step. -/
noncomputable def sweep : List (Reducer K r) → Poly K r → Poly K r
  | [], p => p
  | (u,g) :: gs, p => sweep gs (p - coeff u p • g)

/-- Symbolic pruning for a group of retained targets. Visiting a present
pivot adds all terms of its reducer to the remaining column set. -/
noncomputable def prune : List (Reducer K r) → Finset (Exp r) → List (Reducer K r)
  | [], _ => []
  | a :: gs, cols => if a.1 ∈ cols then a :: prune gs (cols ∪ a.2.support) else prune gs cols

/-- Running the smaller triangular block yields exactly the same polynomial.
A pivot outside the current symbolic support has zero coefficient. -/
theorem sweep_prune (gs : List (Reducer K r)) (cols : Finset (Exp r))
    {p : Poly K r} (inside : p.support ⊆ cols) : sweep (prune gs cols) p = sweep gs p := by
  classical
  induction gs generalizing p cols with
  | nil => rfl
  | cons a gs ih =>
    obtain ⟨u,g⟩ := a
    by_cases present : u ∈ cols
    · simp only [prune, if_pos present, sweep]
      apply ih
      intro t ht
      by_contra absent
      have rest := not_or.mp (fun h => absent (mem_union.mpr h))
      have pz := notMem_support_iff.mp (fun mem => rest.1 (inside mem))
      have gz := notMem_support_iff.mp rest.2
      exact mem_support_iff.mp ht (by simp [coeff_sub, coeff_smul, pz, gz])
    · have zero := notMem_support_iff.mp (fun mem => present (inside mem))
      simp only [prune, if_neg present, sweep, zero, zero_smul, sub_zero]
      exact ih _ inside

/-- Projecting an original pair half or reducer multiple keeps its recorded
multiplier. This identifies the homogeneous row before echelon operations. -/
theorem component_multiple (u : Exp r) (f : Poly K r) (e : ℕ) (fit : f.totalDegree ≤ e) :
    homogeneousComponent (u.degree+e) (monomial u 1 * f) =
      monomial u 1 * homogeneousComponent e f := by
  have mono := isHomogeneous_monomial (1 : K) (rfl : u.degree = u.degree)
  simpa only [homogeneousComponent_of_mem mono, if_true] using component_mul mono.totalDegree_le fit

/-- Lower-degree reducers disappear from the homogeneous learning matrix. -/
noncomputable def topReducers (d : ℕ) (gs : List (Reducer K r)) :=
  (gs.filter (fun a => a.1.degree = d)).map (fun a => (a.1, homogeneousComponent d a.2))

/-- Projection commutes with forward elimination. Within degree d the
same coefficient is read from the affine and the homogeneous target. -/
theorem sweep_top (gs : List (Reducer K r)) (p : Poly K r)
    (graded : ∀ a ∈ gs, a.2.totalDegree ≤ a.1.degree)
    (bounded : ∀ a ∈ gs, a.1.degree ≤ d) :
    homogeneousComponent d (sweep gs p) =
      sweep (topReducers d gs) (homogeneousComponent d p) := by
  induction gs generalizing p with
  | nil => rfl
  | cons a gs ih =>
    obtain ⟨u,g⟩ := a
    have fit := graded (u,g) List.mem_cons_self
    have le := bounded (u,g) List.mem_cons_self
    rw [sweep, ih _ (fun a ha => graded a (List.mem_cons_of_mem _ ha))
      (fun a ha => bounded a (List.mem_cons_of_mem _ ha)), map_sub, map_smul]
    by_cases eq : u.degree = d
    · simp [topReducers, eq, sweep, coeff_homogeneousComponent]
    · have low := homogeneousComponent_eq_zero d g (fit.trans_lt (lt_of_le_of_ne le eq))
      simp [topReducers, eq, low]

theorem sweep_mem (gs : List (Reducer K r)) (S : Submodule K (Poly K r))
    (reducers : ∀ a ∈ gs, a.2 ∈ S) {p : Poly K r} (start : p ∈ S) : sweep gs p ∈ S := by
  induction gs generalizing p with
  | nil => exact start
  | cons a gs ih =>
    exact ih (fun b hb => reducers b (List.mem_cons_of_mem _ hb))
      (S.sub_mem start (S.smul_mem _ (reducers a List.mem_cons_self)))

theorem sweep_support (gs : List (Reducer K r)) (cols : Finset (Exp r))
    (rows : ∀ a ∈ gs, a.2.support ⊆ cols) {p : Poly K r} (raw : p.support ⊆ cols) :
    (sweep gs p).support ⊆ cols := sweep_mem gs (restrictSupport K (cols : Set (Exp r))) rows raw

/-- A descending monic triangular sweep clears every listed pivot. -/
theorem sweep_zero_at_pivot (gs : List (Reducer K r)) (p : Poly K r)
    (one : ∀ a ∈ gs, coeff a.1 a.2 = 1)
    (tri : gs.Pairwise (fun a b => coeff a.1 b.2 = 0))
    {a : Reducer K r} (mem : a ∈ gs) : coeff a.1 (sweep gs p) = 0 := by
  induction gs generalizing p with
  | nil => simp at mem
  | cons first gs ih =>
    obtain ⟨later, sorted⟩ := List.pairwise_cons.mp tri
    rcases List.mem_cons.mp mem with rfl | mem
    · have hp : coeff a.1 (p - coeff a.1 p • a.2) = 0 := by
        simp [coeff_sub, coeff_smul, one a List.mem_cons_self]
      exact sweep_mem gs (LinearMap.ker (lcoeff K a.1)) later hp
    · exact ih _ (fun b hb => one b (List.mem_cons_of_mem _ hb)) sorted mem

/-- An affine residual is in the input ideal, fits the current degree and
has no remaining coefficients at reducible lower-degree columns. -/
noncomputable def residualSpace (I : Ideal (Poly K r)) (old : Set (Exp r)) (d : ℕ) :
    Submodule K (Poly K r) :=
  I.restrictScalars K ⊓ restrictTotalDegree (Fin r) K d ⊓
    ⨅ u : {u : Exp r // u.degree < d ∧ ∃ g ∈ old, g ≤ u}, LinearMap.ker (lcoeff K u.val)

/-- The hypotheses describe symbolic preprocessing and a triangular reducer
block. Coverage is required only inside the batch's chosen columns. -/
theorem sweep_mem_residualSpace {I : Ideal (Poly K r)} {old : Set (Exp r)}
    (cols : Set (Exp r)) (gs : List (Reducer K r)) (p : Poly K r)
    (one : ∀ a ∈ gs, coeff a.1 a.2 = 1) (tri : gs.Pairwise (fun a b => coeff a.1 b.2 = 0))
    (start : p ∈ I ∧ p.totalDegree ≤ d ∧ ↑p.support ⊆ cols)
    (rows : ∀ a ∈ gs, a.2 ∈ I ∧ a.2.totalDegree ≤ d ∧ ↑a.2.support ⊆ cols)
    (coverage : ∀ u ∈ cols, u.degree < d → (∃ g ∈ old, g ≤ u) → ∃ a ∈ gs, a.1 = u) :
    sweep gs p ∈ residualSpace I old d := by
  have keep : sweep gs p ∈ I.restrictScalars K ⊓ restrictTotalDegree (Fin r) K d ⊓
      restrictSupport K cols := by
    apply sweep_mem
    · intro a ha
      exact ⟨⟨(rows a ha).1, (mem_restrictTotalDegree ..).mpr (rows a ha).2.1⟩, (rows a ha).2.2⟩
    · exact ⟨⟨start.1, (mem_restrictTotalDegree ..).mpr start.2.1⟩, start.2.2⟩
  refine ⟨keep.1, (Submodule.mem_iInf _).mpr ?_⟩
  intro u
  change coeff u.val (sweep gs p) = 0
  by_contra nz
  have present : u.val ∈ cols := keep.2 (mem_support_iff.mpr nz)
  obtain ⟨a, ha, eq⟩ := coverage u.val present u.property.1 u.property.2
  exact nz (eq ▸ sweep_zero_at_pivot gs p one tri ha)

/-- At a queue boundary, a nonzero cleared residual of degree below d
would have a highest homogeneous component with a completed head divisor.
That coefficient is nonzero in the affine polynomial too. -/
theorem top_injective_on_residuals {I : Ideal (Poly K r)} {L : List (Poly K r)}
    {m : MonomialOrder (Fin r)} {s : RoundState r K} (run : MatrixRun m L s)
    (one : ∀ f ∈ L, m.Monic f) (distinct : Set.InjOn m.degree {f | f ∈ L})
    (hom : ∀ f ∈ L, f.IsHomogeneous (m.degree f).degree)
    (later : ∀ edge ∈ s.queue, d ≤ (Pairs.mlcm edge.1 edge.2).deg)
    (filtered : FilteredIdeals I (Ideal.span (Set.range L.get))) :
    Set.InjOn (homogeneousComponent d)
      (residualSpace I (m.degree '' {f | f ∈ s.rows}) d : Set (Poly K r)) := by
  intro p hp q hq same
  let h := p-q
  have mem := (residualSpace I (m.degree '' {f | f ∈ s.rows}) d).sub_mem hp hq
  apply sub_eq_zero.mp
  by_contra nz
  have top := highest_ne_zero nz
  have fit := (mem_restrictTotalDegree ..).mp mem.1.2
  have zero : homogeneousComponent d h = 0 := by simpa [h, map_sub] using sub_eq_zero.mpr same
  have lower : h.totalDegree < d := lt_of_le_of_ne fit (fun eq => top (eq ▸ zero))
  let v := homogeneousComponent h.totalDegree h
  obtain ⟨g, hg, divides⟩ := run.complete_skipped_degree distinct one hom
    (fun e he => lower.trans_le (later e he)) (homogeneousComponent_isHomogeneous _ h)
    top (filtered.symbol mem.1.1 le_rfl)
  have support := m.degree_mem_support top
  have nonzero := mem_support_iff.mp support
  change coeff (m.degree v) (homogeneousComponent h.totalDegree h) ≠ 0 at nonzero
  rw [coeff_homogeneousComponent] at nonzero
  split_ifs at nonzero with degree
  · let u : {u : Exp r // u.degree < d ∧ ∃ t ∈ m.degree '' {f | f ∈ s.rows}, t ≤ u} :=
      ⟨m.degree v, degree ▸ lower, m.degree g, ⟨g, hg, rfl⟩, divides⟩
    exact nonzero (((Submodule.mem_iInf _).mp mem.2) u)
  · exact nonzero rfl

/-- In a degree-compatible order a polynomial and its highest component
have the same leading exponent and coefficient. -/
theorem highest_pivot (m : MonomialOrder (Fin r))
    (graded : ∀ u v : Exp r, u.degree < v.degree → m.toSyn u < m.toSyn v)
    {p : Poly K r} (nz : p ≠ 0) :
    let h := homogeneousComponent p.totalDegree p
    m.degree h = m.degree p ∧ m.leadingCoeff h = m.leadingCoeff p := by
  intro h
  have hn := highest_ne_zero nz
  obtain ⟨u, present⟩ := exists_coeff_ne_zero hn
  rw [coeff_homogeneousComponent] at present
  split_ifs at present with deg
  · have lead := m.le_degree (mem_support_iff.mpr present)
    have degree : (m.degree p).degree = p.totalDegree := by
      apply le_antisymm (le_totalDegree (m.degree_mem_support nz))
      by_contra! lt
      exact lead.not_gt (graded _ _ (lt.trans_eq deg.symm))
    have keep : coeff (m.degree p) h = coeff (m.degree p) p := by
      rw [coeff_homogeneousComponent, if_pos degree]
    have eq : m.degree h = m.degree p := by
      apply m.toSyn.injective
      apply le_antisymm
      · apply m.degree_le_iff.mpr
        intro a ha
        have nonzero := mem_support_iff.mp ha
        change coeff a (homogeneousComponent p.totalDegree p) ≠ 0 at nonzero
        rw [coeff_homogeneousComponent] at nonzero
        split_ifs at nonzero
        · exact m.le_degree (mem_support_iff.mpr nonzero)
        · exact (nonzero rfl).elim
      · exact m.le_degree (mem_support_iff.mpr (keep ▸ m.coeff_degree_ne_zero_iff.mpr nz))
    exact ⟨eq, by simpa only [MonomialOrder.leadingCoeff, eq] using keep⟩
  · exact (present rfl).elim

/-- Equality of leading monomials of the two ideals, in the project's
homogeneous head representation. Regularity supplies both inclusions. -/
theorem regular_initial_heads (m : MonomialOrder (Fin r))
    (graded : ∀ u v : Exp r, u.degree < v.degree → m.toSyn u < m.toSyn v)
    (F : List (Poly K r)) (quadratic : ∀ f ∈ F, f.totalDegree ≤ 2)
    (regular : RingTheory.Sequence.IsWeaklyRegular (Poly K r) (F.map (homogeneousComponent 2))) :
    {u : Mono r | ∃ p ∈ Ideal.ofList F, p ≠ 0 ∧ (m.degree p : Mono r) = u} =
      homogeneousHeads m (Ideal.ofList (F.map (homogeneousComponent 2))) := by
  let filtered := regular_highest_parts F quadratic regular
  ext u
  constructor
  · rintro ⟨p, mem, nz, rfl⟩
    obtain ⟨eq, _⟩ := highest_pivot m graded nz
    have H := homogeneousComponent_isHomogeneous p.totalDegree p
    have term := m.degree_mem_support (highest_ne_zero nz)
    have degree : (m.degree (homogeneousComponent p.totalDegree p)).degree = p.totalDegree := by
      simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using H (mem_support_iff.mp term)
    exact ⟨_, filtered.symbol mem le_rfl, by rwa [exp_degree, ← eq, degree], highest_ne_zero nz,
      congrArg (fun t : Exp r => (t : Mono r)) eq⟩
  · rintro ⟨q, mem, hom, nz, head⟩
    obtain ⟨p, pm, fit, same⟩ := filtered.lift u.deg mem
    rw [homogeneousComponent_of_mem hom, if_pos rfl] at same
    have pn : p ≠ 0 := fun z => nz (by simpa [z] using same.symm)
    have degree := fit.eq_of_not_lt (fun lt => nz ((homogeneousComponent_eq_zero _ _ lt) ▸ same.symm))
    exact ⟨p, pm, pn, by rwa [← (highest_pivot m graded pn).1, degree, same]⟩

/-- Transfer a learned row rank profile to the same original target indices.
The replay and the full affine batch may use different lower reducer lists.
Matching top residuals and membership in the same cleared space suffice. -/
theorem replay_profile {ι : Type*} (selected : Finset ι)
    (learn full : ι → Poly K r) (replay : ↥selected → Poly K r)
    (S : Submodule K (Poly K r)) (inj : Set.InjOn (homogeneousComponent d) (S : Set (Poly K r)))
    (full_mem : ∀ a, full a ∈ S) (replay_mem : ∀ a, replay a ∈ S)
    (full_top : ∀ a, homogeneousComponent d (full a) = learn a)
    (replay_top : ∀ a, homogeneousComponent d (replay a) = learn a.val)
    (spans : Submodule.span K (Set.range (fun a : ↥selected => learn a.val)) =
      Submodule.span K (Set.range learn))
    (independent : LinearIndependent K (fun a : ↥selected => learn a.val)) :
    (∀ a, replay a = full a.val) ∧
    Submodule.span K (Set.range replay) = Submodule.span K (Set.range full) ∧
    LinearIndependent K replay ∧ Module.finrank K (Submodule.span K (Set.range full)) = selected.card := by
  have equal (a) := inj (replay_mem a) (full_mem a.val) ((replay_top a).trans (full_top a.val).symm)
  have sub : Submodule.span K (Set.range replay) ≤ S := Submodule.span_le.mpr (by
    rintro _ ⟨a, rfl⟩; exact replay_mem a)
  have mapRows :
      (Submodule.span K (Set.range replay)).map (homogeneousComponent d) =
        Submodule.span K (Set.range (fun a => homogeneousComponent d (replay a))) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  have eqSpan : Submodule.span K (Set.range replay) = Submodule.span K (Set.range full) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      exact equal a ▸ Submodule.subset_span (Set.mem_range_self a.val)
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      have hit : homogeneousComponent d (full a) ∈
          (Submodule.span K (Set.range replay)).map (homogeneousComponent d) := by
        rw [mapRows, show (fun a => homogeneousComponent d (replay a)) =
          (fun a => learn a.val) from funext replay_top, spans, full_top]
        exact Submodule.subset_span (Set.mem_range_self a)
      obtain ⟨v, hv, eq⟩ := hit
      exact inj (sub hv) (full_mem a) eq ▸ hv
  have li : LinearIndependent K replay := by
    apply LinearIndependent.of_comp (f := homogeneousComponent d)
    simpa only [Function.comp_def, replay_top] using independent
  exact ⟨equal, eqSpan, li, by rw [← eqSpan, finrank_span_eq_card li, Fintype.card_coe]⟩

/-- Polynomial data at a symbolic batch opening. Coverage concerns only
old reducible columns in the preprocessed set. The reducer list is a
monic triangular block, as produced by descending pivot enumeration. -/
structure Batch (I : Ideal (Poly K r)) (old : Set (Exp r)) (d : ℕ) where
  cols : Finset (Exp r)
  reducers : List (Reducer K r)
  one : ∀ a ∈ reducers, coeff a.1 a.2 = 1
  triangular : reducers.Pairwise (fun a b => coeff a.1 b.2 = 0)
  graded : ∀ a ∈ reducers, a.2.totalDegree ≤ a.1.degree
  bounded : ∀ a ∈ reducers, a.1.degree ≤ d
  rows : ∀ a ∈ reducers, a.2 ∈ I ∧ a.2.support ⊆ cols
  coverage : ∀ u ∈ cols, u.degree < d → (∃ g ∈ old, g ≤ u) → ∃ a ∈ reducers, a.1 = u

theorem Batch.sweep_mem {I : Ideal (Poly K r)} {old : Set (Exp r)} (B : Batch I old d)
    {p : Poly K r} (raw : p ∈ I ∧ p.totalDegree ≤ d ∧ p.support ⊆ B.cols) :
    sweep B.reducers p ∈ residualSpace I old d :=
  sweep_mem_residualSpace B.cols B.reducers p B.one B.triangular raw
    (fun a ha => ⟨(B.rows a ha).1, (B.graded a ha).trans (B.bounded a ha), (B.rows a ha).2⟩)
    B.coverage

/-- A learned profile selects original affine targets by index. Start the
replay preprocessing at the union of just their supports. The resulting
affine residual rows are independent and span exactly the full batch. -/
theorem square_batch_replay {ι : Type*} {m : MonomialOrder (Fin r)}
    {L : List (Poly K r)} {s : RoundState r K} (run : MatrixRun m L s)
    (F : List (Poly K r)) (quadratic : ∀ f ∈ F, f.totalDegree ≤ 2)
    (regular : RingTheory.Sequence.IsWeaklyRegular (Poly K r) (F.map (homogeneousComponent 2)))
    (input : Ideal.ofList (F.map (homogeneousComponent 2)) = Ideal.span (Set.range L.get))
    (one : ∀ f ∈ L, m.Monic f) (distinct : Set.InjOn m.degree {f | f ∈ L})
    (hom : ∀ f ∈ L, f.IsHomogeneous (m.degree f).degree)
    (pending : ∀ edge ∈ s.queue, d ≤ (Pairs.mlcm edge.1 edge.2).deg)
    (B : Batch (Ideal.ofList F) (m.degree '' {f | f ∈ s.rows}) d)
    (target : ι → Poly K r) (raw : ∀ a, target a ∈ Ideal.ofList F ∧
      (target a).totalDegree ≤ d ∧ (target a).support ⊆ B.cols) (keep : Finset ι) :
    let learn := fun a => sweep (topReducers d B.reducers) (homogeneousComponent d (target a))
    let full := fun a => sweep B.reducers (target a)
    let small := prune B.reducers (keep.biUnion (fun a => (target a).support))
    let replay := fun a : ↥keep => sweep small (target a.val)
    Submodule.span K (Set.range (fun a : ↥keep => learn a.val)) = Submodule.span K (Set.range learn) →
    LinearIndependent K (fun a : ↥keep => learn a.val) →
    (∀ a, replay a = full a.val) ∧
    Submodule.span K (Set.range replay) = Submodule.span K (Set.range full) ∧
    LinearIndependent K replay ∧ Module.finrank K (Submodule.span K (Set.range full)) = keep.card := by
  classical
  intro learn full small replay spans li
  have same (a : ↥keep) : replay a = full a.val :=
    sweep_prune _ _ (fun _ ht => mem_biUnion.mpr ⟨a.val, a.property, ht⟩)
  have fit (a) : full a ∈ residualSpace (Ideal.ofList F) (m.degree '' {f | f ∈ s.rows}) d :=
    B.sweep_mem (raw a)
  have projected (a) : homogeneousComponent d (full a) = learn a := sweep_top _ _ B.graded B.bounded
  exact replay_profile keep learn full replay _
    (top_injective_on_residuals run one distinct hom pending (input ▸ regular_highest_parts F quadratic regular))
    fit (fun a => same a ▸ fit a.val) projected (fun a => same a ▸ projected a.val) spans li

end F4Support.AffineReturns.SquareReplay
