import F4Proofs.Affine.SquareReplay
import F4Proofs.Affine.ReturnColumns

namespace F4Support.AffineReturns.SquareReplay

open MvPolynomial DegreeCompletion Finset

variable {K : Type*} [Field K] {r d k : ℕ}

/-- An affine batch whose columns and reducer rows are the ones generated
by recursive earliest-divisor preprocessing on the supplied seed rows. -/
structure SymbolicBatch (m : MonomialOrder (Fin r)) (stored : Fin k → Poly K r)
    (I : Ideal (Poly K r)) (seed : Set (Poly K r)) (d : ℕ)
    extends Batch I (Set.range (fun i => m.degree (stored i))) d where
  present : ∀ u, u ∈ cols ↔ presentColumn m stored seed u
  matrix : seed ∪ {v | ∃ a ∈ reducers, a.2 = v} = matrixRows m stored seed
  descending : reducers.Pairwise (fun a b => m.toSyn b.1 < m.toSyn a.1)
  reducer_iff : ∀ u v, (u, v) ∈ reducers ↔ presentColumn m stored seed u ∧
    ∃ i, m.degree (stored i) ≤ u ∧ (∀ j < i, ¬ m.degree (stored j) ≤ u) ∧ halfRow m (stored i) u = v

theorem SymbolicBatch.seed_support {m : MonomialOrder (Fin r)} {stored : Fin k → Poly K r}
    {I : Ideal (Poly K r)} {seed : Set (Poly K r)} (B : SymbolicBatch m stored I seed d)
    {p : Poly K r} (hp : p ∈ seed) : p.support ⊆ B.cols :=
  fun u hu => (B.present u).mpr (.seed ⟨p, hp, u, hu, rfl⟩)

/-- Instantiating a recorded multiple with an affine basis element
recovers the learned half-row at its recorded degree. -/
theorem project_halfRow (m : MonomialOrder (Fin r))
    (graded : ∀ u v : Exp r, u.degree < v.degree → m.toSyn u < m.toSyn v)
    {p : Poly K r} (nz : p ≠ 0) {u : Exp r} (dvd : m.degree p ≤ u) :
    homogeneousComponent u.degree (halfRow m p u) =
      halfRow m (homogeneousComponent p.totalDegree p) u := by
  let h := homogeneousComponent p.totalDegree p
  have eq : m.degree h = m.degree p := (highest_pivot m graded nz).1
  have term := m.coeff_degree_ne_zero_iff.mpr (highest_ne_zero nz)
  rw [coeff_homogeneousComponent] at term
  split_ifs at term with top
  · change (m.degree h).degree = p.totalDegree at top
    rw [eq] at top
    have degree : (u-m.degree p).degree + p.totalDegree = u.degree := by
      rw [← top, ← map_add, tsub_add_cancel_of_le dvd]
    change homogeneousComponent u.degree (monomial (u-m.degree p) 1 * p) = monomial (u-m.degree h) 1 * h
    rw [eq, ← degree]
    exact component_multiple _ _ _ le_rfl
  · exact (term rfl).elim

private noncomputable def descendingEnumeration (α : Type*) [Fintype α] [LinearOrder α] :
    { l : List α // l.Pairwise (· > ·) ∧ ∀ u, u ∈ l } :=
  ⟨univ.sort (· ≥ ·), (sortedGT_sort univ).pairwise, fun u => (mem_sort _).mpr (mem_univ u)⟩

/-- Construct the triangular block from the stored polynomials and seeds.
Every present reducible column contributes exactly its earliest divisor's
multiple, ordered by descending leading monomial. -/
noncomputable def symbolicBatch (m : MonomialOrder (Fin r)) (stored : Fin k → Poly K r)
    (I : Ideal (Poly K r)) (seed : Set (Poly K r))
    (one : ∀ i, m.Monic (stored i)) (inIdeal : ∀ i, stored i ∈ I)
    (graded : ∀ i, (stored i).totalDegree ≤ (m.degree (stored i)).degree)
    (small : ∀ p ∈ seed, p.totalDegree ≤ d) : SymbolicBatch m stored I seed d := by
  classical
  let head (i : Fin k) : Mono r := m.degree (stored i)
  let tails := fun i (v : Mono r) => ∃ a ∈ (stored i).support, (a : Mono r) = v
  let seeds := fun v : Mono r => ∃ p ∈ seed, ∃ a ∈ p.support, (a : Mono r) = v
  have hs (v) (hv : seeds v) : v.deg ≤ d := by
    obtain ⟨p, hp, a, ha, rfl⟩ := hv
    exact (exp_degree _).trans_le ((le_totalDegree ha).trans (small p hp))
  have ht (i v) (hv : tails i v) : v.deg ≤ (head i).deg := by
    obtain ⟨a, ha, rfl⟩ := hv
    exact (exp_degree _).trans_le ((le_totalDegree ha).trans ((graded i).trans_eq (exp_degree _).symm))
  let cols := (presentSet head tails seeds d).image Finsupp.equivFunOnFinite.symm
  have present (u : Exp r) : u ∈ cols ↔ presentColumn m stored seed u := by
    change u ∈ Finset.image _ _ ↔ _
    rw [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (mem_presentSet hs ht v).mp hv
    · intro hu
      exact ⟨_, (mem_presentSet hs ht _).mpr hu, Finsupp.equivFunOnFinite.symm_apply_apply u⟩
  let pivots := cols.filter (fun u => ∃ i, m.degree (stored i) ≤ u)
  let choices (u : ↥pivots) := univ.filter (fun i => m.degree (stored i) ≤ u.val)
  have nonempty (u : ↥pivots) : (choices u).Nonempty := by
    obtain ⟨i, hi⟩ := (mem_filter.mp u.property).2
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let first (u : ↥pivots) := (choices u).min' (nonempty u)
  have divides (u : ↥pivots) : m.degree (stored (first u)) ≤ u.val :=
    (mem_filter.mp (min'_mem (choices u) (nonempty u))).2
  have earliest (u : ↥pivots) (j : Fin k) (lt : j < first u) (dv : m.degree (stored j) ≤ u.val) : False :=
    lt.not_ge (min'_le (choices u) j (mem_filter.mpr ⟨mem_univ _, dv⟩))
  let entry (u : ↥pivots) : Reducer K r := (u.val, halfRow m (stored (first u)) u.val)
  have shape (u : ↥pivots) := half_head m (one (first u)) (divides u)
  have rowMem (u : ↥pivots) : (entry u).2 ∈ matrixRows m stored seed :=
    Or.inr ⟨u.val, (present _).mp (mem_filter.mp u.property).1, first u, divides u, earliest u, rfl⟩
  letI : LinearOrder ↥pivots := LinearOrder.lift' (fun u : ↥pivots => m.toSyn u.val)
    (fun _ _ eq => Subtype.ext (m.toSyn.injective eq))
  let sorted := descendingEnumeration ↥pivots
  let order := sorted.val
  have allMem (u : ↥pivots) : u ∈ order := sorted.property.2 u
  refine { cols := cols, reducers := order.map entry, present := present,
           one := ?_, triangular := ?_, graded := ?_, bounded := ?_, rows := ?_, coverage := ?_,
           matrix := ?_, descending := List.pairwise_map.mpr sorted.property.1, reducer_iff := ?_ }
  · intro a ha
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    simpa only [(shape u).1, entry] using (shape u).2.coeff_degree
  · apply List.pairwise_map.mpr
    apply sorted.property.1.imp
    intro u v lt
    apply m.coeff_eq_zero_of_lt
    rw [(shape v).1]
    exact lt
  · intro a ha
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    let g := stored (first u)
    let q := u.val - m.degree g
    have deg : q.degree + (m.degree g).degree = u.val.degree := by
      rw [← map_add, tsub_add_cancel_of_le (divides u)]
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add (totalDegree_monomial_le q (1 : K))
      (graded (first u))).trans_eq deg)
  · intro a ha
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    exact (exp_degree _).symm.trans_le
      (preColumn_degree_le head tails seeds hs ht ((present _).mp (mem_filter.mp u.property).1))
  · intro a ha
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    refine ⟨I.mul_mem_left _ (inIdeal _), fun _ hv => (present _).mpr ?_⟩
    exact present_of_matrix_pivot m stored seed (Submodule.subset_span (rowMem u)) (mem_support_iff.mp hv)
  · rintro u hu _ ⟨_, ⟨i, rfl⟩, dvd⟩
    let t : ↥pivots := ⟨u, mem_filter.mpr ⟨hu, i, dvd⟩⟩
    exact ⟨entry t, List.mem_map.mpr ⟨t, allMem t, rfl⟩, rfl⟩
  · ext v
    constructor
    · rintro (hv | ⟨a, ha, rfl⟩)
      · exact Or.inl hv
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
        exact rowMem u
    · rintro (hv | ⟨u, hu, i, dvd, least, rfl⟩)
      · exact Or.inl hv
      · let t : ↥pivots := ⟨u, mem_filter.mpr ⟨(present _).mpr hu, i, dvd⟩⟩
        have eq : first t = i := le_antisymm (min'_le (choices t) i (mem_filter.mpr ⟨mem_univ _, dvd⟩))
          (le_of_not_gt fun lt => least _ lt (divides t))
        exact Or.inr ⟨entry t, List.mem_map.mpr ⟨t, allMem t, rfl⟩,
          congrArg (fun j => halfRow m (stored j) u) eq⟩
  · intro u v
    constructor
    · rintro h
      obtain ⟨t, _, eq⟩ := List.mem_map.mp h
      cases eq
      exact ⟨(present _).mp (mem_filter.mp t.property).1, _, divides t, earliest t, rfl⟩
    · rintro ⟨hu, i, dvd, least, rfl⟩
      let t : ↥pivots := ⟨u, mem_filter.mpr ⟨(present _).mpr hu, i, dvd⟩⟩
      have eq : first t = i := le_antisymm (min'_le (choices t) i (mem_filter.mpr ⟨mem_univ _, dvd⟩))
        (le_of_not_gt fun lt => least _ lt (divides t))
      exact List.mem_map.mpr ⟨t, allMem t, Prod.ext rfl (congrArg (fun j => halfRow m (stored j) u) eq)⟩

end F4Support.AffineReturns.SquareReplay
