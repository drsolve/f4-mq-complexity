import F4Proofs.Affine.SquareReplay
import F4Proofs.Affine.ReturnEchelon

namespace F4Support.AffineReturns.SquareReplay

open MvPolynomial DegreeCompletion ResidualEchelon

variable {K : Type*} [Field K] {r d : ℕ}
variable (m : MonomialOrder (Fin r))
  (graded : ∀ u v : Exp r, u.degree < v.degree → m.toSyn u < m.toSyn v)
  {S : Submodule K (Poly K r)}
  (bound : ∀ p ∈ S, p.totalDegree ≤ d)
  (inj : Set.InjOn (homogeneousComponent d) (S : Set (Poly K r)))

include inj in
private theorem top_ne {p : Poly K r} (hp : p ∈ S) (ne : p ≠ 0) :
    homogeneousComponent d p ≠ 0 :=
  fun z => ne (inj hp S.zero_mem (z.trans (map_zero _).symm))

include graded bound inj

/-- Nonzero residual combinations keep their pivot and its coefficient
under degree-d projection, including intermediate echelon rows. -/
theorem residual_pivot {p : Poly K r} (hp : p ∈ S) (ne : p ≠ 0) :
    m.degree (homogeneousComponent d p) = m.degree p ∧
    m.leadingCoeff (homogeneousComponent d p) = m.leadingCoeff p ∧ (m.degree p).degree = d := by
  have nz := top_ne inj hp ne
  have deg := (bound p hp).eq_of_not_lt (fun lt => nz (homogeneousComponent_eq_zero d p lt))
  have pivot := highest_pivot m graded ne
  rw [deg] at pivot
  have hit := m.coeff_degree_ne_zero_iff.mpr nz
  rw [pivot.1, coeff_homogeneousComponent] at hit
  split_ifs at hit with eq
  · exact ⟨pivot.1, pivot.2, eq⟩
  · exact (hit rfl).elim

private theorem project_insert (qs : List (Poly K r)) (p : Poly K r)
    (hp : p ∈ S) (closed : ∀ q ∈ qs, q ∈ S) (one : ∀ q ∈ qs, m.Monic q) :
    (insertRow m qs p).map (homogeneousComponent d) =
      insertRow m (qs.map (homogeneousComponent d)) (homogeneousComponent d p) := by
  let H := homogeneousComponent (R := K) (σ := Fin r) d
  induction qs generalizing p with
  | nil =>
    by_cases pn : p = 0
    · simp [pn, insertRow]
    · have nz := top_ne inj hp pn
      have piv := residual_pivot m graded bound inj hp pn
      simp only [insertRow, if_neg pn, if_neg nz, List.map_nil, List.map_cons, List.cons.injEq,
        and_true]
      change H ((m.leadingCoeff p)⁻¹ • p) = (m.leadingCoeff (H p))⁻¹ • H p
      rw [map_smul, piv.2.1]
  | cons q qs ih =>
    obtain ⟨hq, rest⟩ := List.forall_mem_cons.mp closed
    obtain ⟨monic, ones⟩ := List.forall_mem_cons.mp one
    have qp := residual_pivot m graded bound inj hq monic.ne_zero
    by_cases pn : p = 0
    · simp [pn, insertRow]
    · have nz := top_ne inj hp pn
      have pp := residual_pivot m graded bound inj hp pn
      by_cases cmp : m.toSyn (m.degree q) < m.toSyn (m.degree p)
      · have cmp' : m.toSyn (m.degree (H q)) < m.toSyn (m.degree (H p)) := by
          rwa [qp.1, pp.1]
        dsimp only [H] at cmp'
        simp only [List.map_cons, insertRow, if_neg pn, if_neg nz, if_pos cmp, if_pos cmp',
          List.cons.injEq, and_true]
        change H ((m.leadingCoeff p)⁻¹ • p) = (m.leadingCoeff (H p))⁻¹ • H p
        rw [map_smul, pp.2.1]
      · have cmp' : ¬ m.toSyn (m.degree (H q)) < m.toSyn (m.degree (H p)) := by
          rwa [qp.1, pp.1]
        dsimp only [H] at cmp'
        simp only [List.map_cons, insertRow, if_neg pn, if_neg nz, if_neg cmp, if_neg cmp',
          List.cons.injEq, true_and]
        have step := ih (p - coeff (m.degree q) p • q) (S.sub_mem hp (S.smul_mem _ hq)) rest ones
        change (insertRow m qs (p - coeff (m.degree q) p • q)).map H =
          insertRow m (qs.map H) (H p - coeff (m.degree (H q)) (H p) • H q)
        rw [qp.1]
        simpa only [H, map_sub, map_smul, coeff_homogeneousComponent, if_pos qp.2.2] using step

/-- With the same order on the retained original rows, ordinary echelon
extraction makes the same pivot and normalization choices in both runs. -/
theorem project_echelon (rows : List (Poly K r)) (closed : ∀ p ∈ rows, p ∈ S) :
    (extract m rows).map (homogeneousComponent d) = extract m (rows.map (homogeneousComponent d)) := by
  induction rows with
  | nil => rfl
  | cons p rows ih =>
    obtain ⟨hp, rest⟩ := List.forall_mem_cons.mp closed
    obtain ⟨one, _, span⟩ := extract_spec m rows
    rw [extract, project_insert m graded bound inj _ _ hp ((span S).mpr rest) one, ih rest]
    rfl

omit bound inj in
/-- On the retained original targets in their recorded order, projecting
the extracted affine list yields the learned echelon list entry by entry. -/
theorem batch_echelon {I : Ideal (Poly K r)} {old : Set (Exp r)} (B : Batch I old d)
    (faithful : Set.InjOn (homogeneousComponent d) (residualSpace I old d : Set (Poly K r)))
    (targets : List (Poly K r))
    (raw : ∀ p ∈ targets, p ∈ I ∧ p.totalDegree ≤ d ∧ p.support ⊆ B.cols) :
    let cols := Finset.univ.biUnion (fun i : Fin targets.length => (targets.get i).support)
    let replay := targets.map (sweep (prune B.reducers cols))
    let learn := targets.map (fun p => sweep (topReducers d B.reducers) (homogeneousComponent d p))
    (extract m replay).map (homogeneousComponent d) = extract m learn := by
  classical
  intro cols replay learn
  have same (p) (hp : p ∈ targets) : sweep (prune B.reducers cols) p = sweep B.reducers p := by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
    exact sweep_prune _ _ (fun _ ht => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ht⟩)
  have closed (p) (hp : p ∈ replay) : p ∈ residualSpace I old d := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rw [same q hq]
    exact B.sweep_mem (raw q hq)
  have fit (p) (hp : p ∈ residualSpace I old d) : p.totalDegree ≤ d :=
    (mem_restrictTotalDegree ..).mp hp.1.2
  rw [project_echelon m graded fit faithful replay closed]
  apply congrArg (extract m)
  change (targets.map _).map _ = targets.map _
  rw [List.map_map]
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp_apply, same p hp, sweep_top _ _ B.graded B.bounded]

end F4Support.AffineReturns.SquareReplay
