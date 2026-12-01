import F4Proofs.Affine.SquareReplayTrace
import F4Proofs.Affine.SparseRowBudget

namespace F4Support.AffineReturns.SquareReplay

open MvPolynomial DegreeCompletion ResidualEchelon Finset Mono SquareMQ

variable {K : Type*} [Field K] {r k d : ℕ} {m : MonomialOrder (Fin r)}

/-- Every present old-divisible column is cleared, including those at degree d.
Columns outside the symbolic closure have zero coefficient throughout. -/
theorem SymbolicBatch.cleared {F : Fin k → Poly K r} {seed : Set (Poly K r)} {I : Ideal (Poly K r)}
    (B : SymbolicBatch m F I seed d) {p : Poly K r} (hp : p ∈ seed)
    {u : Exp r} {i : Fin k} (dvd : m.degree (F i) ≤ u) : coeff u (sweep B.reducers p) = 0 := by
  classical
  by_contra nz
  have mem := sweep_support B.reducers B.cols (fun a ha => (B.rows a ha).2)
    (B.seed_support hp) (mem_support_iff.mpr nz)
  let C := univ.filter fun j => m.degree (F j) ≤ u
  have ne : C.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, dvd⟩⟩
  have least (j : Fin k) (lt : j < C.min' ne) (div : m.degree (F j) ≤ u) : False :=
    lt.not_ge (min'_le C j (mem_filter.mpr ⟨mem_univ _, div⟩))
  have stored := (B.reducer_iff u _).mpr ⟨(B.present u).mp mem, C.min' ne,
    (mem_filter.mp (min'_mem C ne)).2, least, rfl⟩
  exact nz (sweep_zero_at_pivot B.reducers p B.one B.triangular stored)

/-- At a matched queue boundary, a nonstandard term that survives extraction
has a minimal head of the current degree. All strictly lower terms are standard. -/
theorem extracted_rowTerm {a h : RoundState r K} {I : Ideal (Poly K r)} {L : List (Poly K r)}
    (graded : ∀ u v : Exp r, u.degree < v.degree → m.toSyn u < m.toSyn v)
    (grevlex : ∀ u v : Exp r, u.degree = v.degree → m.toSyn u < m.toSyn v → dlt u v)
    (M : Matches a h) (input : Input m I L) (run : MatrixRun m L h)
    (minimum : ∀ e ∈ h.queue, d ≤ (Pairs.mlcm e.1 e.2).deg)
    {seed : Set (Poly K r)} (B : SymbolicBatch m a.rows.get I seed d)
    (targets : List (Poly K r)) (raw : ∀ p ∈ targets, p ∈ seed)
    {p : Poly K r} (out : p ∈ extract m (targets.map (sweep B.reducers)))
    (deg : (m.degree p).degree = d) {u : Exp r} (mem : u ∈ p.support) :
    SparseRow.RowTerm (homogeneousHeads m (Ideal.span (Set.range L.get))) (m.degree p) u := by
  let J := homogeneousHeads m (Ideal.span (Set.range L.get))
  have clear (g) (hg : g ∈ h.rows) (dv : m.degree g ≤ u) : False := by
    rw [← M.rows] at hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hf
    have eq := head_top graded (a.rows.get i)
    let S := LinearMap.ker (lcoeff K u)
    have every : ∀ v ∈ targets.map (sweep B.reducers), v ∈ S := by
      intro _ hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact B.cleared (raw w hw) (eq ▸ dv)
    exact mem_support_iff.mp mem (((extract_spec m _).2.2 S).mpr every p out)
  have excludes (w : Mono r) (hw : w ∈ J) (low : w.deg < d) (dvd : w ≤ u) : False := by
    obtain ⟨f, ideal, hom, nz, eq⟩ := hw
    obtain ⟨g, hg, div⟩ := run.complete_skipped_degree input.distinct input.monic input.hom
      (fun e he => low.trans_le (minimum e he)) hom nz ideal
    exact clear g hg (fun i => (div i).trans (congrFun eq i ▸ dvd i))
  have nz : p ≠ 0 := (extract_spec m _).1 p out |>.ne_zero
  have bound := (le_totalDegree mem).trans_eq (highest_degree m graded p nz).symm
  by_cases same : u = m.degree p
  · exact Or.inl (Or.inl (congrArg (fun x : Exp r => (x : Mono r)) same))
  by_cases eq : u.degree = (m.degree p).degree
  · have lt := lt_of_le_of_ne (m.le_degree mem) (fun e => same (m.toSyn.injective e))
    refine Or.inl (Or.inr ⟨(exp_degree _).trans (eq.trans (exp_degree _).symm), grevlex _ _ eq lt, ?_⟩)
    by_cases hj : (u : Mono r) ∈ J
    · right
      refine ⟨hj, fun w hw div => ?_⟩
      by_contra ne
      exact excludes w hw ((degree_lt_of_proper_divisor div ne).trans_eq ((exp_degree u).trans (eq.trans deg))) div
    · exact Or.inl hj
  · have low := lt_of_le_of_ne bound eq
    exact Or.inr ⟨(exp_degree _).trans_lt (low.trans_eq (exp_degree _).symm),
      fun hu => excludes _ hu ((exp_degree _).trans_lt (low.trans_eq deg)) le_rfl⟩

end F4Support.AffineReturns.SquareReplay
