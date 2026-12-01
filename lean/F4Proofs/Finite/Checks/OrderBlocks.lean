import F4Proofs.Finite.Checks.FiniteRows

namespace F4Support.SquareMQ

/-- Start at an arbitrary order so that a single large dimension can be
certified in smaller pieces. Each piece computes its own initial row. -/
def checkRankOrders (m first count : ℕ) : Bool :=
  let r₀ := hilbertRow m first
  let r₁ := positiveDifferences 0 r₀
  let r₂ := positiveDifferences 0 r₁
  let r₃ := positiveDifferences 0 r₂
  checkRankWindow m count first r₀ r₁ r₂ r₃ (positiveDifferences 0 r₃)

private def canonicalWindow (m first count : ℕ) : Bool :=
  checkRankWindow m count first (hilbertRow m first) (hilbertRow m (first+1))
    (hilbertRow m (first+2)) (hilbertRow m (first+3)) (hilbertRow m (first+4))

private theorem window_eq_all {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (first count : ℕ) (pos : 0 < first) (room : first+count+3 ≤ m) :
    canonicalWindow m first count =
      (List.range' first count).all (fun k => (rankRowFailures m k).all recordedFailure) := by
  induction count generalizing first with
  | zero => rfl
  | succ count ih =>
    rw [List.range'_succ, List.all_cons]
    change (_ && checkRankWindow m count (first+1) _ _ _ _ _) = (_ && _)
    congr 1
    cases count with
    | zero => rfl
    | succ n =>
      rw [positiveDifferences_hilbertRow hJ (by omega) (by omega)]
      exact ih (first+1) (by omega) (by omega)

theorem checkRankOrders_eq_all {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    {first count : ℕ} (pos : 0 < first) (room : first+count+3 ≤ m) :
    checkRankOrders m first count =
      (List.range' first count).all (fun k => (rankRowFailures m k).all recordedFailure) := by
  cases count with
  | zero => rfl
  | succ n =>
    dsimp only [checkRankOrders]
    rw [positiveDifferences_hilbertRow hJ pos (by omega),
      positiveDifferences_hilbertRow hJ (by omega) (by omega),
      positiveDifferences_hilbertRow hJ (by omega) (by omega),
      positiveDifferences_hilbertRow hJ (by omega) (by omega)]
    exact window_eq_all hJ _ _ pos room

/-- Any cover of the relevant orders suffices. Overlap is harmless, and
the quantified coverage also checks the first and last order. -/
theorem checkFiniteRanks_of_order_blocks {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hm : 7 ≤ m)
    (blocks : ∀ k, 1 ≤ k → 7*k ≤ m → ∃ first count, 0 < first ∧ first+count+3 ≤ m ∧
      first ≤ k ∧ k < first+count ∧ checkRankOrders m first count = true) :
    checkFiniteRanks m = true := by
  change checkRankOrders m 1 (m/7) = true
  rw [checkRankOrders_eq_all hJ (by decide) (by omega)]
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨i,hi,eq⟩ := List.mem_range'.mp hk
  obtain ⟨first,count,fp,room,low,high,checked⟩ := blocks k (by omega) (by omega)
  rw [checkRankOrders_eq_all hJ fp room] at checked
  exact List.all_eq_true.mp checked k (List.mem_range'.mpr ⟨k-first,by omega,by omega⟩)

end F4Support.SquareMQ
