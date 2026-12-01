import F4Proofs.Finite.Checks.RankScan
import F4Proofs.Finite.Checks.AlertWitness

namespace F4Support.SquareMQ

/-- A span of at least two forces 2k+1 ≤ D and 2D ≤ m. -/
def dimensionRankFailures (m : ℕ) : List (Sum ℕ T10Alert) :=
  (List.range' 1 ((m-2)/4)).flatMap (rankRowFailures m)

theorem mem_dimensionRankFailures {n : ℕ} {J : Set (Mono (n+1))} (hJ : SquareStaircase J)
    (i : Fin (n+1)) (hi : i.val+1 < n+1) (span : cutoff J i.val+2 ≤ cutoff J (i.val+1))
    {alert} (row : alert ∈ rankRowFailures (n+1) (n+1-(i.val+1))) :
    alert ∈ dimensionRankFailures (n+1) := by
  let k := n+1-(i.val+1)
  have ord : i.val+1+k=n+1 := by dsimp [k]; omega
  have alive := (prefix_nonempty_iff_le_cutoff hJ (⟨i.val+1,hi⟩ : Fin (n+1))
    (cutoff J i.val+2)).mpr span
  have peak := peak_lower_of_span hJ i ord alive
  have half := cutoff_double_le hJ i
  apply List.mem_flatMap.mpr
  refine ⟨k,List.mem_range'.mpr ⟨k-1,?_,?_⟩,row⟩ <;> dsimp [k] at * <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
/-- Exact agreement of the complete scan with the recorded alert table in
dimensions 2 through 100, including both the Config I and Config II tests. -/
theorem rankScan_complete_through_100 (m : ℕ) (low : 2 ≤ m) (high : m ≤ 100) :
    dimensionRankFailures m = ((recordedAlerts.filter (fun a => a.m = m)).map Sum.inr) := by
  interval_cases m <;> decide +kernel

private theorem checked_below_first_survivor {a : T10Alert} (ha : a ∈ recordedAlerts)
    (small : a.m < 276) : checkAlertBoundary a = true := by
  by_contra! fail
  have survives : a ∈ remainingBoundaryAlerts := List.mem_filter.mpr
    ⟨ha,by simpa only [Bool.not_eq_true'] using Bool.eq_false_iff.mpr fail⟩
  rw [remainingBoundaryAlerts_eq] at survives
  simp only [List.mem_cons,List.not_mem_nil,or_false] at survives
  rcases survives with h | h | h | h <;> subst a <;> norm_num at small

/-- Every trigger up to dimension 100 is discharged by the integer ratio
bound or by a strict grevlex comparison at a recorded alert. -/
theorem exceptionalRanks_through_100 {n : ℕ} {J : Set (Mono (n+1))} (hJ : SquareStaircase J)
    (small : n+1 ≤ 100) (i : Fin (n+1)) (hi : i.val+1 < n+1)
    (span : cutoff J i.val+2 ≤ cutoff J (i.val+1)) (κ : ℕ → ℝ) : ExceptionalRanks J i κ := by
  have covered {s} (mem : s ∈ rankRowFailures (n+1) (n+1-(i.val+1))) :
      ∃ a ∈ recordedAlerts, Sum.inr a = s := by
    have allRows := mem_dimensionRankFailures hJ i hi span mem
    rw [rankScan_complete_through_100 (n+1) (by omega) small] at allRows
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp allRows
    exact ⟨a,(List.mem_filter.mp ha).1,eq⟩
  apply exceptionalRanks_of_rankScan hJ i hi span κ
  · intro A mem; obtain ⟨a,_,eq⟩ := covered mem; cases eq
  · intro y z a b q hy zy az _ _ _ _ _ _ _ _ _ mem
    obtain ⟨alert,ha,eq⟩ := covered mem
    obtain rfl := Sum.inr.inj eq
    right
    have pass := checked_below_first_survivor ha (by change n+1 < 276; omega)
    have len : (hilbertRow (n+1) (n+1-(i.val+1)+1)).length = cutoff J i.val+1 := by
      rw [hilbertRow_correct hJ i (n+1-(i.val+1)+1) (by omega)]; simp
    simpa only [checkAlertBoundary,Nat.add_sub_cancel,len,Nat.add_one_sub_one,
      show n+1-(n+1-(i.val+1))-1=i.val by omega,
      show cutoff J i.val+(a-cutoff J i.val-2)=y by omega,
      show cutoff J i.val+(a-cutoff J i.val-1)=z by omega] using pass

end F4Support.SquareMQ
