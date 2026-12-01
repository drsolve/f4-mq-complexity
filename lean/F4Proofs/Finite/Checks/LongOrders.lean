import F4Proofs.Width.LargeWidth
import F4Proofs.Hilbert.LongSpan
import F4Proofs.Finite.Checks.OrderBlocks

namespace F4Support.SquareMQ

/-- Configuration II needs three degrees after the lower cutoff. -/
def checkLongRanks (m : ℕ) : Bool := checkRankOrders m 1 ((m-1)/11)

private theorem window_shorten (m small : ℕ) {total : ℕ} (size : small ≤ total)
    (k : ℕ) (a b c d e : List ℕ) (ok : checkRankWindow m total k a b c d e = true) :
    checkRankWindow m small k a b c d e = true := by
  induction small generalizing total k a b c d e with
  | zero => rfl
  | succ small ih =>
    cases total with
    | zero => omega
    | succ total =>
      simp only [checkRankWindow,Bool.and_eq_true] at ok ⊢
      exact ⟨ok.1, ih (by omega) _ _ _ _ _ _ ok.2⟩

theorem checkLongRanks_of_checkFiniteRanks {m : ℕ} (ok : checkFiniteRanks m = true) :
    checkLongRanks m = true :=
  window_shorten m ((m-1)/11) (total := m/7) (by omega) 1 _ _ _ _ _ ok

/-- The short rows need no numerical check. Configuration I is uniform,
and three consecutive degrees for Configuration II cannot fit. -/
theorem width_of_long_rank_check {m : ℕ} (hm : 7 ≤ m) {J : Set (Mono m)}
    (hJ : SquareStaircase J) (ok : checkLongRanks m = true) (d : ℕ) :
    (reachableSlice J d).card < (m+1).choose 2 * 2^m := by
  obtain _ | n := m
  · omega
  apply width_of_exceptional_ranks_at (by omega) hJ _ d
  intro i k hk ord span r R p P
  by_cases long : cutoff J i.val+3 ≤ cutoff J (i.val+1)
  · have bound := codimension_of_long_span hJ i ord (by omega) long
    unfold checkLongRanks at ok
    rw [checkRankOrders_eq_all hJ (by decide) (by omega)] at ok
    have mem : k ∈ List.range' 1 ((n+1-1)/11) :=
      List.mem_range'.mpr ⟨k-1,by omega,by omega⟩
    apply exceptionalRanks_of_recorded_scan hJ i hk ord span R P
    intro t ht
    exact (recordedFailure_spec t).mp (List.all_eq_true.mp (List.all_eq_true.mp ok k mem) t ht)
  · constructor
    · intro z y a hz yz ay cap one two za ay' _
      exact configOne_keep_of_steps hJ i hk ord span R P hz yz ay cap one two (za.trans ay')
    · intro y z a b hy zy az cap
      omega

end F4Support.SquareMQ
