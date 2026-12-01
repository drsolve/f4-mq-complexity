import F4Proofs.Width.LargeWidth
import F4Proofs.Width.Width300
import F4Proofs.Width.Width724
import F4Proofs.Finite.Checks.BoundaryDimensions

namespace F4Support.SquareMQ

/-- A successful five-row scan gives the width in every degree. -/
theorem width_of_finite_rank_check {m : ℕ} (hm : 7 ≤ m) {J : Set (Mono m)}
    (hJ : SquareStaircase J) (ok : checkFiniteRanks m = true) (d : ℕ) :
    (reachableSlice J d).card < (m+1).choose 2 * 2^m := by
  obtain _ | n := m
  · omega
  apply width_of_exceptional_ranks_at (by omega) hJ _ d
  intro i k hk ord span r R p P
  apply exceptionalRanks_of_recorded_scan hJ i hk ord span R P
  intro t ht
  exact checkFiniteRanks_sound hJ hm ok hk
    (mirror_span_regimes hJ i (by omega) ord span).1 ht

theorem width_through_500 {m : ℕ} (lo : 2 ≤ m) (hi : m ≤ 500)
    {J : Set (Mono m)} (hJ : SquareStaircase J) (d : ℕ) :
    (reachableSlice J d).card < (m+1).choose 2 * 2^m := by
  by_cases old : m ≤ 300
  · exact width_through_300 lo old hJ d
  exact width_of_finite_rank_check (by omega) hJ (checkedRanks_through_500 m (by omega) hi) d

theorem width_through_512 {m : ℕ} (lo : 2 ≤ m) (hi : m ≤ 512)
    {J : Set (Mono m)} (hJ : SquareStaircase J) (d : ℕ) :
    (reachableSlice J d).card < (m+1).choose 2 * 2^m := by
  by_cases old : m ≤ 500
  · exact width_through_500 lo old hJ d
  exact width_of_long_rank_check (by omega) hJ (checkedLongRanks_501_512 m (by omega) hi) d

/-- Width in the remaining dimensions with gap-tested alerts. -/
theorem width_gap_dimensions {m : ℕ} (dim : m = 760 ∨ m = 882)
    {J : Set (Mono m)} (hJ : SquareStaircase J) (d : ℕ) :
    (reachableSlice J d).card < (m+1).choose 2 * 2^m := by
  have ok : checkFiniteRanks m = true := by
    rcases dim with rfl | rfl
    · exact checkedRanks_760
    · exact checkedRanks_882 hJ
  exact width_of_finite_rank_check (by omega) hJ ok d

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 724 in
/-- Only the gap between the certified dimension ranges requires replay. -/
theorem squareMQWidth_of_remaining_checks
    (checked : ∀ m, 512 < m → m < 5000 → m ≠ 724 → m ≠ 760 → m ≠ 882 →
      checkLongRanks m = true) :
    SquareMQWidth := by
  intro m hm J hJ d _
  by_cases low : m ≤ 512
  · exact width_through_512 hm low hJ d
  by_cases large : 5000 ≤ m
  · exact width_large large hJ d
  by_cases isolated : m = 724
  · subst m; exact width_724 hJ d
  by_cases gap : m = 760 ∨ m = 882
  · exact width_gap_dimensions gap hJ d
  exact width_of_long_rank_check (by omega) hJ
    (checked m (by omega) (by omega) isolated (by omega) (by omega)) d

end F4Support.SquareMQ
