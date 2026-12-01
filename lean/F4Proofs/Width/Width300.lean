import F4Proofs.Ranks.PairCertificate
import F4Proofs.Width.VerifiedWidth

namespace F4Support.SquareMQ

/-- First try the existing exponent table, then the table with the divisor
condition at a failed prefix. Both tests use the same integer thresholds. -/
private def scalarOrDivisorCheck (m k : ℕ) : Bool :=
  checkPrefixRow m k || (let ts := dimensionThresholds m k
                         checkDivisorBounds ts (divisorBounds ts))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked_long_rows {m : ℕ} (lo : 253 ≤ m) (hi : m ≤ 300) :
    (List.range' 1 ((m-1)/11)).all (scalarOrDivisorCheck m) = true := by
  interval_cases m <;> decide +kernel

/-- Strict width for every degree and every square staircase through
dimension 300. Only long rows require a certificate, where 11k < m. -/
theorem width_through_300 {m : ℕ} (lo : 2 ≤ m) (hi : m ≤ 300)
    {J : Set (Mono m)} (hJ : SquareStaircase J) (d : ℕ) :
    (reachableSlice J d).card < (m+1).choose 2 * 2^m := by
  by_cases old : m ≤ 252
  · exact width_through_252 lo old hJ d
  by_cases hd : 2 ≤ d
  · apply width_of_long_prefix_checks lo _ hJ d hd
    intro k hk km _
    have mem : k ∈ List.range' 1 ((m-1)/11) :=
      List.mem_range'.mpr ⟨k-1,by omega,by omega⟩
    have ok := List.all_eq_true.mp (checked_long_rows (by omega) hi) k mem
    left
    rcases Bool.or_eq_true_iff.mp ok with exp | guarded
    · exact hasDivisorRow_of_old_check exp
    · exact hasDivisorRow_of_check guarded
  exact width_below_two lo J d (by omega)

end F4Support.SquareMQ
