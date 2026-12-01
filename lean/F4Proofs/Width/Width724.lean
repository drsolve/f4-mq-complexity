import F4Proofs.Ranks.PairCertificate
import F4Proofs.Width.VerifiedWidth

namespace F4Support.SquareMQ

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem scalar_prefixes_724 (k : ℕ) (hk : 2 ≤ k) (hm : 11*k < 724) : checkPrefixRow 724 k = true := by
  have blocks (b : ℕ) (hb : b < 8) :
      (List.range' (2+8*b) 8).all (checkPrefixRow 724) = true := by
    interval_cases b <;> decide +kernel
  let r := k-2
  apply List.all_eq_true.mp (blocks (r/8) (by dsimp [r]; omega))
  exact List.mem_range'.mpr ⟨r%8, by omega, by dsimp [r]; omega⟩

/-- Only offset seven needs the preceding variable: if the last exponent
    equals 14, the preceding exponent is at least eight. -/
private def bounds724 : List (ℕ × ℕ) :=
  [(0,0),(1,0),(2,0),(5,0),(8,0),(10,0),(12,0),(14,8),(17,0),(20,0),
   (23,0),(27,0),(32,0),(39,0)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exponent_pair_row_724 : checkExponentPairs 724 1 bounds724 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 724 in
/-- The strict width bound in every degree, including the row for which
    no scalar divisor certificate exists. -/
theorem width_724 {J : Set (Mono 724)} (hJ : SquareStaircase J) (d : ℕ) :
    (reachableSlice J d).card < (725:ℕ).choose 2 * 2^724 := by
  by_cases hd : 2 ≤ d
  · apply width_of_long_prefix_checks (m := 724) (by decide) _ hJ d hd
    intro k hk hm _
    by_cases first : k = 1
    · subst k; exact Or.inr ⟨_,exponent_pair_row_724⟩
    · exact Or.inl (hasDivisorRow_of_old_check (scalar_prefixes_724 k (by omega) (by omega)))
  · exact width_below_two (by decide) J d (by omega)

end F4Support.SquareMQ
