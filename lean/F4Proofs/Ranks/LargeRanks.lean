import F4Proofs.Ranks.ConfigOneKeep
import F4Proofs.Ranks.SmallOrderRank
import F4Proofs.Ranks.HighOrderRank
import F4Proofs.Finite.Checks.AlertGap

namespace F4Support.SquareMQ

/-- The only large-dimensional row implication still required by L2.
Both order endpoints are already covered by unconditional theorems. -/
def MiddleDecreasingRanks {n : ℕ} (J : Set (Mono (n+1))) (i : Fin (n+1)) (k : ℕ)
    (κ : ℕ → ℝ) : Prop :=
  n+1 < 900*k → 250*k < 3*(n+1) →
  ∀ y z a b, cutoff J i.val < y → z=y+1 → a=z+1 → a ≤ cutoff J (i.val+1) →
    cutoff J (i.val-1) ≤ mirrorIndex J i y+1 →
    thresholdAt J i z=thresholdAt J i y+2 → thresholdAt J i a=thresholdAt J i z+3 →
    κ z < κ a → κ a < κ y → (1:ℝ)/2 < κ y-κ z →
    0 < b → b ≤ y-cutoff J i.val → mirrorTrigger (thresholdAt J i) κ y a b →
    ConfigTwoCertificate J i y z

theorem exceptionalRanks_large_of_middle {n k : ℕ} {J : Set (Mono (n+1))}
    (hJ : SquareStaircase J) (i : Fin (n+1)) (hk : 0<k) (order : i.val+1+k=n+1)
    (hm : 5000 ≤ n+1) (span : cutoff J i.val+2 ≤ cutoff J (i.val+1))
    {r : ℕ → ℝ} (R : MirrorRootSystem (n+1) k r) {p : ℝ}
    (P : HeightPeak (smoothHeight (n+1) k) (r 0) p)
    (middle : MiddleDecreasingRanks J i k (mirrorRowError J i (mirrorDisplacement R hk P))) :
    ExceptionalRanks J i (mirrorRowError J i (mirrorDisplacement R hk P)) := by
  constructor
  · intro z y a hz yz ay cap one two za ay' _
    exact configOne_keep_of_steps hJ i hk order span R P hz yz ay cap one two (za.trans ay')
  · intro y z a b hy zy az cap one two za ay gap hb by' trig
    by_cases small : 900*k ≤ n+1
    · exact configTwoCertificate_small_order hJ i hk order hm small span R P hy zy az cap one two hb by' trig gap
    by_cases high : 3*(n+1) ≤ 250*k
    · have samples := actual_mirror_samples hJ i (by omega) order span R hk P
        (mirrorDisplacement_strictConvex hJ i hk order span R P)
      exact (configTwo_excluded_high_order hJ i hk order hm high span samples hy zy az cap one two hb by' trig).elim
    by_cases inc : mirrorIndex J i y+2 ≤ cutoff J (i.val-1)
    · exact configTwoCertificate_inc_large hJ i hk order hm (by omega) span R P hy zy az cap one two inc gap
    exact middle (by omega) (by omega) y z a b hy zy az cap (by omega) one two za ay gap hb by' trig

theorem squareMQWidth_of_scan_and_middle
    (finite : ∀ m, 100 < m → m ≤ 5000 →
      ∀ s ∈ dimensionRankFailures m, ∃ a ∈ recordedAlerts, Sum.inr a=s)
    (middle : ∀ (n : ℕ) (J : Set (Mono (n+1))), 5000 < n+1 → SquareStaircase J →
      ∀ (i : Fin (n+1)) (k : ℕ) (hk : 0<k), i.val+1+k=n+1 →
      cutoff J i.val+2 ≤ cutoff J (i.val+1) →
      ∀ {r : ℕ → ℝ} (R : MirrorRootSystem (n+1) k r) {p : ℝ}
        (P : HeightPeak (smoothHeight (n+1) k) (r 0) p),
        MiddleDecreasingRanks J i k (mirrorRowError J i (mirrorDisplacement R hk P))) :
    SquareMQWidth := by
  apply squareMQWidth_of_scan_and_large_ranks finite
  intro n J large hJ i k hk order span r R p P
  exact exceptionalRanks_large_of_middle hJ i hk order (by omega) span R P
    (middle n J large hJ i k hk order span R P)

end F4Support.SquareMQ
