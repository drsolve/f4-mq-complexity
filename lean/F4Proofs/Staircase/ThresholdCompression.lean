import F4Proofs.Staircase.Interior
import F4Proofs.Ranks.RightSkew

namespace F4Support.SquareMQ
open Mono Finset
open scoped Classical
variable {m : ℕ}

theorem prefix_at_successor (v : Mono m) (k : Fin m) :
    prefixDegree v (k.val+1) = prefixDegree v k.val + v k := by
  have h := v.suffix_succ k.isLt
  have hle := v.suffix_le_deg k.val
  have he : (⟨k.val, k.isLt⟩ : Fin m) = k := Fin.ext rfl
  rw [he] at h
  unfold prefixDegree; omega

theorem head_offset {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    {g : Mono m} (hg : Minimal J g) {i : Fin m} (hp : 0 < g i) : cutoff J i.val < g.deg := by
  obtain ⟨w, ws, wl, wd⟩ := cutoff_witnessed hJ i
  exact wd.trans_lt (smaller_degree_of_prefix_standard hJ.1 hJ.2.1 hg
    (fun hl => hp.ne' (hl i le_rfl)) ws wl)

/-- Interior case of Theorem 6, Step 2.1, using Theorem 5's threshold slope
    and the one-unit defect allowed by the witness invariant. -/
theorem compress_from_threshold {J : Set (Mono m)} (hJ : SquareStaircase J)
    {k : Fin m} {g q : Mono m} (hg : Minimal J g) (hl : inLevel (k.val+1) g)
    (hp : 0 < g k) (hard : g.deg+2 < prefixDegree (g+q) (k.val+1))
    (rise : thresholdAt J k g.deg + 2*(prefixDegree (g+q) (k.val+1)-2-g.deg) ≤
      thresholdAt J k (prefixDegree (g+q) (k.val+1)-2))
    (defect : thresholdAt J k (prefixDegree (g+q) (k.val+1)-2) ≤ (g+q) k + 1) :
    prefixDegree q k.val ≤ 2 := by
  have hgen := generator_below_threshold hJ hg hl hp
  have add := prefix_add g q (k.val+1)
  have full : prefixDegree g (k.val+1) = g.deg := by
    have hz : g.suffix (k.val+1) = 0 := sum_eq_zero (fun i hi => hl i (mem_filter.mp hi).2)
    simp [prefixDegree, hz]
  have hq := prefix_at_successor q k
  change _ ≤ g k + q k + 1 at defect
  omega

/-- Combined threshold hypotheses, retained for callers of the original criterion. -/
def InteriorThresholdBounds {m : ℕ} (J : Set (Mono m)) (d : ℕ) : Prop :=
  ∀ q g, Reach J d (g+q) → Envelope (cutoff J) 2 (g+q) → Minimal J g →
    2 ≤ g.deg → g.deg < d → ∀ k : Fin m, k.val+1 < m →
      inLevel (k.val+1) g → 0 < g k → cutoff J k.val+2 ≤ cutoff J (k.val+1) →
      g.deg+2 < prefixDegree (g+q) (k.val+1) →
      let a := prefixDegree (g+q) (k.val+1)-2
      thresholdAt J k g.deg + 2*(a-g.deg) ≤ thresholdAt J k a ∧
      thresholdAt J k a ≤ (g+q) k + 1

theorem squareMQWidth_of_thresholds
    (bounds : ∀ (m d : ℕ) (J : Set (Mono m)), 23 < m → SquareStaircase J →
      3 ≤ d → d ≤ m+2 → InteriorThresholdBounds J d) : SquareMQWidth := by
  apply squareMQWidth_of_interior
  intro m d J hm hJ hd hi q g hr he hg low high k hk hl hp span hard
  obtain ⟨rise, defect⟩ := bounds m d J hm hJ hd hi q g hr he hg low high k hk hl hp span hard
  exact compress_from_threshold hJ hg hl hp hard rise defect

/-- The one-unit defect in the hard interior cases of Theorem 6. -/
def InteriorDefectBound {m : ℕ} (J : Set (Mono m)) (d : ℕ) : Prop :=
  ∀ q g, Reach J d (g+q) → Envelope (cutoff J) 2 (g+q) → Minimal J g →
    2 ≤ g.deg → g.deg < d → ∀ k : Fin m, k.val+1 < m →
      inLevel (k.val+1) g → 0 < g k → cutoff J k.val+2 ≤ cutoff J (k.val+1) →
      g.deg+2 < prefixDegree (g+q) (k.val+1) →
      thresholdAt J k (prefixDegree (g+q) (k.val+1)-2) ≤ (g+q) k + 1

theorem squareMQWidth_of_defect
    (defects : ∀ (m d : ℕ) (J : Set (Mono m)), 23 < m → SquareStaircase J →
      3 ≤ d → d ≤ m+2 → InteriorDefectBound J d) : SquareMQWidth := by
  apply squareMQWidth_of_thresholds
  intro m d J hm hJ hd hi q g hr he hg low high k hk hl hp span hard
  refine ⟨?_, defects m d J hm hJ hd hi q g hr he hg low high k hk hl hp span hard⟩
  obtain ⟨w, ws, wl, wd⟩ := cutoff_witnessed hJ k
  have gen := smaller_degree_of_prefix_standard hJ.1 hJ.2.1 hg
    (show ¬ inLevel k.val g from fun h => (Nat.ne_of_gt hp) (h k le_rfl)) ws wl
  apply threshold_rise hJ k (by omega) (by omega)
  exact (prefix_nonempty_iff_le_cutoff hJ ⟨k.val+1, hk⟩ _).2
    (by have cap := he (k.val+1) hk; change _ ≤ cutoff J (k.val+1); omega)

end F4Support.SquareMQ
