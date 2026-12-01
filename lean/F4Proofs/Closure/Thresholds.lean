import F4Proofs.Closure.Configurations
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace F4Support.SquareMQ

/-- L1.4. A strictly increasing smooth chord increment, together with the
    one-sided rounding errors, controls the integer difference. The fourth
    error is allowed to exceed one at the zero endpoint. -/
theorem rounded_increment {delta : ℤ} {ky kA kAb kyb : ℝ}
    (ky₁ : ky ≤ 1) (kA₀ : 0 < kA) (kAb₁ : kAb ≤ 1) (kyb₀ : 0 < kyb)
    (chord : 0 < -(delta : ℝ) + (ky-kA) + (kAb-kyb)) :
    delta ≤ 1 ∧ (delta = 1 → kA < ky ∧ kyb < kAb) := by
  have h : (delta : ℝ) < 2 := by linarith
  have hi : delta < 2 := by exact_mod_cast h
  constructor
  · omega
  · rintro rfl
    norm_num at chord
    constructor <;> linarith

/-- The exact loss accounting in Step 2.5 after exclusion of a second defect. -/
theorem defect_cases {eta delta gen tail : ℤ} (he : eta ≤ 1) (hd : delta ≤ 1)
    (hg : 0 ≤ gen) (ht : 0 ≤ tail)
    (blocked : ¬ (eta = 1 ∧ delta = 1 ∧ gen = 0))
    (bad : 0 < eta + delta - gen - tail) :
    tail = 0 ∧ eta + delta - gen = 1 ∧
      ((eta = 0 ∧ delta = 1 ∧ gen = 0) ∨
       (eta = 1 ∧ delta = 1 ∧ gen = 1) ∨
       (eta = 1 ∧ delta = 0 ∧ gen = 0)) := by omega

/-- One lower comparison step for the ratio recurrence. The upper bound
    on the coefficient of the negative term gives a lower bound on the step. -/
theorem ratio_update_lower {a aMax l lMax x r : ℝ}
    (ha : a ≤ aMax) (hl : 0 ≤ l) (hlMax : l ≤ lMax)
    (hx : 0 < x) (hx1 : x ≤ 1) (hxr : x ≤ r) :
    1-aMax+lMax*(1-1/x) ≤ 1-a+l*(1-1/r) := by
  have hr : 0 < r := lt_of_lt_of_le hx hxr
  have hxneg : 1-1/x ≤ 0 := by
    have hi : 1 ≤ 1/x := (le_div_iff₀ hx).2 (by simpa using hx1)
    linarith
  have h_inv : 1/r ≤ 1/x := one_div_le_one_div_of_le hx hxr
  have h1 := mul_le_mul_of_nonpos_right hlMax hxneg
  have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_left h_inv (1 : ℝ)) hl
  linarith

/-- Index accounting for a run of positive lower iterates. The first
    ratio tested is a(n+1)/a(n), and s tests extend positivity to n+s. -/
theorem positive_through_updates {a : ℕ → ℝ} {n s : ℕ}
    (peak : 0 < a n) (hr : ∀ i, i < s → 0 < a (n+i+1) / a (n+i)) :
    0 < a (n+s) := by
  induction s with
  | zero => simpa using peak
  | succ s ih =>
    have hs := ih (fun i hi => hr i (by omega))
    exact (div_pos_iff_of_pos_right hs).mp (hr s (by omega))

/-- Positive numerator hypothesis in C5, in the scalar inequality after
    bounding the other curvature contributions. -/
theorem positive_derivative_of_ratio_bound {derivative numerator denom : ℝ}
    (hn : 0 < numerator) (hd : 0 < denom) (h : numerator < derivative * denom) :
    0 < numerator / denom ∧ numerator / denom < derivative :=
  ⟨div_pos hn hd, (div_lt_iff₀ hd).2 h⟩

end F4Support.SquareMQ
