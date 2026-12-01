import F4Proofs.Closure.Thresholds
import Mathlib.Analysis.Convex.Slope

namespace F4Support.SquareMQ

/-- Strict convexity orders equal-length chord increments, including
    overlapping chords. Only the outer endpoints need lie in the domain. -/
theorem chord_increment_lt {c : ℝ → ℝ} {s : Set ℝ}
    (hc : StrictConvexOn ℝ s c) {x y b : ℝ} (hxy : x < y) (hb : 0 < b)
    (hx : x-b ∈ s) (hy : y ∈ s) : c x - c (x-b) < c y - c (y-b) := by
  have h₁ := hc.secant_strict_mono_aux2 hx hy (show x-b < x by linarith) hxy
  have h₂ := hc.secant_strict_mono_aux3 hx hy (show x-b < y-b by linarith)
    (show y-b < y by linarith)
  have h := h₁.trans h₂
  rw [show x-(x-b) = b by ring, show y-(y-b) = b by ring] at h
  exact (div_lt_div_iff_of_pos_right hb).mp h

/-- L1.4 for integer thresholds with the manuscript's endpoint convention.
    The smooth displacement enters only through strict convexity. -/
theorem integer_chord_defect {c : ℝ → ℝ} {s : Set ℝ} (hc : StrictConvexOn ℝ s c)
    {x y b : ℝ} (hxy : x < y) (hb : 0 < b) (hx : x-b ∈ s) (hy : y ∈ s)
    {X Y XB YB : ℤ} {kx ky kxb kyb : ℝ}
    (ex : c x = X+1-kx) (ey : c y = Y+1-ky)
    (exb : c (x-b) = XB+1-kxb) (eyb : c (y-b) = YB+1-kyb)
    (kx₁ : kx ≤ 1) (ky₀ : 0 < ky) (kyb₁ : kyb ≤ 1) (kxb₀ : 0 < kxb) :
    let delta := (X-XB)-(Y-YB)
    delta ≤ 1 ∧ (delta=1 → ky < kx ∧ kxb < kyb) := by
  apply rounded_increment kx₁ ky₀ kyb₁ kxb₀
  have h := chord_increment_lt hc hxy hb hx hy
  rw [ex, ey, exb, eyb] at h
  push_cast
  linarith

end F4Support.SquareMQ
