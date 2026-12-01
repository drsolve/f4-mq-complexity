import F4Proofs.Hilbert.HighOrderSpan

namespace F4Support.SquareMQ

/-- Heights to the right and left of an integer peak, with the scaled signed
recurrence on a window of radius at most ten. -/
structure PeakWindow (s j : ℕ) (F B : ℕ → ℝ) (ρ τ ε : ℝ) : Prop where
  meet : F 0 = B 0
  fpos : ∀ v, 0 ≤ F v
  bpos : ∀ v, 0 ≤ B v
  fmono : ∀ v ≤ s+1, 0 ≤ F v-F (v+1)
  bmono : ∀ v ≤ j+3, 0 ≤ B v-B (v+1)
  err : 0 ≤ ε ∧ ε ≤ 1/5000
  forward : ∀ v ≤ s, ∃ t a : ℝ,
    |t-τ| ≤ 1/500 ∧ |a-(1+ρ-τ)| ≤ 1/500 ∧
    t*(F (v+1)-F (v+2)) = a*(F v-F (v+1))+2*(ρ+ε)*F (v+1)
  back : ∀ v ≤ j+2, ∃ t a : ℝ,
    |t-τ| ≤ 1/500 ∧ |a-(1+ρ-τ)| ≤ 1/500 ∧
    a*(B (v+1)-B (v+2)) = t*(B v-B (v+1))+2*(ρ+ε)*B (v+1)
  center : ∃ t a : ℝ, |t-τ| ≤ 1/500 ∧ |a-(1+ρ-τ)| ≤ 1/500 ∧
    a*(B 0-B 1) = -t*(F 0-F 1)+2*(ρ+ε)*B 0

/-- Linear comparisons on one closed parameter rectangle. -/
structure PeakWindow.Box (s j : ℕ) (F B : ℕ → ℝ) (r R l u : ℝ) : Prop where
  forward : ∀ v ≤ s,
    (1+r-u-1/500)*(F v-F (v+1))+2*r*F (v+1) ≤ (u+1/500)*(F (v+1)-F (v+2)) ∧
    (l-1/500)*(F (v+1)-F (v+2)) ≤ (1+R-l+1/500)*(F v-F (v+1))+2*(R+1/5000)*F (v+1)
  back : ∀ v ≤ j+2,
    (l-1/500)*(B v-B (v+1))+2*r*B (v+1) ≤ (1+R-l+1/500)*(B (v+1)-B (v+2)) ∧
    (1+r-u-1/500)*(B (v+1)-B (v+2)) ≤ (u+1/500)*(B v-B (v+1))+2*(R+1/5000)*B (v+1)
  center :
    -(u+1/500)*(F 0-F 1)+2*r*B 0 ≤ (1+R-l+1/500)*(B 0-B 1) ∧
    (1+r-u-1/500)*(B 0-B 1) ≤ -(l-1/500)*(F 0-F 1)+2*(R+1/5000)*B 0

theorem PeakWindow.box {s j F B ρ τ ε} (w : PeakWindow s j F B ρ τ ε)
    {r R l u : ℝ} (hr : r ≤ ρ) (hR : ρ ≤ R) (hl : l ≤ τ) (hu : τ ≤ u) :
    PeakWindow.Box s j F B r R l u := by
  have scaled {x y b c d : ℝ} (eq : x*b=y*c+2*(ρ+ε)*d)
      (b0 : 0 ≤ b) (c0 : 0 ≤ c) (d0 : 0 ≤ d)
      {xl xu yl yu : ℝ} (lx : xl ≤ x) (ux : x ≤ xu) (ly : yl ≤ y) (uy : y ≤ yu) :
      yl*c+2*r*d ≤ xu*b ∧ xl*b ≤ yu*c+2*(R+1/5000)*d := by
    have kl : 2*r ≤ 2*(ρ+ε) := by linarith [w.err.1]
    have ku : 2*(ρ+ε) ≤ 2*(R+1/5000) := by linarith [w.err.2]
    constructor
    · exact (add_le_add (mul_le_mul_of_nonneg_right ly c0) (mul_le_mul_of_nonneg_right kl d0)).trans
        (eq ▸ mul_le_mul_of_nonneg_right ux b0)
    · exact (mul_le_mul_of_nonneg_right lx b0).trans
        (eq ▸ add_le_add (mul_le_mul_of_nonneg_right uy c0) (mul_le_mul_of_nonneg_right ku d0))
  constructor
  · intro v hv
    obtain ⟨t,a,ht,ha,eq⟩ := w.forward v hv
    apply scaled eq (w.fmono _ (by omega)) (w.fmono _ (by omega)) (w.fpos _)
    all_goals linarith [(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp ha).1,(abs_le.mp ha).2]
  · intro v hv
    obtain ⟨t,a,ht,ha,eq⟩ := w.back v hv
    apply scaled eq (w.bmono _ (by omega)) (w.bmono _ (by omega)) (w.bpos _)
    all_goals linarith [(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp ha).1,(abs_le.mp ha).2]
  · obtain ⟨t,a,ht,ha,eq⟩ := w.center
    apply scaled eq (w.bmono 0 (by omega)) (w.fmono 0 (by omega)) (w.bpos _)
    all_goals linarith [(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp ha).1,(abs_le.mp ha).2]

end F4Support.SquareMQ
