import F4Proofs.Mirror.GammaSeries

namespace F4Support.SquareMQ
open Real Filter Set Topology
open Finset (range sum_le_sum sum_range_succ)

private theorem telescope {x : ℝ} {F : ℝ → ℝ}
    (vanish : Tendsto (fun n : ℕ => F (x+n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∑ i ∈ range n, (F (x+i)-F (x+i+1))) atTop (𝓝 (F x)) := by
  have finite (n : ℕ) : ∑ i ∈ range n, (F (x+i)-F (x+i+1)) = F x-F (x+n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ, ← add_assoc]; ring
  simpa only [finite,sub_zero] using
    (show Tendsto (fun n : ℕ => F x-F (x+n)) atTop (𝓝 (F x-0)) from tendsto_const_nhds.sub vanish)

private theorem lower_of_steps {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : 0 < x) {F : ℝ → ℝ}
    (vanish : Tendsto (fun n : ℕ => F (x+n)) atTop (𝓝 0))
    (step : ∀ z ≥ x, F z-F (z+1) ≤ (z^q)⁻¹) : F x ≤ gammaPowerSum q x :=
  le_of_tendsto_of_tendsto' (telescope vanish) (gammaPower_summable hq hx).hasSum.tendsto_sum_nat
    fun n => sum_le_sum fun i _ => step (x+i) (by linarith [Nat.cast_nonneg (α := ℝ) i])

private theorem upper_of_steps {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : 0 < x) {F : ℝ → ℝ}
    (vanish : Tendsto (fun n : ℕ => F (x+n)) atTop (𝓝 0))
    (step : ∀ z ≥ x, (z^q)⁻¹ ≤ F z-F (z+1)) : gammaPowerSum q x ≤ F x :=
  le_of_tendsto_of_tendsto' (gammaPower_summable hq hx).hasSum.tendsto_sum_nat (telescope vanish)
    fun n => sum_le_sum fun i _ => step (x+i) (by linarith [Nat.cast_nonneg (α := ℝ) i])

private theorem inv_shift_limit (x : ℝ) :
    Tendsto (fun n : ℕ => (x+(n:ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)

private theorem trigamma_lower {x : ℝ} (hx : 0 < x) :
    x⁻¹+(x⁻¹)^2/2 ≤ gammaPowerSum 2 x := by
  apply lower_of_steps (F := fun z : ℝ => z⁻¹+(z⁻¹)^2/2) (by decide) hx
  · simpa using (inv_shift_limit x).add (((inv_shift_limit x).pow 2).div_const 2)
  · intro z hz
    have pos := hx.trans_le hz
    field_simp [pos, show 0 < z+1 by positivity]
    rw [← sub_nonneg]
    ring_nf
    positivity

/-- The trapezoid lower bound on the digamma difference D₁ in L1.2. -/
theorem logGammaSlope_difference_lower {a b : ℝ} (ha : 0 < a) (ab : a ≤ b) :
    log (b/a)+(a⁻¹-b⁻¹)/2 ≤ logGammaSlope b-logGammaSlope a := by
  let F := fun z : ℝ => logGammaSlope z-log z+z⁻¹/2
  have diff {z : ℝ} (hz : 0 < z) := ((logGammaSlope_hasDerivAt_series hz).sub
    (hasDerivAt_log hz.ne')).add ((hasDerivAt_inv hz.ne').div_const 2)
  have mono : MonotoneOn F (Ioi 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
      (fun z hz => (diff hz).continuousAt.continuousWithinAt)
      (fun z hz => (diff (interior_subset hz)).hasDerivWithinAt)
    intro z hz
    have low := trigamma_lower (interior_subset hz)
    simp only [inv_pow] at low
    linarith
  have cmp := mono ha (ha.trans_le ab) ab
  dsimp [F] at cmp
  rw [log_div (ha.trans_le ab).ne' ha.ne']
  linarith

/-- Midpoint upper bound for either of the two series contributing to S₂. -/
theorem gammaPowerSum_two_midpoint {x : ℝ} (hx : 1/2 < x) :
    gammaPowerSum 2 x ≤ (x-1/2)⁻¹ := by
  apply upper_of_steps (F := fun z : ℝ => (z-1/2)⁻¹) (by decide) (by linarith)
  · simpa only [sub_add_eq_add_sub] using inv_shift_limit (x-1/2)
  · intro z hz
    let y := z-1/2
    have hy : 0 < y := by dsimp [y]; linarith
    rw [show z-1/2=y from rfl,show z+1-1/2=y+1 by dsimp [y]; ring,
      show z=(2*y+1)/2 by dsimp [y]; ring,div_pow,inv_div]
    field_simp [hy, show 0 < y+1 by positivity, show 0 < 2*y+1 by positivity]
    rw [← sub_nonneg]
    ring_nf
    positivity

private theorem fourth_lower {x : ℝ} (hx : 0 < x) : (x⁻¹)^3/3 ≤ gammaPowerSum 4 x := by
  apply lower_of_steps (F := fun z : ℝ => (z⁻¹)^3/3) (by decide) hx
  · simpa using ((inv_shift_limit x).pow 3).div_const 3
  · intro z hz
    have pos := hx.trans_le hz
    field_simp [pos,show 0 < z+1 by positivity]
    rw [← sub_nonneg]
    ring_nf
    positivity

private theorem fourth_upper {x : ℝ} (hx : 1/2 < x) :
    gammaPowerSum 4 x ≤ ((x-1/2)⁻¹)^3/3 := by
  apply upper_of_steps (F := fun z : ℝ => ((z-1/2)⁻¹)^3/3) (by decide) (by linarith)
  · simpa only [sub_add_eq_add_sub,zero_pow (by decide : 3 ≠ 0),zero_div] using
      ((inv_shift_limit (x-1/2)).pow 3).div_const 3
  · intro z hz
    let y := z-1/2
    have hy : 0 < y := by dsimp [y]; linarith
    rw [show z-1/2=y from rfl,show z+1-1/2=y+1 by dsimp [y]; ring,
      show z=(2*y+1)/2 by dsimp [y]; ring,div_pow,inv_div]
    field_simp [hy, show 0 < y+1 by positivity, show 0 < 2*y+1 by positivity]
    rw [← sub_nonneg]
    ring_nf
    positivity

private theorem halfSq_deriv {x c : ℝ} (hx : c < x) :
    HasDerivAt (fun z : ℝ => ((z-c)⁻¹)^2/2) (-((x-c)⁻¹)^3) x := by
  apply (((((hasDerivAt_id x).sub_const c).inv (sub_ne_zero.mpr hx.ne')).pow 2).div_const 2).congr_deriv
  change 2*((x-c)⁻¹)^(2-1)*(-(1:ℝ)/(x-c)^2)/2 = -((x-c)⁻¹)^3
  generalize hv : x-c=v at *
  have nz : v ≠ 0 := by linarith
  norm_num
  field_simp [nz]

/-- Integral lower and midpoint upper bounds for the difference D₃.
Integrating the fourth-power estimates keeps the cancellation between
the two endpoints in both directions. -/
theorem gammaPowerSum_three_difference_bounds {a b : ℝ} (ha : 1/2 < a) (ab : a ≤ b) :
    ((a⁻¹)^2-(b⁻¹)^2)/2 ≤ gammaPowerSum 3 a-gammaPowerSum 3 b ∧
    gammaPowerSum 3 a-gammaPowerSum 3 b ≤ (((a-1/2)⁻¹)^2-((b-1/2)⁻¹)^2)/2 := by
  let F := fun (c z : ℝ) => gammaPowerSum 3 z-((z-c)⁻¹)^2/2
  have diff {c z : ℝ} (hz : 0 < z) (cz : c < z) :=
    (gammaPowerSum_hasDerivAt (q := 3) (by decide) hz).sub (halfSq_deriv cz)
  have anti : AntitoneOn (F 0) (Ioi 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
      (fun z hz => (diff hz hz).continuousAt.continuousWithinAt)
      (fun z hz => (diff (interior_subset hz) (interior_subset hz)).hasDerivWithinAt)
    intro z hz
    simp only [sub_zero,Nat.cast_ofNat, sub_neg_eq_add]
    linarith only [fourth_lower (interior_subset hz : z ∈ Ioi 0)]
  have mono : MonotoneOn (F (1/2)) (Ioi (1/2)) := by
    have pos {z : ℝ} (hz : z ∈ Ioi (1/2)) : 0 < z := by linarith [mem_Ioi.mp hz]
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
      (fun z hz => (diff (pos hz) hz).continuousAt.continuousWithinAt)
      (fun z hz => (diff (pos (interior_subset hz)) (interior_subset hz)).hasDerivWithinAt)
    intro z hz
    simp only [Nat.cast_ofNat, sub_neg_eq_add]
    linarith only [fourth_upper (interior_subset hz : z ∈ Ioi (1/2))]
  have pa : 0 < a := by linarith
  have lo := anti pa (pa.trans_le ab) ab
  have up := mono ha (ha.trans_le ab) ab
  dsimp [F] at lo up
  simp only [sub_zero] at lo
  constructor <;> linarith

end F4Support.SquareMQ
