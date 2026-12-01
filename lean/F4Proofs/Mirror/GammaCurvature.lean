import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith

namespace F4Support.SquareMQ
open Real Set Filter Topology
open scoped ContDiff

/-- The reciprocal Gamma factor in the smooth row is smooth even at its zeros. -/
theorem invGamma_contDiff {n : ℕ∞ω} : ContDiff ℝ n (fun t : ℝ => (Gamma t)⁻¹) := by
  have hc : ContDiff ℂ n (fun z => (Complex.Gamma z)⁻¹) :=
    Complex.differentiable_one_div_Gamma.contDiff
  have hr := Complex.reCLM.contDiff.comp ((hc.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)
  simpa [Function.comp_def, Complex.Gamma_ofReal, ← Complex.ofReal_inv] using hr

noncomputable def logGammaSlope := deriv (fun t : ℝ => log (Gamma t))

theorem logGamma_contDiffAt {x : ℝ} (hx : 0 < x) {n : ℕ∞ω} :
    ContDiffAt ℝ n (fun t => log (Gamma t)) x := by
  have nz := (Gamma_pos_of_pos hx).ne'
  have hg := (invGamma_contDiff (n := n)).contDiffAt.inv (inv_ne_zero nz)
  simpa only [inv_inv] using hg.log (by simpa using nz)

theorem logGamma_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => log (Gamma t)) (logGammaSlope x) x :=
  ((logGamma_contDiffAt (n := 1) hx).differentiableAt one_ne_zero).hasDerivAt

theorem logGammaSlope_differentiableAt {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ logGammaSlope x :=
  ((logGamma_contDiffAt (n := 2) hx).derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero

theorem logGammaSlope_add_one {x : ℝ} (hx : 0 < x) :
    logGammaSlope (x+1) = x⁻¹ + logGammaSlope x := by
  have near : (fun t : ℝ => log (Gamma (t+1))) =ᶠ[𝓝 x] fun t => log t + log (Gamma t) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    rw [Gamma_add_one ht.ne', log_mul ht.ne' (Gamma_pos_of_pos ht).ne']
  have h := near.deriv_eq
  rw [deriv_comp_add_const (fun t => log (Gamma t)) 1,
    ((hasDerivAt_log hx.ne').fun_add (logGamma_hasDerivAt hx)).deriv] at h
  exact h

theorem logGammaSlope_monotone : MonotoneOn logGammaSlope (Ioi 0) :=
  convexOn_log_Gamma.monotoneOn_deriv fun _ ht => (logGamma_hasDerivAt ht).differentiableAt

private theorem slope_deriv_step {x : ℝ} (hx : 0 < x) :
    deriv logGammaSlope x = deriv logGammaSlope (x+1) + 1/x^2 := by
  have near : (fun t : ℝ => logGammaSlope (t+1)) =ᶠ[𝓝 x] fun t => t⁻¹+logGammaSlope t :=
    (lt_mem_nhds hx).mono fun _ ht => logGammaSlope_add_one ht
  have h := near.deriv_eq
  rw [deriv_comp_add_const, ((hasDerivAt_inv hx.ne').fun_add
    (logGammaSlope_differentiableAt hx).hasDerivAt).deriv] at h
  simpa [one_div] using (show deriv logGammaSlope x = deriv logGammaSlope (x+1) + (x^2)⁻¹ by
    rw [h]; ring)

/-- Trigamma dominates the reciprocal on the positive half-line. Iterate
the Gamma shift and telescope `1/z - 1/(z+1) ≤ 1/z²`; log-convexity
controls the remainder at every finite shift. -/
theorem logGammaSlope_deriv_lower {x : ℝ} (hx : 0 < x) :
    x⁻¹ ≤ deriv logGammaSlope x := by
  have nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ deriv logGammaSlope z := by
    rw [← derivWithin_of_mem_nhds (Ioi_mem_nhds hz)]
    exact logGammaSlope_monotone.derivWithin_nonneg
  have bound (n : ℕ) : ∀ z : ℝ, 0 < z →
      z⁻¹ - (z+n)⁻¹ ≤ deriv logGammaSlope z := by
    induction n with
    | zero => intro z hz; simpa using nonneg hz
    | succ n ih =>
      intro z hz
      have step : z⁻¹-(z+1)⁻¹ ≤ 1/z^2 := by
        field_simp [hz, show 0 < z+1 by positivity]
        nlinarith
      rw [slope_deriv_step hz, Nat.cast_succ, show z+((n:ℝ)+1)=z+1+n by ring]
      linarith [ih (z+1) (by positivity)]
  have lim : Tendsto (fun n : ℕ => (x+(n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
  exact le_of_tendsto (by simpa using tendsto_const_nhds.sub lim) (Eventually.of_forall fun n => bound n x hx)

/-- Integrated form of the trigamma bound. -/
theorem logGammaSlope_sub_log_monotone :
    MonotoneOn (fun x : ℝ => logGammaSlope x - log x) (Ioi 0) := by
  have diff {x : ℝ} (hx : 0 < x) :=
    (logGammaSlope_differentiableAt hx).hasDerivAt.sub (hasDerivAt_log hx.ne')
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (fun x hx => (diff hx).continuousAt.continuousWithinAt)
    (fun x hx => (diff (interior_subset hx)).hasDerivWithinAt)
  exact fun x hx => sub_nonneg.mpr (logGammaSlope_deriv_lower (interior_subset hx))

end F4Support.SquareMQ
