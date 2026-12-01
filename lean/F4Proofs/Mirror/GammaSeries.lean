import F4Proofs.Mirror.GammaCurvature
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries

namespace F4Support.SquareMQ
open Real Filter Set Finset Topology

private theorem slope_shift_le {z : ℝ} (hz : 0 < z) (n : ℕ) :
    logGammaSlope (z+n) - logGammaSlope z ≤ n*z⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, logGammaSlope_add_one (by positivity)]
    have term : (z+n)⁻¹ ≤ z⁻¹ := inv_anti₀ hz (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith

private theorem slope_difference_ordered {x y : ℝ} (hx : 0 < x) (xy : x ≤ y) :
    HasSum (fun n : ℕ => (x+n)⁻¹-(y+n)⁻¹) (logGammaSlope y-logGammaSlope x) := by
  have hy := hx.trans_le xy
  obtain ⟨k,hk⟩ := exists_nat_gt (y-x)
  have rem (n : ℕ) : 0 ≤ logGammaSlope (y+n)-logGammaSlope (x+n) ∧
      logGammaSlope (y+n)-logGammaSlope (x+n) ≤ k*(x+n)⁻¹ := by
    have px : 0 < x+n := by positivity
    have py : 0 < y+n := by positivity
    constructor
    · exact sub_nonneg.mpr (logGammaSlope_monotone px py (by linarith))
    · apply le_trans _ (slope_shift_le px k)
      exact sub_le_sub_right (logGammaSlope_monotone py (by change 0 < x+n+k; positivity) (by linarith)) _
  have lim : Tendsto (fun n : ℕ => (x+(n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
  have vanish := squeeze_zero (fun n => (rem n).1) (fun n => (rem n).2)
    (by simpa using lim.const_mul (k:ℝ))
  have finite (n : ℕ) : ∑ i ∈ range n, ((x+i)⁻¹-(y+i)⁻¹) =
      logGammaSlope y-logGammaSlope x - (logGammaSlope (y+n)-logGammaSlope (x+n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.cast_succ, ← add_assoc, ← add_assoc,
        logGammaSlope_add_one (by positivity : 0 < y+n), logGammaSlope_add_one (by positivity : 0 < x+n)]
      ring
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => sub_nonneg.mpr
    (inv_anti₀ (by positivity : 0 < x+n) (by linarith : x+n ≤ y+n))) _).mpr
  simpa only [finite,sub_zero] using
    (show Tendsto (fun n : ℕ => logGammaSlope y-logGammaSlope x-(logGammaSlope (y+n)-logGammaSlope (x+n)))
      atTop (𝓝 (logGammaSlope y-logGammaSlope x-0)) from tendsto_const_nhds.sub vanish)

/-- The difference is taken inside each summand, including when the two
arguments coincide. The error after n terms vanishes by monotonicity of
the digamma function and its exact unit shift. -/
theorem logGammaSlope_difference_hasSum {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasSum (fun n : ℕ => (x+n)⁻¹-(y+n)⁻¹) (logGammaSlope y-logGammaSlope x) := by
  rcases le_total x y with le | le
  · exact slope_difference_ordered hx le
  · simpa only [neg_sub,Pi.neg_apply] using (slope_difference_ordered hy le).neg

/-- The positive-denominator series used in the Gamma part of L1.2. -/
noncomputable def gammaPowerSum (q : ℕ) (x : ℝ) := ∑' n : ℕ, ((x+n)^q)⁻¹

theorem gammaPower_summable {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ => ((x+n)^q)⁻¹) := by
  have hs := (Real.summable_one_div_nat_add_rpow x (q:ℝ)).mpr
    (by exact_mod_cast (by omega : 1 < q))
  convert hs using 2 with n
  rw [abs_of_pos (by positivity : 0 < (n:ℝ)+x), Real.rpow_natCast, one_div, add_comm]

theorem gammaPowerSum_pos {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : 0 < x) :
    0 < gammaPowerSum q x :=
  (gammaPower_summable hq hx).tsum_pos (fun n => by positivity) 0 (by positivity)

theorem gammaPowerSum_shift {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : 0 < x) :
    gammaPowerSum q x = (x^q)⁻¹ + gammaPowerSum q (x+1) := by
  simpa only [gammaPowerSum,Nat.cast_zero,add_zero,Nat.cast_succ,
    show ∀ n : ℝ, x+(n+1)=x+1+n by intro n; ring]
    using (gammaPower_summable hq hx).tsum_eq_zero_add

theorem gammaPowerSum_two_upper {x : ℝ} (hx : 0 < x) :
    gammaPowerSum 2 x ≤ (x^2)⁻¹+x⁻¹ := by
  rw [gammaPowerSum_shift (by decide) hx]
  apply add_le_add_right
  have partial_sum (n : ℕ) :
      ∑ i ∈ range n, (((x+1)+i)^2)⁻¹ ≤ x⁻¹-(x+n)⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      let z := x+(n:ℝ)
      have zp : 0 < z := by dsimp [z]; positivity
      have step : ((z+1)^2)⁻¹ ≤ z⁻¹-(z+1)⁻¹ := by
        field_simp [zp,show 0 < z+1 by positivity]
        linarith
      rw [sum_range_succ,Nat.cast_succ,show x+1+n=z+1 by dsimp [z]; ring,
        show x+((n:ℝ)+1)=z+1 by dsimp [z]; ring]
      change _ ≤ x⁻¹-z⁻¹ at ih
      linarith
  exact le_of_tendsto (gammaPower_summable (q := 2) (by decide) (show 0 < x+1 by positivity)).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun n => (partial_sum n).trans (sub_le_self _ (by positivity)))

theorem gammaPowerSum_three_le {x : ℝ} (hx : 0 < x) :
    gammaPowerSum 3 x ≤ x⁻¹ * gammaPowerSum 2 x := by
  unfold gammaPowerSum
  rw [← tsum_mul_left]
  apply (gammaPower_summable (by decide : 2 ≤ 3) hx).tsum_le_tsum _
    ((gammaPower_summable (by decide : 2 ≤ 2) hx).mul_left _)
  intro n
  rw [pow_succ _ 2, mul_inv_rev]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hx (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by positivity)

/-- Local uniform summability on (x/2,∞) justifies differentiating the
power series term by term on the entire positive half-line. -/
theorem gammaPowerSum_hasDerivAt {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (gammaPowerSum q) (-(q:ℝ)*gammaPowerSum (q+1) x) x := by
  let H (n : ℕ) (z : ℝ) := ((z+n)^q)⁻¹
  let D (n : ℕ) (z : ℝ) := -(q:ℝ)*((z+n)^(q+1))⁻¹
  have term (n : ℕ) (z : ℝ) (hz : z ∈ Ioi (x/2)) : HasDerivAt (H n) (D n z) z := by
    have pos : 0 < z+(n:ℝ) := add_pos_of_pos_of_nonneg (by linarith [mem_Ioi.mp hz]) (Nat.cast_nonneg _)
    apply ((((hasDerivAt_id z).add_const (n:ℝ)).pow q).inv (pow_ne_zero _ pos.ne')).congr_deriv
    dsimp [D]
    cases q with
    | zero => simp
    | succ q => simp only [Nat.add_one_sub_one, pow_succ]; field_simp [pos.ne']
  have dom (n : ℕ) (z : ℝ) (hz : z ∈ Ioi (x/2)) :
      ‖D n z‖ ≤ (q:ℝ)*((x/2+n)^(q+1))⁻¹ := by
    have zp : 0 < z := (half_pos hx).trans hz
    simp only [D, Real.norm_eq_abs, abs_mul, abs_neg, Nat.abs_cast,
      abs_of_nonneg (show 0 ≤ ((z+n)^(q+1))⁻¹ by positivity)]
    gcongr
    exact hz.le
  have X : x ∈ Ioi (x/2) := half_lt_self hx
  have sum := hasDerivAt_tsum_of_isPreconnected
    ((gammaPower_summable (q := q+1) (by omega) (half_pos hx)).mul_left (q:ℝ))
    isOpen_Ioi isPreconnected_Ioi term dom X (gammaPower_summable hq hx) X
  unfold gammaPowerSum
  simpa only [D,H,tsum_mul_left] using sum

theorem logGammaSlope_hasDerivAt_series {x : ℝ} (hx : 0 < x) :
    HasDerivAt logGammaSlope (gammaPowerSum 2 x) x := by
  let H (n : ℕ) (z : ℝ) := (x+n)⁻¹-(z+n)⁻¹
  have term (n : ℕ) (z : ℝ) (hz : z ∈ Ioi (x/2)) :
      HasDerivAt (H n) (((z+n)^2)⁻¹) z := by
    have zp := (half_pos hx).trans hz
    apply ((((hasDerivAt_id z).add_const (n:ℝ)).inv (by dsimp; positivity)).const_sub (x+n)⁻¹).congr_deriv
    simp [div_eq_mul_inv]
  have dom (n : ℕ) (z : ℝ) (hz : z ∈ Ioi (x/2)) : ‖((z+n)^2)⁻¹‖ ≤ ((x/2+n)^2)⁻¹ := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    gcongr
    exact hz.le
  have X : x ∈ Ioi (x/2) := half_lt_self hx
  have series := hasDerivAt_tsum_of_isPreconnected (gammaPower_summable (by decide : 2 ≤ 2) (half_pos hx))
    isOpen_Ioi isPreconnected_Ioi term dom X (by simp [H]) X
  apply (series.add_const (logGammaSlope x)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with z hz
  simp only [H,(logGammaSlope_difference_hasSum hx hz).tsum_eq,sub_add_cancel]

end F4Support.SquareMQ
