import F4Proofs.Mirror.GammaCurvature
import F4Proofs.Mirror.MirrorBranches
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

namespace F4Support.SquareMQ
open Polynomial Real Set Finset Filter Topology
open scoped ContDiff

theorem smoothHeight_contDiff (m k : ℕ) {n : ℕ∞ω} : ContDiff ℝ n (smoothHeight m k) := by
  have poly : ContDiff ℝ n (fun t => (krawtchoukFactor m k).eval t) := by
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using (krawtchoukFactor m k).contDiff_aeval (𝕜 := ℝ) n
  exact ((contDiff_const.mul poly).mul (invGamma_contDiff.comp (contDiff_id.add contDiff_const))).mul
    (invGamma_contDiff.comp (contDiff_const.sub contDiff_id))

theorem HeightPeak.isLocalMax {h : ℝ → ℝ} {endpt p : ℝ} (P : HeightPeak h endpt p) :
    IsLocalMax h p := by
  obtain ⟨left,right⟩ := P.interior
  filter_upwards [Ioo_mem_nhds left right] with t ht
  rcases le_total t p with le | le
  · exact P.rising.monotoneOn ⟨ht.1.le,le⟩ ⟨left.le,le_rfl⟩ le
  · exact P.falling.antitoneOn ⟨le_rfl,right.le⟩ ⟨le,ht.2.le⟩ le

/-- At order one the root is the center of the Gamma factors and the
height is odd about it. Its second derivative there is exactly zero. -/
theorem smoothHeight_order_one_curvature {m : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m 1 r) :
    iteratedDeriv 2 (smoothHeight m 1) (r 0) = 0 := by
  let N : ℝ := m+1
  have linear (t : ℝ) : (krawtchoukFactor m 1).eval t = N-2*t := by
    simp [krawtchoukFactor,N]; ring
  have root := R.roots 0 (by decide)
  rw [linear] at root
  have odd : (fun t => smoothHeight m 1 (N-t)) = fun t => -smoothHeight m 1 t := by
    funext t
    simp only [smoothHeight,linear,Nat.cast_one,show (m:ℝ)+1+1-(N-t)=t+1 by dsimp [N]; ring,
      show N-t+1=(m:ℝ)+1+1-t by dsimp [N]; ring]
    ring
  have eqn := congrArg (fun f => iteratedDeriv 2 f (r 0)) odd
  simp only [iteratedDeriv_comp_const_sub, iteratedDeriv_fun_neg,
    show N-r 0=r 0 by linarith] at eqn
  norm_num at eqn
  linarith

private noncomputable def rootScale (m k : ℕ) (r : ℕ → ℝ) :=
  (krawtchoukFactor m k).eval 0 * ∏ i ∈ range k, (r i)⁻¹

private noncomputable def rootTail (k : ℕ) (r : ℕ → ℝ) (t : ℝ) :=
  ∏ i ∈ range (k-1), (r (i+1)-t)

private theorem rootScale_pos {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r) :
    0 < rootScale m k r :=
  mul_pos (krawtchoukFactor_zero_pos m k) (prod_pos fun i hi => inv_pos.mpr (R.pos i (mem_range.mp hi)))

private theorem factor_first_root {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (hk : 0 < k) (t : ℝ) :
    (krawtchoukFactor m k).eval t = rootScale m k r * (r 0-t) * rootTail k r t := by
  have val := congrArg (eval t) R.factor
  simp only [normalizedRootProduct, eval_mul, eval_C, eval_prod, eval_sub, eval_one, eval_X] at val
  have split : (∏ i ∈ range k, (r i-t)) = rootTail k r t * (r 0-t) := by
    unfold rootTail
    conv_lhs => rw [← Nat.sub_add_cancel hk, prod_range_succ']
  rw [val, prod_congr rfl (g := fun i => (r i)⁻¹ * (r i-t)) (fun i hi => by
    have nz := (R.pos i (mem_range.mp hi)).ne'
    field_simp), prod_mul_distrib, split]
  unfold rootScale
  ring

private theorem gap_pos {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    {i : ℕ} (hi : i ∈ range (k-1)) : 1 < r (i+1)-r 0 := by
  have := mem_range.mp hi
  linarith [R.separated 0 (i+1) (by omega) (by omega)]

/-- The root equation at the first root, with its vanishing factor
cancelled. Each other root is more than one unit away. -/
private theorem first_root_log_ratio {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (hk : 0 < k) :
    ∑ i ∈ range (k-1), (2/(r (i+1)-r 0)) ≤ log (((m:ℝ)+k-r 0)/r 0) := by
  let a := r 0
  let b := (m:ℝ)+k-a
  let gap (i : ℕ) := r (i+1)-a
  have ha : 0 < a := R.pos 0 hk
  have hg (i : ℕ) (hi : i ∈ range (k-1)) : 1 < gap i := gap_pos R hi
  have eqn := krawtchoukFactor_recurrence m k a
  rw [show (krawtchoukFactor m k).eval a = 0 from R.roots 0 hk,
    factor_first_root R hk, factor_first_root R hk] at eqn
  change b * (rootScale m k r * (a-(a+1)) * _) +
      a * (rootScale m k r * (a-(a-1)) * _) = _ at eqn
  have eqTail : rootTail k r (a-1)*a = b*rootTail k r (a+1) := by
    apply mul_left_cancel₀ (rootScale_pos R).ne'
    linear_combination eqn
  have nonzero : rootTail k r (a+1) ≠ 0 :=
    (prod_pos fun i hi => show 0 < r (i+1)-(a+1) by linarith [hg i hi]).ne'
  have ratio : (∏ i ∈ range (k-1), (gap i+1)/(gap i-1)) = b/a := by
    rw [prod_div_distrib]
    have plus (i : ℕ) : gap i+1 = r (i+1)-(a-1) := by dsimp [gap]; ring
    have minus (i : ℕ) : gap i-1 = r (i+1)-(a+1) := by dsimp [gap]; ring
    simp only [plus,minus]
    exact (div_eq_div_iff nonzero ha.ne').mpr eqTail
  have each (i : ℕ) (hi : i ∈ range (k-1)) :
      2/gap i ≤ log ((gap i+1)/(gap i-1)) := by
    let d := gap i
    have hd : 1 < d := hg i hi
    have pos : 0 < d-1 := by linarith
    have bound := le_log_one_add_of_nonneg (show 0 ≤ 2/(d-1) by positivity)
    rw [show 1+2/(d-1) = (d+1)/(d-1) by field_simp; ring] at bound
    convert bound using 1
    change 2/d = 2*(2/(d-1))/(2/(d-1)+2)
    field_simp
    ring
  change (∑ i ∈ range (k-1), 2/gap i) ≤ log (b/a)
  rw [← ratio, log_prod (fun i hi => (show 0 < (gap i+1)/(gap i-1) from
    div_pos (by linarith [hg i hi]) (by linarith [hg i hi])).ne')]
  exact sum_le_sum each

/-- Logarithmic derivative of the positive factor after removing the first root. -/
private noncomputable def remainderSlope (m k : ℕ) (r : ℕ → ℝ) (t : ℝ) :=
  logGammaSlope ((m:ℝ)+k+1-t) - logGammaSlope (t+1) -
    ∑ i ∈ range (k-1), (r (i+1)-t)⁻¹

private theorem remainderSlope_endpoint {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (hk : 0 < k) (root : 1 ≤ r 0) : 0 ≤ remainderSlope m k r (r 0) := by
  let a := r 0
  let b := (m:ℝ)+k-a
  have ha : 0 < a := R.pos 0 hk
  have hb : 0 < b := sub_pos.mpr (R.below 0 hk)
  let S := ∑ i ∈ range (k-1), (r (i+1)-a)⁻¹
  have bound : 2*S ≤ log (b/a) := by
    simpa only [S, mul_sum, div_eq_mul_inv] using first_root_log_ratio R hk
  have hS : 0 ≤ S := sum_nonneg (fun i hi => inv_nonneg.mpr (by linarith [gap_pos R hi] : 0 ≤ r (i+1)-a))
  have ab : a ≤ b := (one_le_div ha).mp ((log_nonneg_iff (div_pos hb ha)).mp (by linarith))
  have a1 : 1 ≤ a := root
  have gamma := logGammaSlope_sub_log_monotone (a := a+1) (b := b+1)
    (by exact add_pos ha one_pos) (by exact add_pos hb one_pos) (by linarith)
  have sqbound : b/a ≤ ((b+1)/(a+1))^2 := by
    have prod : 1 ≤ b*a := one_le_mul_of_one_le_of_one_le (a1.trans ab) a1
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr prod)]
  have logs := log_le_log (div_pos hb ha) sqbound
  rw [log_pow, log_div (x := b+1) (by positivity) (by positivity)] at logs
  change 0 ≤ logGammaSlope ((m:ℝ)+k+1-a) - logGammaSlope (a+1) - S
  rw [show (m:ℝ)+k+1-a=b+1 by dsimp [b]; ring]
  linarith

private noncomputable def remainderLog (m k : ℕ) (r : ℕ → ℝ) (t : ℝ) :=
  (∑ i ∈ range (k-1), log (r (i+1)-t)) - log (Gamma (t+1)) - log (Gamma ((m:ℝ)+k+1-t))

section
variable {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r) (hk : 0 < k)
include R hk

private theorem tail_args {t : ℝ} (ht : t ∈ Ioo (-1) (r 0+1)) :
    (∀ i ∈ range (k-1), 0 < r (i+1)-t) ∧ 0 < t+1 ∧ 0 < (m:ℝ)+k+1-t := by
  refine ⟨fun i hi => ?_, by linarith [ht.1], by linarith [ht.2, R.below 0 hk]⟩
  linarith [gap_pos R hi, ht.2]

private theorem height_from_remainder {t : ℝ} (ht : t ∈ Ioo (-1) (r 0+1)) :
    smoothHeight m k t = (m.factorial * rootScale m k r) * (r 0-t) *
      exp (remainderLog m k r t) := by
  obtain ⟨gaps,hl,hr⟩ := tail_args R hk ht
  simp only [smoothHeight, factor_first_root R hk, remainderLog,
    ← log_prod (fun i hi => (gaps i hi).ne'), exp_sub, exp_log (prod_pos gaps),
    exp_log (Gamma_pos_of_pos hl), exp_log (Gamma_pos_of_pos hr), rootTail, div_eq_mul_inv]
  ring

private theorem remainderLog_hasDerivAt {x : ℝ} (hx : x ∈ Ioo (-1) (r 0+1)) :
    HasDerivAt (remainderLog m k r) (remainderSlope m k r x) x := by
  obtain ⟨gaps,hl,hr⟩ := tail_args R hk hx
  have term (i : ℕ) (hi : i ∈ range (k-1)) :
      HasDerivAt (fun t : ℝ => log (r (i+1)-t)) (-(r (i+1)-x)⁻¹) x := by
    simpa [div_eq_mul_inv] using (((hasDerivAt_id x).const_sub (r (i+1))).log (gaps i hi).ne')
  have left := (logGamma_hasDerivAt hl).comp x ((hasDerivAt_id x).add_const 1)
  have right := (logGamma_hasDerivAt hr).comp x ((hasDerivAt_id x).const_sub ((m:ℝ)+k+1))
  apply (((HasDerivAt.fun_sum term).sub left).sub right).congr_deriv
  unfold remainderSlope
  simp only [mul_one, mul_neg, sum_neg_distrib]
  ring

private theorem remainderSlope_deriv_neg {x : ℝ} (hx : x ∈ Ioo (-1) (r 0+1)) :
    ∃ v < 0, HasDerivAt (remainderSlope m k r) v x := by
  obtain ⟨gaps,hl,hr⟩ := tail_args R hk hx
  have term (i : ℕ) (hi : i ∈ range (k-1)) :
      HasDerivAt (fun t : ℝ => (r (i+1)-t)⁻¹) ((r (i+1)-x)^2)⁻¹ x := by
    apply ((hasDerivAt_inv (gaps i hi).ne').comp x ((hasDerivAt_id x).const_sub (r (i+1)))).congr_deriv
    simp
  have left := (logGammaSlope_differentiableAt hl).hasDerivAt.comp x ((hasDerivAt_id x).add_const 1)
  have right := (logGammaSlope_differentiableAt hr).hasDerivAt.comp x
    ((hasDerivAt_id x).const_sub ((m:ℝ)+k+1))
  refine ⟨_, ?_, (right.sub left).sub (HasDerivAt.fun_sum term)⟩
  have h₁ := (inv_pos.mpr hl).trans_le (logGammaSlope_deriv_lower hl)
  have h₂ := (inv_pos.mpr hr).trans_le (logGammaSlope_deriv_lower hr)
  have hs : 0 ≤ ∑ i ∈ range (k-1), ((r (i+1)-x)^2)⁻¹ :=
    sum_nonneg fun _ _ => inv_nonneg.mpr (sq_nonneg _)
  simp only [mul_neg, mul_one]
  linarith

private theorem height_deriv_eq {x : ℝ} (hx : x ∈ Ioo (-1) (r 0+1)) :
    deriv (smoothHeight m k) x = (m.factorial * rootScale m k r) * exp (remainderLog m k r x) *
      ((r 0-x)*remainderSlope m k r x-1) := by
  have near := Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) fun t ht => height_from_remainder R hk ht
  have derivative := ((((hasDerivAt_id x).const_sub (r 0)).const_mul
    (m.factorial * rootScale m k r)).mul (remainderLog_hasDerivAt R hk hx).exp).congr_of_eventuallyEq near
  rw [derivative.deriv]
  simp only [id_eq]
  ring

private theorem height_deriv_two_eq {x v : ℝ} (hx : x ∈ Ioo (-1) (r 0+1))
    (dv : HasDerivAt (remainderSlope m k r) v x) :
    iteratedDeriv 2 (smoothHeight m k) x =
      (m.factorial * rootScale m k r) * exp (remainderLog m k r x) *
        (remainderSlope m k r x * ((r 0-x)*remainderSlope m k r x-2) + (r 0-x)*v) := by
  have near := Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) fun t ht => height_deriv_eq R hk ht
  have derivative := (((remainderLog_hasDerivAt R hk hx).exp.const_mul
    (m.factorial * rootScale m k r)).mul
    ((((hasDerivAt_id x).const_sub (r 0)).mul dv).sub_const 1)).congr_of_eventuallyEq near
  rw [show 2 = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one, derivative.deriv]
  simp only [id_eq, Pi.mul_apply]
  ring

end

/-- Log height on the first positive branch, in the degree coordinate. -/
noncomputable def mirrorLogHeight (m k : ℕ) (x : ℝ) := log (smoothHeight m k x)

/-- Root contribution A_q in degree coordinates. -/
noncomputable def rootPowerSum (k q : ℕ) (r : ℕ → ℝ) (t : ℝ) :=
  ∑ i ∈ range k, ((r i-t)^q)⁻¹

private theorem logHeight_deriv_eq {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (hk : 0 < k) {x : ℝ} (hx : x ∈ Ioo (-1) (r 0)) :
    deriv (mirrorLogHeight m k) x = remainderSlope m k r x - (r 0-x)⁻¹ := by
  have mem : x ∈ Ioo (-1) (r 0+1) := ⟨hx.1, by linarith [hx.2]⟩
  have pos := smoothHeight_pos R hk hx.1 hx.2
  have diff := (smoothHeight_contDiff m k (n := 1)).differentiable one_ne_zero x
  change deriv (fun t => log (smoothHeight m k t)) x = _
  rw [(diff.hasDerivAt.log pos.ne').deriv, height_deriv_eq R hk mem, height_from_remainder R hk mem]
  have scale := rootScale_pos R
  field_simp [scale.ne', (sub_pos.mpr hx.2).ne']

theorem mirrorLogHeight_deriv {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (hk : 0 < k) {x : ℝ} (hx : x ∈ Ioo (-1) (r 0)) :
    deriv (mirrorLogHeight m k) x = logGammaSlope ((m:ℝ)+k+1-x) -
      logGammaSlope (x+1) - rootPowerSum k 1 r x := by
  have split : rootPowerSum k 1 r x =
      (∑ i ∈ range (k-1), (r (i+1)-x)⁻¹) + (r 0-x)⁻¹ := by
    unfold rootPowerSum
    conv_lhs => rw [← Nat.sub_add_cancel hk, sum_range_succ']
    simp only [pow_one]
  rw [logHeight_deriv_eq R hk hx, remainderSlope, split]
  ring

/-- The second log derivative is strictly negative at every point of
the first positive branch, without a span restriction. -/
theorem mirrorLogHeight_curvature {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (hk : 0 < k) {x : ℝ} (hx : x ∈ Ioo (-1) (r 0)) :
    iteratedDeriv 2 (mirrorLogHeight m k) x < 0 := by
  obtain ⟨v,hv,dv⟩ := remainderSlope_deriv_neg R hk (x := x) ⟨hx.1,by linarith [hx.2]⟩
  have near := Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) fun t ht => logHeight_deriv_eq R hk ht
  have pole := (hasDerivAt_inv (sub_pos.mpr hx.2).ne').comp x ((hasDerivAt_id x).const_sub (r 0))
  have eqn := (dv.sub pole).congr_of_eventuallyEq near
  rw [show 2=1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one, eqn.deriv]
  simp only [neg_mul_neg, mul_one]
  exact sub_neg_of_lt (hv.trans_le (inv_nonneg.mpr (sq_nonneg _)))

/-- The endpoint inequality E of L1.3 at every order with first root at
least one. The real recurrence controls all other root factors and the
trigamma bound controls the two Gamma factors at that same root. -/
theorem smoothHeight_endpoint_curvature {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (hk : 0 < k) (root : 1 ≤ r 0) : iteratedDeriv 2 (smoothHeight m k) (r 0) ≤ 0 := by
  have mem : r 0 ∈ Ioo (-1) (r 0+1) := ⟨by linarith, by linarith⟩
  obtain ⟨v,_,dv⟩ := remainderSlope_deriv_neg R hk mem
  rw [height_deriv_two_eq R hk mem dv]
  have scale := rootScale_pos R
  have slope := remainderSlope_endpoint R hk root
  simp only [sub_self, zero_mul, zero_sub, add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos slope (by norm_num))

/-- Fact 2 of L1.3 for the actual height. Its curvature is negative
throughout the right branch, including the smooth peak. -/
theorem smoothHeight_right_curvature {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (hk : 0 < k) (root : 1 ≤ r 0) {p x : ℝ} (P : HeightPeak (smoothHeight m k) (r 0) p)
    (px : p ≤ x) (xr : x < r 0) : iteratedDeriv 2 (smoothHeight m k) x < 0 := by
  let U := Ioo (-1) (r 0+1)
  let g := remainderSlope m k r
  have pp := P.interior
  have pm : p ∈ U := ⟨pp.1, by linarith [pp.2]⟩
  have xm : x ∈ U := ⟨pp.1.trans_le px, by linarith⟩
  have rm : r 0 ∈ U := ⟨by linarith, by linarith⟩
  have decreasing : StrictAntiOn g U := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · intro t ht
      obtain ⟨_,_,dv⟩ := remainderSlope_deriv_neg R hk ht
      exact dv.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_,neg,dv⟩ := remainderSlope_deriv_neg R hk (interior_subset ht)
      exact dv.deriv.symm ▸ neg
  have scale := rootScale_pos R
  have peak_id : (r 0-p)*g p = 1 := by
    have eqn := P.isLocalMax.deriv_eq_zero
    rw [height_deriv_eq R hk pm] at eqn
    exact sub_eq_zero.mp ((mul_eq_zero.mp eqn).resolve_left (by positivity))
  have gx : 0 ≤ g x := (remainderSlope_endpoint R hk root).trans (decreasing xm rm xr).le
  have bound : (r 0-x)*g x ≤ 1 := peak_id ▸
    mul_le_mul (by linarith) (decreasing.antitoneOn pm xm px) gx (sub_nonneg.mpr pp.2.le)
  obtain ⟨v,neg,dv⟩ := remainderSlope_deriv_neg R hk xm
  rw [height_deriv_two_eq R hk xm dv]
  apply mul_neg_of_pos_of_neg (by positivity)
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos gx (by change (r 0-x)*g x-2 ≤ 0; linarith))
    (mul_neg_of_pos_of_neg (sub_pos.mpr xr) neg)

end F4Support.SquareMQ
