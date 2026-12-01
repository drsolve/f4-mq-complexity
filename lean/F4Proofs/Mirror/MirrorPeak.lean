import F4Proofs.Mirror.MirrorEndpoint
import F4Proofs.Closure.SmoothClosure
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace F4Support.SquareMQ
open Real Set Filter Topology
open scoped ContDiff

/-- Local coordinate at a nondegenerate analytic peak. The height
difference is exactly a constant times its square, and its sign records
which side of the peak contains the point. -/
private theorem peak_coordinate {h : ℝ → ℝ} {p : ℝ} (analytic : AnalyticAt ℝ h p)
    (critical : deriv h p = 0) (curvature : iteratedDeriv 2 h p ≠ 0) :
    ∃ (u : ℝ → ℝ) (A : ℝ), AnalyticAt ℝ u p ∧ u p = 0 ∧ deriv u p = 1 ∧
      ∀ᶠ x in 𝓝 p, h p-h x = A*(u x)^2 ∧ (0 ≤ u x ↔ p ≤ x) ∧ (u x ≤ 0 ↔ x ≤ p) := by
  let f := fun x => h p-h x
  have af : AnalyticAt ℝ f p := analyticAt_const.fun_sub analytic
  have order : analyticOrderAt f p = (2 : ℕ) := by
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero af).mpr
    constructor
    · intro k hk
      interval_cases k
      · simp [f]
      · simp [f, iteratedDeriv_const_sub (by decide : 0 < 1), critical, iteratedDeriv_one]
    · simpa [f, iteratedDeriv_const_sub (by decide : 0 < 2)] using curvature
  obtain ⟨g,ag,gn,factor⟩ := af.analyticOrderAt_eq_natCast.mp order
  let w (x : ℝ) := √(g x/g p)
  have wp : w p = 1 := by simp [w,gn]
  have aw : AnalyticAt ℝ w p := by
    apply ContDiffAt.analyticAt
    exact ((ag.fun_div analyticAt_const gn).contDiffAt.sqrt (by simp [gn]))
  let u := fun x => (x-p)*w x
  have au : AnalyticAt ℝ u p := (analyticAt_id.fun_sub analyticAt_const).fun_mul aw
  have du : deriv u p = 1 := by
    simpa [u,Pi.mul_def,wp] using (((hasDerivAt_id p).sub_const p).mul aw.differentiableAt.hasDerivAt).deriv
  refine ⟨u,g p,au,by simp [u],du,?_⟩
  have near : ∀ᶠ x in 𝓝 p, 0 < g x/g p :=
    (ag.fun_div analyticAt_const gn).continuousAt (Ioi_mem_nhds (by simp [gn]))
  filter_upwards [factor,near] with x eqn pos
  have posw : 0 < w x := sqrt_pos_of_pos pos
  have square : w x^2=g x/g p := sq_sqrt pos.le
  refine ⟨?_, (mul_nonneg_iff_of_pos_right posw).trans sub_nonneg, ?_⟩
  · change h p-h x = (x-p)^2*g x at eqn
    rw [eqn, show u x^2=(x-p)^2*w x^2 by simp [u,mul_pow],square]
    field_simp
  · change (x-p)*w x ≤ 0 ↔ x ≤ p
    constructor
    · intro le; by_contra! lt; exact le.not_gt (mul_pos (sub_pos.mpr lt) posw)
    · intro le; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) posw.le

/-- Near the peak the opposite branch is analytic: in the quadratic
coordinate it is the local inverse evaluated at the negative coordinate.
This also proves the two-sided derivative, including approach from the left. -/
theorem oppositeAbscissa_at_peak {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (hk : 0 < k) (root : 1 ≤ r 0) {p : ℝ} (P : HeightPeak (smoothHeight m k) (r 0) p) :
    AnalyticAt ℝ (oppositeAbscissa R hk P) p ∧ HasDerivAt (oppositeAbscissa R hk P) (-1) p := by
  let h := smoothHeight m k
  have curv := smoothHeight_right_curvature R hk root P le_rfl P.interior.2
  obtain ⟨u,A,au,up,du,coord⟩ := peak_coordinate
    (smoothHeight_contDiff m k (n := ω)).contDiffAt.analyticAt P.isLocalMax.deriv_eq_zero curv.ne
  have nz : deriv u p ≠ 0 := du ▸ one_ne_zero
  let inv := au.hasStrictDerivAt.localInverse u (deriv u p) p nz
  have at_zero : inv (u p) = p := (au.hasStrictDerivAt.eventually_left_inverse nz).self_of_nhds
  let v (x : ℝ) := inv (-(u x))
  have fix : -(u p) = u p := by rw [up,neg_zero]
  have ai : AnalyticAt ℝ inv (-(u p)) := by rw [fix]; exact au.analyticAt_localInverse nz
  have di : HasDerivAt inv (deriv u p)⁻¹ (-(u p)) :=
    by rw [fix]; exact (au.hasStrictDerivAt.to_localInverse nz).hasDerivAt
  have av : AnalyticAt ℝ v p := ai.comp (f := fun x => -(u x)) au.fun_neg
  have dv : HasDerivAt v (-1) p := by
    simpa [v,du,Function.comp_def,Pi.neg_def] using di.comp p au.differentiableAt.hasDerivAt.neg
  have vp : v p=p := by change inv (-(u p))=p; rw [fix,at_zero]
  have tend : Tendsto v (𝓝 p) (𝓝 p) := by simpa only [vp] using av.continuousAt.tendsto
  have reflect : ∀ᶠ x in 𝓝 p, u (v x) = -(u x) := by
    have negt : Tendsto (fun x => -(u x)) (𝓝 p) (𝓝 (u p)) := by
      simpa only [fix] using au.fun_neg.continuousAt.tendsto
    exact negt.eventually (au.hasStrictDerivAt.eventually_right_inverse nz)
  have interior : ∀ᶠ x in 𝓝 p, x ∈ Ioo (-1) (r 0) := isOpen_Ioo.mem_nhds P.interior
  have same : oppositeAbscissa R hk P =ᶠ[𝓝 p] v := by
    filter_upwards [interior,tend.eventually interior,coord,tend.eventually coord,reflect] with
      x hx hv ⟨ex,rx,lx⟩ ⟨ev,rv,lv⟩ ref
    have eqv : h (v x)=h x := by dsimp [h]; rw [ref,neg_sq] at ev; linarith only [ex,ev]
    apply (smoothHeight_opposite R hk P (Ioo_subset_Icc_self hx)).unique
      (oppositeAbscissa_spec R hk P (Ioo_subset_Icc_self hx))
    refine ⟨eqv,?_⟩
    split
    · rename_i right
      exact ⟨hv.1.le,lv.mp (by rw [ref]; exact neg_nonpos.mpr (rx.mpr right))⟩
    · rename_i left
      exact ⟨rv.mp (by rw [ref]; exact neg_nonneg.mpr (lx.mpr (le_of_not_ge left))),hv.2.le⟩
  exact ⟨av.congr same.symm,dv.congr_of_eventuallyEq same⟩

/-- The displacement has derivative two at the peak and is analytic there. -/
theorem mirrorDisplacement_at_peak {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (hk : 0 < k) (root : 1 ≤ r 0) {p : ℝ} (P : HeightPeak (smoothHeight m k) (r 0) p) :
    AnalyticAt ℝ (mirrorDisplacement R hk P) p ∧ HasDerivAt (mirrorDisplacement R hk P) 2 p := by
  obtain ⟨a,d⟩ := oppositeAbscissa_at_peak R hk root P
  exact ⟨analyticAt_id.fun_sub a, ((hasDerivAt_id p).sub d).congr_deriv (by norm_num)⟩

end F4Support.SquareMQ
