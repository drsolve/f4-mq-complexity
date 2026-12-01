import F4Proofs.Mirror.MirrorDerivatives

namespace F4Support.SquareMQ
open Real Set Finset Filter Topology
open scoped ContDiff

/-- On the increasing branch this difference vanishes at an inflection. -/
noncomputable def inflectionMargin (m k : ℕ) (t : ℝ) :=
  deriv (mirrorLogHeight m k) t - √(-iteratedDeriv 2 (mirrorLogHeight m k) t)

private theorem rootPower_nonneg {m k q : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    {t : ℝ} (ht : t ∈ Ioo (-1) (r 0)) : 0 ≤ rootPowerSum k q r t := by
  apply sum_nonneg
  intro i hi
  have gap : t < r i := by
    rcases Nat.eq_zero_or_pos i with rfl | pos
    · exact ht.2
    · linarith [ht.2,R.separated 0 i pos (mem_range.mp hi)]
  exact inv_nonneg.mpr (pow_nonneg (sub_pos.mpr gap).le _)

/-- G''' < 2(-G'')^(3/2) on the whole positive branch. Termwise,
the positive Gamma cube sum is at most the square sum divided by t+1.
The other Gamma square sum makes the comparison strict. -/
theorem mirrorLogHeight_third_upper {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (hk : 0 < k) {t : ℝ} (ht : t ∈ Ioo (-1) (r 0)) :
    let G := mirrorLogHeight m k
    let M := -iteratedDeriv 2 G t
    iteratedDeriv 3 G t < 2*M*√M := by
  let a := t+1
  let b := (m:ℝ)+k+1-t
  let M := -iteratedDeriv 2 (mirrorLogHeight m k) t
  have ha : 0 < a := by dsimp [a]; linarith [ht.1]
  have hb : 0 < b := by dsimp [b]; linarith [ht.2,R.below 0 hk]
  have posM : 0 < M := neg_pos.mpr (mirrorLogHeight_curvature R hk ht)
  have less : gammaPowerSum 2 a < M := by
    dsimp [M,a]
    rw [mirrorLogHeight_second R hk ht]
    linarith [rootPower_nonneg (q := 2) R ht,gammaPowerSum_pos (by decide : 2 ≤ 2) hb]
  have inv : a⁻¹ ≤ √M := by
    apply le_sqrt_of_sq_le
    refine le_trans ?_ less.le
    rw [gammaPowerSum_shift (by decide) ha, inv_pow]
    exact le_add_of_nonneg_right (gammaPowerSum_pos (by decide : 2 ≤ 2) (by positivity)).le
  have cube := (gammaPowerSum_three_le ha).trans (mul_le_mul_of_nonneg_right inv
    (gammaPowerSum_pos (by decide : 2 ≤ 2) ha).le)
  have strict := mul_lt_mul_of_pos_left less (sqrt_pos_of_pos posM)
  change iteratedDeriv 3 (mirrorLogHeight m k) t < 2*M*√M
  rw [mirrorLogHeight_third R hk ht]
  change 2*(gammaPowerSum 3 a-gammaPowerSum 3 b-rootPowerSum k 3 r t) < _
  nlinarith only [cube,strict,rootPower_nonneg (q := 3) R ht,gammaPowerSum_pos (by decide : 2 ≤ 3) hb]

theorem inflectionMargin_strictAnti {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (hk : 0 < k) : StrictAntiOn (inflectionMargin m k) (Ioo (-1) (r 0)) := by
  let G := mirrorLogHeight m k
  have neg {t : ℝ} (ht : t ∈ Ioo (-1) (r 0)) :
      ∃ v < 0, HasDerivAt (inflectionMargin m k) v t := by
    have ag : AnalyticAt ℝ G t := ((smoothHeight_contDiff m k (n := ω)).contDiffAt.log
      (smoothHeight_pos R hk ht.1 ht.2).ne').analyticAt
    have d₂ : HasDerivAt (deriv G) (iteratedDeriv 2 G t) t := by
      simpa only [show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero] using ag.deriv.differentiableAt.hasDerivAt
    have d₃ : HasDerivAt (iteratedDeriv 2 G) (iteratedDeriv 3 G t) t := by
      simpa only [show 3=2+1 by decide,show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero]
        using ag.deriv.deriv.differentiableAt.hasDerivAt
    have pos := neg_pos.mpr (mirrorLogHeight_curvature R hk ht)
    refine ⟨_, ?_, d₂.sub (d₃.neg.sqrt pos.ne')⟩
    have root : 0 < √(-iteratedDeriv 2 G t) := sqrt_pos_of_pos pos
    have up := mirrorLogHeight_third_upper R hk ht
    change iteratedDeriv 3 G t < 2*(-iteratedDeriv 2 G t)*√(-iteratedDeriv 2 G t) at up
    change iteratedDeriv 2 G t - (-iteratedDeriv 3 G t)/(2*√(-iteratedDeriv 2 G t)) < 0
    apply sub_neg.mpr
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith only [up]
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · intro t ht; obtain ⟨_,_,dv⟩ := neg ht; exact dv.continuousAt.continuousWithinAt
  · intro t ht; obtain ⟨_,hv,dv⟩ := neg (interior_subset ht); rwa [dv.deriv]

private theorem third_negative_near_root {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (hk : 0 < k) {l : ℝ} (hl : 0 < l) (lr : l < r 0) :
    ∃ d ∈ Ioo l (r 0), iteratedDeriv 3 (mirrorLogHeight m k) d < 0 := by
  obtain ⟨d,low,high⟩ := exists_between (max_lt lr (by linarith : r 0-1/2 < r 0))
  have ld : l < d := (le_max_left _ _).trans_lt low
  have gap := (le_max_right _ _).trans_lt low
  have a : 1 ≤ d+1 := by linarith
  have pa : 0 < d+1 := by linarith
  have ia : (d+1)⁻¹ ≤ 1 := (inv_le_one₀ pa).mpr a
  have sqbound := pow_le_pow_left₀ (inv_pos.mpr pa).le ia 2
  have upper := gammaPowerSum_two_upper pa
  rw [← inv_pow] at upper
  have cube := (gammaPowerSum_three_le pa).trans
    (mul_le_mul_of_nonneg_right ia (gammaPowerSum_pos (by decide : 2 ≤ 2) pa).le)
  have di : d ∈ Ioo (-1) (r 0) := ⟨by linarith,high⟩
  have first : ((r 0-d)^3)⁻¹ ≤ rootPowerSum k 3 r d := by
    apply single_le_sum (f := fun i => ((r i-d)^3)⁻¹) _ (mem_range.mpr hk)
    intro i hi
    have lt : d < r i := by
      rcases Nat.eq_zero_or_pos i with rfl | pos
      · exact high
      · linarith [R.separated 0 i pos (mem_range.mp hi)]
    positivity
  have small := pow_le_pow_left₀ (sub_pos.mpr high).le (by linarith : r 0-d ≤ 1/2) 3
  have big := inv_anti₀ (pow_pos (sub_pos.mpr high) 3) small
  simp only [one_pow] at sqbound
  norm_num at big
  refine ⟨d,⟨ld,high⟩,?_⟩
  rw [mirrorLogHeight_third R hk di]
  linarith [gammaPowerSum_pos (by decide : 2 ≤ 3) (by linarith [R.below 0 hk] : 0 < (m:ℝ)+k+1-d)]

/-- It suffices to check the margin at a zero of G''' with positive
degree. There is at most one by strict decrease. Any failure at a
positive concave point would force such a zero farther to its right. -/
theorem left_pole_bound_of_zero_test {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (hk : 0 < k)
    (test : ∀ t ∈ Ioo 0 (r 0), iteratedDeriv 3 (mirrorLogHeight m k) t = 0 →
      0 ≤ inflectionMargin m k t) {l : ℝ} (hl : l ∈ Ioo 0 (r 0))
    (concave : iteratedDeriv 2 (smoothHeight m k) l < 0) :
    gammaPowerSum 3 (l+1) - gammaPowerSum 3 ((m:ℝ)+k+1-l) ≤ rootPowerSum k 3 r l := by
  let G := mirrorLogHeight m k
  let F := iteratedDeriv 3 G
  have li : l ∈ Ioo (-1) (r 0) := ⟨by linarith [hl.1],hl.2⟩
  have pos := smoothHeight_pos R hk li.1 li.2
  rw [smoothHeight_second_from_log R hk li] at concave
  have sq := neg_of_mul_neg_right concave pos.le
  have neg : inflectionMargin m k l < 0 :=
    sub_neg.mpr (Real.lt_sqrt_of_sq_lt (by linarith : (deriv G l)^2 < -iteratedDeriv 2 G l))
  by_contra! fail
  have fl : 0 < F l := by dsimp [F,G]; rw [mirrorLogHeight_third R hk li]; linarith
  obtain ⟨d,hd,fd⟩ := third_negative_near_root R hk hl.1 hl.2
  have cont : ContinuousOn F (Set.Icc l d) := by
    intro t ht
    have ti : t ∈ Ioo (-1) (r 0) := ⟨li.1.trans_le ht.1,ht.2.trans_lt hd.2⟩
    have ag : AnalyticAt ℝ G t := ((smoothHeight_contDiff m k (n := ω)).contDiffAt.log
      (smoothHeight_pos R hk ti.1 ti.2).ne').analyticAt
    simpa only [F,show 3=2+1 by decide,show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero]
      using ag.deriv.deriv.deriv.continuousAt.continuousWithinAt (s := Set.Icc l d)
  obtain ⟨t,ht,zero⟩ := intermediate_value_Ioo' hd.1.le cont (show 0 ∈ Ioo (F d) (F l) from ⟨fd,fl⟩)
  have hp := test t ⟨hl.1.trans ht.1,ht.2.trans hd.2⟩ zero
  have lt := inflectionMargin_strictAnti R hk li ⟨li.1.trans ht.1,ht.2.trans hd.2⟩ ht.1
  linarith

/-- Uniform width follows from the margin test at the (at most one)
positive zero of the third log derivative in each eligible row, together
with the exceptional rank bounds for that same row. -/
theorem squareMQWidth_of_curvature_zero_and_ranks
    (bounds : ∀ (n : ℕ) (J : Set (Mono (n+1))), 2 ≤ n+1 → SquareStaircase J →
      ∀ (i : Fin (n+1)) (k : ℕ) (hk : 0 < k), i.val+1+k=n+1 →
        cutoff J i.val+2 ≤ cutoff J (i.val+1) →
        ∀ {r : ℕ → ℝ} (R : MirrorRootSystem (n+1) k r) {p : ℝ}
          (P : HeightPeak (smoothHeight (n+1) k) (r 0) p),
          (∀ t ∈ Ioo 0 (r 0), iteratedDeriv 3 (mirrorLogHeight (n+1) k) t = 0 →
            0 ≤ inflectionMargin (n+1) k t) ∧
          ExceptionalRanks J i (mirrorRowError J i (mirrorDisplacement R hk P))) : SquareMQWidth := by
  apply squareMQWidth_of_left_pole_and_ranks
  intro n J hn hJ i k hk order span r R p P
  obtain ⟨test,ranks⟩ := bounds n J hn hJ i k hk order span R P
  refine ⟨?_,ranks⟩
  intro l hl concave
  exact left_pole_bound_of_zero_test R hk test ⟨hl.1,hl.2.trans P.interior.2⟩ concave

end F4Support.SquareMQ
