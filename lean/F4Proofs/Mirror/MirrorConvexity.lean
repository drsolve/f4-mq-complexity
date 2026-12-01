import F4Proofs.Mirror.MirrorPeak
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Order.Monotone.Union

namespace F4Support.SquareMQ
open Real Set Filter Topology
open scoped ContDiff

/-- The quantity Q of L1.2 in degree coordinates. Reflection leaves
the square of the first derivative and the second derivative invariant. -/
noncomputable def mirrorQ (m k : ℕ) (t : ℝ) :=
  (deriv (mirrorLogHeight m k) t)^2 / (-iteratedDeriv 2 (mirrorLogHeight m k) t)

/-- Comparison for an actual equal-height pair, including a negative
left coordinate as required at the end of L1.3. -/
def MirrorPairComparison (m k : ℕ) (endpt p : ℝ) : Prop :=
  ∀ l ∈ Ioo (-1) p, ∀ d ∈ Ioo p endpt, smoothHeight m k l = smoothHeight m k d →
    mirrorQ m k d < mirrorQ m k l

section
variable {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r) (hk : 0 < k)
    {p : ℝ} (P : HeightPeak (smoothHeight m k) (r 0) p)
include R hk

theorem mirrorLogHeight_analyticAt {x : ℝ} (hx : x ∈ Ioo (-1) (r 0)) :
    AnalyticAt ℝ (mirrorLogHeight m k) x :=
  ((smoothHeight_contDiff m k (n := ω)).contDiffAt.log (smoothHeight_pos R hk hx.1 hx.2).ne').analyticAt

theorem smoothHeight_second_from_log {x : ℝ} (hx : x ∈ Ioo (-1) (r 0)) :
    iteratedDeriv 2 (smoothHeight m k) x = smoothHeight m k x *
      ((deriv (mirrorLogHeight m k) x)^2 + iteratedDeriv 2 (mirrorLogHeight m k) x) := by
  let G := mirrorLogHeight m k
  let h := smoothHeight m k
  have pos := smoothHeight_pos R hk hx.1 hx.2
  have near : exp ∘ G =ᶠ[𝓝 x] h := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact exp_log (smoothHeight_pos R hk ht.1 ht.2)
  have eqn := (near.iteratedDeriv 2).self_of_nhds
  rw [iteratedDeriv_comp_two contDiff_exp.contDiffAt (mirrorLogHeight_analyticAt R hk hx).contDiffAt,
    iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.deriv_exp,
    show exp (G x) = h x from exp_log pos, ← mul_add] at eqn
  exact eqn.symm

/-- Q is below one precisely on the part of the row with negative
height curvature. This test also covers equality at an inflection. -/
theorem mirrorQ_lt_one_iff {x : ℝ} (hx : x ∈ Ioo (-1) (r 0)) :
    mirrorQ m k x < 1 ↔ iteratedDeriv 2 (smoothHeight m k) x < 0 := by
  have pos := smoothHeight_pos R hk hx.1 hx.2
  unfold mirrorQ
  rw [div_lt_one (neg_pos.mpr (mirrorLogHeight_curvature R hk hx)),smoothHeight_second_from_log R hk hx]
  constructor
  · intro hlt; exact mul_neg_of_pos_of_neg pos (by linarith)
  · intro hlt; linarith [neg_of_mul_neg_right hlt pos.le]

private theorem correctedQ_deriv {x : ℝ} (hx : x ∈ Ioo (-1) (r 0)) :
    let G := mirrorLogHeight m k
    HasDerivAt (fun t => mirrorQ m k t + 2*G t)
      ((deriv G x)^2 * iteratedDeriv 3 G x / (iteratedDeriv 2 G x)^2) x := by
  let G := mirrorLogHeight m k
  have ag := mirrorLogHeight_analyticAt R hk hx
  have nz := (mirrorLogHeight_curvature R hk hx).ne
  simp only [show 2=1+1 by decide, iteratedDeriv_succ, iteratedDeriv_zero] at nz
  simp only [mirrorQ, show 3=2+1 by decide, show 2=1+1 by decide, iteratedDeriv_succ, iteratedDeriv_zero]
  apply ((((ag.deriv.differentiableAt.hasDerivAt.pow 2).div
    ag.deriv.deriv.differentiableAt.hasDerivAt.neg (neg_ne_zero.mpr nz)).add
    (ag.differentiableAt.hasDerivAt.const_mul 2))).congr_deriv
  simp only [Pi.neg_apply, Pi.pow_apply]
  field_simp [nz]
  ring

include P

theorem mirrorLogHeight_slopes {x : ℝ} (hx : x ∈ Ioo (-1) (r 0)) :
    (x < p → 0 < deriv (mirrorLogHeight m k) x) ∧
    (p < x → deriv (mirrorLogHeight m k) x < 0) := by
  let G := mirrorLogHeight m k
  have dec : StrictAntiOn (deriv G) (Ioo (-1) (r 0)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · intro t ht
      exact (mirrorLogHeight_analyticAt R hk ht).deriv.continuousAt.continuousWithinAt
    · intro t ht
      simpa only [show 2=1+1 by decide, iteratedDeriv_succ, iteratedDeriv_zero] using
        mirrorLogHeight_curvature R hk (interior_subset ht)
  have pos := smoothHeight_pos R hk P.interior.1 P.interior.2
  have diff := (smoothHeight_contDiff m k (n := 1)).differentiable one_ne_zero p
  have zero : deriv G p = 0 := by
    rw [show deriv G p = _ from (diff.hasDerivAt.log pos.ne').deriv, P.isLocalMax.deriv_eq_zero, zero_div]
  exact ⟨fun lt => zero ▸ dec hx P.interior lt, fun lt => zero ▸ dec P.interior hx lt⟩

/-- The step E ⇒ M of L1.3. A nonnegative left curvature settles the
comparison directly. Otherwise integrate the sign of (Q+2G)' on the
two intervals separated by the peak, where the derivative vanishes. -/
theorem mirrorPairComparison_of_third_deriv (root : 1 ≤ r 0)
    (third : ∀ l ∈ Ioo (-1) p, ∀ d ∈ Ioo p (r 0), smoothHeight m k l = smoothHeight m k d →
      iteratedDeriv 2 (smoothHeight m k) l < 0 →
      ∀ t ∈ Ioo l d, iteratedDeriv 3 (mirrorLogHeight m k) t < 0) :
    MirrorPairComparison m k (r 0) p := by
  intro l hl d hd eqn
  have li : l ∈ Ioo (-1) (r 0) := ⟨hl.1,hl.2.trans P.interior.2⟩
  have di : d ∈ Ioo (-1) (r 0) := ⟨P.interior.1.trans hd.1,hd.2⟩
  by_cases concave : iteratedDeriv 2 (smoothHeight m k) l < 0
  · let G := mirrorLogHeight m k
    let F := fun t => mirrorQ m k t + 2*G t
    have dec {a b : ℝ} (la : l ≤ a) (bd : b ≤ d) (side : b ≤ p ∨ p ≤ a) : StrictAntiOn F (Icc a b) := by
      have mem {t : ℝ} (ht : t ∈ Icc a b) : t ∈ Ioo (-1) (r 0) :=
        ⟨li.1.trans_le (la.trans ht.1),(ht.2.trans bd).trans_lt di.2⟩
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      · exact fun t ht => (correctedQ_deriv R hk (mem ht)).continuousAt.continuousWithinAt
      · rw [interior_Icc]
        intro t ht
        have ti := mem (Ioo_subset_Icc_self ht)
        have dh := mirrorLogHeight_slopes R hk P ti
        have nz : deriv G t ≠ 0 := side.elim
          (fun bp => (dh.1 (ht.2.trans_le bp)).ne') (fun pa => (dh.2 (pa.trans_lt ht.1)).ne)
        have neg := third l hl d hd eqn concave t ⟨la.trans_lt ht.1,ht.2.trans_le bd⟩
        rw [show deriv F t = _ from (correctedQ_deriv R hk ti).deriv]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero nz) neg)
          (sq_pos_of_ne_zero (mirrorLogHeight_curvature R hk ti).ne)
    have left := dec (a := l) (b := p) le_rfl hd.1.le (Or.inl le_rfl)
    have right := dec (a := p) (b := d) hl.2.le le_rfl (Or.inr le_rfl)
    have cmp := (right ⟨le_rfl,hd.1.le⟩ ⟨hd.1.le,le_rfl⟩ hd.1).trans
      (left ⟨le_rfl,hl.2.le⟩ ⟨hl.2.le,le_rfl⟩ hl.2)
    exact lt_of_add_lt_add_right (show mirrorQ m k d + 2*G d < mirrorQ m k l + 2*G d by
      simpa only [F, show G l=G d from congrArg log eqn] using cmp)
  · exact ((mirrorQ_lt_one_iff R hk di).2 (smoothHeight_right_curvature R hk root P hd.1.le hd.2)).trans_le
      (le_of_not_gt (fun lt => concave ((mirrorQ_lt_one_iff R hk li).1 lt)))

private theorem opposite_interior {x : ℝ} (hx : x ∈ Ioo (-1) (r 0)) (ne : x ≠ p) :
    let y := oppositeAbscissa R hk P x
    y ∈ Ioo (-1) (r 0) ∧ ((x < p ∧ p < y) ∨ (p < x ∧ y < p)) := by
  let y := oppositeAbscissa R hk P x
  obtain ⟨eqn,side⟩ := oppositeAbscissa_spec R hk P (Ioo_subset_Icc_self hx)
  change smoothHeight m k y = _ at eqn
  have pos := smoothHeight_pos R hk hx.1 hx.2
  have yl : y ≠ -1 := by
    intro e; rw [e, show smoothHeight m k (-1)=0 by simp [smoothHeight]] at eqn; exact pos.ne eqn
  have yr : y ≠ r 0 := by
    intro e; rw [e, show smoothHeight m k (r 0)=0 by simp [smoothHeight,R.roots 0 hk]] at eqn
    exact pos.ne eqn
  rcases lt_or_gt_of_ne ne with lt | gt
  · change (if p ≤ x then y ∈ _ else y ∈ _) at side
    rw [if_neg lt.not_ge] at side
    have strict := P.rising (a := x) (b := p) ⟨hx.1.le,lt.le⟩ ⟨P.interior.1.le,le_rfl⟩ lt
    have py := lt_of_le_of_ne side.1 (by intro e; rw [e,eqn] at strict; exact strict.false)
    exact ⟨⟨P.interior.1.trans py,lt_of_le_of_ne side.2 yr⟩,Or.inl ⟨lt,py⟩⟩
  · change (if p ≤ x then y ∈ _ else y ∈ _) at side
    rw [if_pos gt.le] at side
    have strict := P.falling (a := p) (b := x) ⟨le_rfl,P.interior.2.le⟩ ⟨gt.le,hx.2.le⟩ gt
    have yp := lt_of_le_of_ne side.2 (by intro e; rw [← e,eqn] at strict; exact strict.false)
    exact ⟨⟨lt_of_le_of_ne side.1 yl.symm,yp.trans P.interior.2⟩,Or.inr ⟨gt,yp⟩⟩

/-- Analyticity off the peak follows by inverting the log height on the
opposite branch. At the peak use the quadratic coordinate of L1.3. -/
theorem oppositeAbscissa_analytic (root : 1 ≤ r 0) {x : ℝ} (hx : x ∈ Ioo (-1) (r 0)) :
    AnalyticAt ℝ (oppositeAbscissa R hk P) x := by
  by_cases peak : x = p
  · subst x; exact (oppositeAbscissa_at_peak R hk root P).1
  let y := oppositeAbscissa R hk P x
  let G := mirrorLogHeight m k
  obtain ⟨hy,pair⟩ := opposite_interior R hk P hx peak
  have ax := mirrorLogHeight_analyticAt R hk hx
  have ay := mirrorLogHeight_analyticAt R hk hy
  have eqn : G y = G x := congrArg log (oppositeAbscissa_spec R hk P (Ioo_subset_Icc_self hx)).1
  have slopes := mirrorLogHeight_slopes R hk P hy
  have nz : deriv G y ≠ 0 := pair.elim (fun h => (slopes.2 h.2).ne) (fun h => (slopes.1 h.2).ne')
  let inv := ay.hasStrictDerivAt.localInverse G (deriv G y) y nz
  let w := inv ∘ G
  have ai : AnalyticAt ℝ inv (G x) := eqn ▸ ay.analyticAt_localInverse nz
  have aw : AnalyticAt ℝ w x := ai.comp ax
  have wx : w x=y := by change inv (G x)=y; rw [← eqn]; exact (ay.hasStrictDerivAt.eventually_left_inverse nz).self_of_nhds
  have tend : Tendsto w (𝓝 x) (𝓝 y) := by simpa only [wx] using aw.continuousAt.tendsto
  have same : ∀ᶠ t in 𝓝 x, G (w t)=G t := by
    have tg : Tendsto G (𝓝 x) (𝓝 (G y)) := by simpa only [eqn] using ax.continuousAt.tendsto
    exact tg.eventually (ay.hasStrictDerivAt.eventually_right_inverse nz)
  have sign : (x-p)*(w x-p) < 0 := by
    rw [wx]
    rcases pair with ⟨l,d⟩ | ⟨d,l⟩
    · exact mul_neg_of_neg_of_pos (sub_neg.mpr l) (sub_pos.mpr d)
    · exact mul_neg_of_pos_of_neg (sub_pos.mpr d) (sub_neg.mpr l)
  have opposite : ∀ᶠ t in 𝓝 x, (t-p)*(w t-p) < 0 :=
    ((continuousAt_id.sub continuousAt_const).mul (aw.continuousAt.sub continuousAt_const))
      (Iio_mem_nhds sign)
  apply aw.congr
  filter_upwards [isOpen_Ioo.mem_nhds hx,tend (isOpen_Ioo.mem_nhds hy),same,opposite] with
    t ht hw equal negative
  apply (smoothHeight_opposite R hk P (Ioo_subset_Icc_self ht)).unique _ (oppositeAbscissa_spec R hk P (Ioo_subset_Icc_self ht))
  constructor
  · exact log_injOn_pos (smoothHeight_pos R hk hw.1 hw.2) (smoothHeight_pos R hk ht.1 ht.2) equal
  · rcases mul_neg_iff.mp negative with ⟨pos,neg⟩ | ⟨neg,pos⟩
    · simpa [le_of_lt (sub_pos.mp pos)] using (show w t ∈ Icc (-1) p from ⟨hw.1.le,(sub_neg.mp neg).le⟩)
    · simpa [(sub_neg.mp neg).not_ge] using (show w t ∈ Icc p (r 0) from ⟨(sub_pos.mp pos).le,hw.2.le⟩)

end

/-- Differentiate G(y(x)) = G(x) twice. The sign of G'(y) reverses
when the two branches exchange roles. -/
private theorem mirror_second_negative {a b a₂ b₂ v v₂ : ℝ} (na : a₂ < 0) (nb : b₂ < 0)
    (first : a = b*v) (second : a₂ = b₂*v^2+b*v₂)
    (cmp : (0 < b ∧ a^2/(-a₂) < b^2/(-b₂)) ∨ (b < 0 ∧ b^2/(-b₂) < a^2/(-a₂))) :
    v₂ < 0 := by
  by_contra! pos
  rcases cmp with ⟨hb,h⟩ | ⟨hb,h⟩
  · have lt := (div_lt_div_iff₀ (neg_pos.mpr na) (neg_pos.mpr nb)).mp h
    rw [first,second] at lt
    nlinarith only [lt, mul_nonneg (mul_nonneg (sq_nonneg b) hb.le) pos]
  · have lt := (div_lt_div_iff₀ (neg_pos.mpr nb) (neg_pos.mpr na)).mp h
    rw [first,second] at lt
    nlinarith only [lt, mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hb.le) pos]

private theorem oppositeAbscissa_curvature {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (hk : 0 < k) (root : 1 ≤ r 0) {p : ℝ} (P : HeightPeak (smoothHeight m k) (r 0) p)
    (compare : MirrorPairComparison m k (r 0) p) {x : ℝ} (hx : x ∈ Ioo (-1) (r 0)) (ne : x ≠ p) :
    iteratedDeriv 2 (oppositeAbscissa R hk P) x < 0 := by
  let u := oppositeAbscissa R hk P
  let G := mirrorLogHeight m k
  obtain ⟨hy,pair⟩ := opposite_interior R hk P hx ne
  have equal := (oppositeAbscissa_spec R hk P (Ioo_subset_Icc_self hx)).1
  have near : G ∘ u =ᶠ[𝓝 x] G := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact congrArg log (oppositeAbscissa_spec R hk P (Ioo_subset_Icc_self ht)).1
  have au := oppositeAbscissa_analytic R hk P root hx
  have ay := mirrorLogHeight_analyticAt R hk hy
  have first := near.deriv_eq
  have second := (near.iteratedDeriv 2).self_of_nhds
  rw [deriv_comp x ay.differentiableAt au.differentiableAt] at first
  rw [iteratedDeriv_comp_two ay.contDiffAt au.contDiffAt] at second
  apply mirror_second_negative (mirrorLogHeight_curvature R hk hx) (mirrorLogHeight_curvature R hk hy)
    first.symm second.symm
  rcases pair with ⟨lt,gt⟩ | ⟨gt,lt⟩
  · exact Or.inr ⟨(mirrorLogHeight_slopes R hk P hy).2 gt,compare x ⟨hx.1,lt⟩ (u x) ⟨gt,hy.2⟩ equal.symm⟩
  · exact Or.inl ⟨(mirrorLogHeight_slopes R hk P hy).1 lt,compare (u x) ⟨hy.1,lt⟩ x ⟨gt,hx.2⟩ equal⟩

/-- L1.3: the strict comparison of Q on equal-height pairs gives
strict convexity of the actual displacement. At the peak the derivative
is continuous, so the two strictly increasing derivatives glue there. -/
theorem mirrorDisplacement_strictConvex_of_pair_comparison {m k : ℕ} {r : ℕ → ℝ}
    (R : MirrorRootSystem m k r) (hk : 0 < k) (root : 1 ≤ r 0)
    {p : ℝ} (P : HeightPeak (smoothHeight m k) (r 0) p) (compare : MirrorPairComparison m k (r 0) p) :
    StrictConvexOn ℝ (Ico 0 (r 0)) (mirrorDisplacement R hk P) := by
  let c := mirrorDisplacement R hk P
  have ac {t : ℝ} (ht : t ∈ Ioo (-1) (r 0)) : AnalyticAt ℝ c t :=
    analyticAt_id.fun_sub (oppositeAbscissa_analytic R hk P root ht)
  have pos {t : ℝ} (ht : t ∈ Ioo (-1) (r 0)) (ne : t ≠ p) : 0 < deriv (deriv c) t := by
    have au := oppositeAbscissa_analytic R hk P root ht
    have neg := oppositeAbscissa_curvature R hk root P compare ht ne
    have eqn := iteratedDeriv_fun_sub (n := 2) (f := id) (g := oppositeAbscissa R hk P)
      (x := t) contDiffAt_id au.contDiffAt
    change iteratedDeriv 2 c t = _ at eqn
    simp only [show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero,deriv_id',deriv_const] at eqn neg
    linarith
  have pm := P.interior
  have left : StrictMonoOn (deriv c) (Ioc (-1) p) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    · exact fun t ht => (ac ⟨ht.1,ht.2.trans_lt pm.2⟩).deriv.continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      exact fun t ht => pos ⟨ht.1,ht.2.trans pm.2⟩ ht.2.ne
  have right : StrictMonoOn (deriv c) (Ico p (r 0)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
    · exact fun t ht => (ac ⟨pm.1.trans_le ht.1,ht.2⟩).deriv.continuousAt.continuousWithinAt
    · rw [interior_Ico]
      exact fun t ht => pos ⟨pm.1.trans ht.1,ht.2⟩ ht.1.ne'
  have mono := left.union right (isGreatest_Ioc pm.1) (isLeast_Ico pm.2)
  rw [Ioc_union_Ico_eq_Ioo pm.1 pm.2] at mono
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ico _ _)
  · exact fun t ht => (ac ⟨lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) ht.1,ht.2⟩).continuousAt.continuousWithinAt
  · rw [interior_Ico]
    exact mono.mono (Ioo_subset_Ioo_left (by norm_num))

/-- Uniform width with the L1 input stated as the equal-height comparison
in the manuscript. The actual roots, peak, rounding errors and exceptional
rank triggers are shared with the discrete induction. -/
theorem squareMQWidth_of_pair_comparisons
    (bounds : ∀ (n : ℕ) (J : Set (Mono (n+1))), 2 ≤ n+1 → SquareStaircase J →
      ∀ (i : Fin (n+1)) (k : ℕ) (hk : 0 < k), i.val+1+k=n+1 →
        cutoff J i.val+2 ≤ cutoff J (i.val+1) →
        ∀ {r : ℕ → ℝ} (R : MirrorRootSystem (n+1) k r) {p : ℝ}
          (P : HeightPeak (smoothHeight (n+1) k) (r 0) p),
          MirrorPairComparison (n+1) k (r 0) p ∧
          ExceptionalRanks J i (mirrorRowError J i (mirrorDisplacement R hk P))) : SquareMQWidth := by
  apply squareMQWidth_of_smooth_row_bounds
  intro n J hn hJ i k hk order span r R p P
  obtain ⟨compare,ranks⟩ := bounds n J hn hJ i k hk order span R P
  have cap := (firstRoot_cutoff R hJ (⟨i.val+1,by omega⟩ : Fin (n+1)) order).1
  have lower : (1:ℝ) ≤ (cutoff J (i.val+1) : ℝ) := by exact_mod_cast (by omega : 1 ≤ cutoff J (i.val+1))
  exact ⟨mirrorDisplacement_strictConvex_of_pair_comparison R hk (lower.trans cap.le) P compare,ranks⟩

end F4Support.SquareMQ
