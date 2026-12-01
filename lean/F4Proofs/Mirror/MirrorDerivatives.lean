import F4Proofs.Mirror.GammaSeries
import F4Proofs.Mirror.MirrorConvexity
import F4Proofs.Hilbert.SpanRegimes

namespace F4Support.SquareMQ
open Finset Set Filter Topology

section
variable {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r) (hk : 0 < k)
include R

private theorem pole_pos {t : ℝ} (ht : t ∈ Ioo (-1) (r 0)) {i : ℕ} (hi : i ∈ range k) :
    0 < r i-t := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · exact sub_pos.mpr ht.2
  · linarith [ht.2, R.separated 0 i h (mem_range.mp hi)]

private theorem rootPower_hasDerivAt (q : ℕ) {t : ℝ} (ht : t ∈ Ioo (-1) (r 0)) :
    HasDerivAt (rootPowerSum k q r) (q*rootPowerSum k (q+1) r t) t := by
  have term (i : ℕ) (hi : i ∈ range k) : HasDerivAt (fun x => ((r i-x)^q)⁻¹)
      ((q:ℝ)*((r i-t)^(q+1))⁻¹) t := by
    have hp := pole_pos R ht hi
    apply ((((hasDerivAt_id t).const_sub (r i)).pow q).inv (pow_ne_zero _ hp.ne')).congr_deriv
    cases q with
    | zero => simp
    | succ q =>
      simp only [id_eq, Nat.add_one_sub_one, Pi.pow_apply, pow_succ]
      field_simp [hp.ne']
  exact (HasDerivAt.fun_sum term).congr_deriv (by rw [rootPowerSum, mul_sum])

include hk

/-- The second log derivative in L1.2 is the negative sum of the
inverse squares from the roots and the two reciprocal Gamma factors. -/
theorem mirrorLogHeight_second {t : ℝ} (ht : t ∈ Ioo (-1) (r 0)) :
    iteratedDeriv 2 (mirrorLogHeight m k) t =
      -rootPowerSum k 2 r t - gammaPowerSum 2 (t+1) - gammaPowerSum 2 ((m:ℝ)+k+1-t) := by
  have near := Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun _ hx => mirrorLogHeight_deriv R hk hx
  have left := (logGammaSlope_hasDerivAt_series (by linarith [ht.1] : 0 < t+1)).comp t
    ((hasDerivAt_id t).add_const 1)
  have right := (logGammaSlope_hasDerivAt_series
    (by linarith [ht.2,R.below 0 hk] : 0 < (m:ℝ)+k+1-t)).comp t
    ((hasDerivAt_id t).const_sub ((m:ℝ)+k+1))
  have dh := ((right.sub left).sub (rootPower_hasDerivAt R 1 ht)).congr_of_eventuallyEq near
  rw [show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,dh.deriv]
  norm_num
  ring

/-- In the degree coordinate G''' = 2(D₃ − A₃). -/
theorem mirrorLogHeight_third {t : ℝ} (ht : t ∈ Ioo (-1) (r 0)) :
    iteratedDeriv 3 (mirrorLogHeight m k) t = 2*(gammaPowerSum 3 (t+1) -
      gammaPowerSum 3 ((m:ℝ)+k+1-t) - rootPowerSum k 3 r t) := by
  have near := Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun _ hx => mirrorLogHeight_second R hk hx
  have left := (gammaPowerSum_hasDerivAt (q := 2) (by decide) (by linarith [ht.1] : 0 < t+1)).comp t
    ((hasDerivAt_id t).add_const 1)
  have right := (gammaPowerSum_hasDerivAt (q := 2) (by decide)
    (by linarith [ht.2,R.below 0 hk] : 0 < (m:ℝ)+k+1-t)).comp t
    ((hasDerivAt_id t).const_sub ((m:ℝ)+k+1))
  have dh := (((rootPower_hasDerivAt R 2 ht).neg.sub left).sub right).congr_of_eventuallyEq near
  rw [show 3=2+1 by decide,iteratedDeriv_succ,dh.deriv]
  norm_num
  ring

/-- The third log derivative strictly decreases in degree (and the
third derivative of the reflected log height strictly decreases in s). -/
theorem mirrorLogHeight_third_strictAnti :
    StrictAntiOn (iteratedDeriv 3 (mirrorLogHeight m k)) (Ioo (-1) (r 0)) := by
  have neg {t : ℝ} (ht : t ∈ Ioo (-1) (r 0)) : ∃ v < 0,
      HasDerivAt (iteratedDeriv 3 (mirrorLogHeight m k)) v t := by
    have near := Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun _ hx => mirrorLogHeight_third R hk hx
    have pa : 0 < t+1 := by linarith [ht.1]
    have pb : 0 < (m:ℝ)+k+1-t := by linarith [ht.2,R.below 0 hk]
    have left := (gammaPowerSum_hasDerivAt (q := 3) (by decide) pa).comp t ((hasDerivAt_id t).add_const 1)
    have right := (gammaPowerSum_hasDerivAt (q := 3) (by decide) pb).comp t
      ((hasDerivAt_id t).const_sub ((m:ℝ)+k+1))
    refine ⟨_,?_,(((left.sub right).sub (rootPower_hasDerivAt R 3 ht)).const_mul 2).congr_of_eventuallyEq near⟩
    have A : 0 ≤ rootPowerSum k 4 r t := sum_nonneg fun i hi =>
      inv_nonneg.mpr (pow_nonneg (pole_pos R ht hi).le _)
    norm_num
    linarith [gammaPowerSum_pos (by decide : 2 ≤ 4) pa, gammaPowerSum_pos (by decide : 2 ≤ 4) pb]
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · intro t ht; obtain ⟨_,_,dv⟩ := neg ht; exact dv.continuousAt.continuousWithinAt
  · intro t ht; obtain ⟨_,hv,dv⟩ := neg (interior_subset ht); rwa [dv.deriv]

/-- A one-point sufficient condition for the Q comparison, in the
variables of L1.2. Only left points of strictly negative height curvature
need the non-strict comparison D₃ ≤ A₃. Strict decrease then supplies
the strict derivative sign at every point between the equal heights. -/
theorem mirrorPairComparison_of_left_pole_bound (root : 1 ≤ r 0) {p : ℝ}
    (P : HeightPeak (smoothHeight m k) (r 0) p)
    (bound : ∀ l ∈ Ioo (-1) p, iteratedDeriv 2 (smoothHeight m k) l < 0 →
      gammaPowerSum 3 (l+1) - gammaPowerSum 3 ((m:ℝ)+k+1-l) ≤ rootPowerSum k 3 r l) :
    MirrorPairComparison m k (r 0) p := by
  apply mirrorPairComparison_of_third_deriv R hk P root
  intro l hl d hd _ concave t ht
  have li : l ∈ Ioo (-1) (r 0) := ⟨hl.1,hl.2.trans P.interior.2⟩
  apply (mirrorLogHeight_third_strictAnti R hk li ⟨hl.1.trans ht.1,ht.2.trans hd.2⟩ ht.1).trans_le
  rw [mirrorLogHeight_third R hk li]
  linarith [bound l hl concave]

/-- On (-1,0] remove the reciprocal-Gamma zero at -1. The remaining
log slope is at least 3/2: the Gamma contribution is at least log 8
and the roots cost at most 1/2. The inverse-square series bound then
makes the height curvature strictly positive, including at zero. -/
theorem smoothHeight_negative_left_curvature (dim : 14 ≤ m) (root : 2*(k:ℝ)+3 ≤ r 0)
    {t : ℝ} (ht : t ∈ Set.Ioc (-1) 0) : 0 < iteratedDeriv 2 (smoothHeight m k) t := by
  let a := t+1
  let z := a+1
  let b := (m:ℝ)+k+1-t
  let g := logGammaSlope b-logGammaSlope z-rootPowerSum k 1 r t
  have ha : 0 < a := by dsimp [a]; linarith [ht.1]
  have au : a ≤ 1 := by dsimp [a]; linarith [ht.2]
  have hz : 1 ≤ z := by dsimp [z]; linarith
  have zu : z ≤ 2 := by dsimp [z]; linarith
  have hb : 16 ≤ b := by
    have hm : (14:ℝ) ≤ m := by exact_mod_cast dim
    have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
    dsimp [b]; linarith [ht.2]
  have ti : t ∈ Ioo (-1) (r 0) := ⟨ht.1,ht.2.trans_lt (R.pos 0 hk)⟩
  have gap (i : ℕ) (hi : i ∈ range k) : 2*(k:ℝ)+3 ≤ r i-t := by
    rcases Nat.eq_zero_or_pos i with rfl | pos
    · linarith [ht.2]
    · linarith [ht.2,R.separated 0 i pos (mem_range.mp hi)]
  have A₁ : rootPowerSum k 1 r t ≤ 1/2 := by
    calc
      _ ≤ ∑ _i ∈ range k, (2*(k:ℝ)+3)⁻¹ :=
        sum_le_sum fun i hi => by simpa only [pow_one] using inv_anti₀ (by positivity) (gap i hi)
      _ ≤ _ := by simp only [sum_const,card_range,nsmul_eq_mul]; field_simp; linarith
  have A₂ : rootPowerSum k 2 r t ≤ 1/2 := by
    refine le_trans (b := rootPowerSum k 1 r t) (sum_le_sum fun i hi => ?_) A₁
    rw [pow_one]
    apply inv_anti₀ (pole_pos R ti hi)
    have ge := gap i hi
    nlinarith [sq_nonneg (r i-t-1), Nat.cast_nonneg (α := ℝ) k]
  have lb : 2 ≤ logGammaSlope b-logGammaSlope z := by
    have zp : 0 < z := by linarith
    have ratio : (8:ℝ) ≤ b/z := (le_div_iff₀ zp).mpr (by linarith)
    have logs := Real.log_le_log (by norm_num : 0 < (8:ℝ)) ratio
    rw [Real.log_div (by linarith) zp.ne', show (8:ℝ)=2^3 by norm_num, Real.log_pow] at logs
    have two := Real.le_log_one_add_of_nonneg (by norm_num : 0 ≤ (1:ℝ))
    norm_num at two
    have mono := logGammaSlope_sub_log_monotone (a := z) (b := b) zp
      (show 0 < b by linarith) (by linarith)
    norm_num at logs
    change logGammaSlope z-Real.log z ≤ logGammaSlope b-Real.log b at mono
    linarith only [logs,two,mono]
  have gp : 3/2 ≤ g := by dsimp [g]; linarith
  have upper {y : ℝ} (hy : 0 < y) {u : ℝ} (hu : y⁻¹ ≤ u) :
      gammaPowerSum 2 y ≤ u^2+u := by
    have h := gammaPowerSum_two_upper hy
    rw [← inv_pow] at h
    exact h.trans (add_le_add (pow_le_pow_left₀ (inv_pos.mpr hy).le hu _) hu)
  have Hz : gammaPowerSum 2 z ≤ 2 := by
    have hi : z⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr hz
    exact (upper (by linarith) hi).trans (by norm_num)
  have Hb : gammaPowerSum 2 b ≤ 1/2 := by
    have hi := inv_anti₀ (by norm_num : 0 < (16:ℝ)) hb
    exact (upper (by linarith) hi).trans (by norm_num)
  have first : deriv (mirrorLogHeight m k) t = g+a⁻¹ := by
    rw [mirrorLogHeight_deriv R hk ti]
    dsimp only [g,z,b,a]
    linarith only [logGammaSlope_add_one ha]
  have rise : g ≤ g*a⁻¹ := le_mul_of_one_le_right (by linarith) ((one_le_inv₀ ha).mpr au)
  rw [smoothHeight_second_from_log R hk ti,first,mirrorLogHeight_second R hk ti]
  apply mul_pos (smoothHeight_pos R hk ti.1 ti.2)
  change 0 < (g+a⁻¹)^2 + (-rootPowerSum k 2 r t - gammaPowerSum 2 a - gammaPowerSum 2 b)
  rw [gammaPowerSum_shift (by decide) ha, ← inv_pow]
  change gammaPowerSum 2 (a+1) ≤ 2 at Hz
  nlinarith only [Hz,Hb,A₂,rise,gp,sq_pos_of_pos (by linarith : 0 < g)]

end

/-- Negative concave left coordinates are excluded on rows of span at
least two, so the inverse-cube comparison is needed only at positive degrees. -/
theorem mirrorPairComparison_of_positive_pole_bound {m k : ℕ} {J : Set (Mono m)}
    (hJ : SquareStaircase J) (i : Fin m) (hk : 0 < k) (order : i.val+1+k=m)
    (span : cutoff J i.val+2 ≤ cutoff J (i.val+1)) {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    {p : ℝ} (P : HeightPeak (smoothHeight m k) (r 0) p)
    (test : ∀ l ∈ Ioo 0 p, iteratedDeriv 2 (smoothHeight m k) l < 0 →
      gammaPowerSum 3 (l+1)-gammaPowerSum 3 ((m:ℝ)+k+1-l) ≤ rootPowerSum k 3 r l) :
    MirrorPairComparison m k (r 0) p := by
  let j : Fin m := ⟨i.val+1,by omega⟩
  have peak := peak_lower_of_span hJ i order ((prefix_nonempty_iff_le_cutoff hJ j _).mpr span)
  have large : 2*(k:ℝ)+3 ≤ r 0 := le_trans (b := (cutoff J j.val:ℝ))
    (by exact_mod_cast (by dsimp [j]; omega : 2*k+3 ≤ cutoff J j.val)) (firstRoot_cutoff R hJ j order).1.le
  obtain ⟨seven,one,_,_⟩ := mirror_span_regimes hJ i j.isLt order span
  have dim : 14 ≤ m := by by_cases eq : k=1; exact one eq; omega
  apply mirrorPairComparison_of_left_pole_bound R hk (by linarith [Nat.cast_nonneg (α := ℝ) k]) P
  intro l hl concave
  by_cases pos : 0 < l
  · exact test l ⟨pos,hl.2⟩ concave
  · exact (concave.asymm (smoothHeight_negative_left_curvature R hk dim large ⟨hl.1,le_of_not_gt pos⟩)).elim

/-- The L1 input for uniform width is now a one-point inequality at
positive left degrees with negative height curvature. The L2 input is
the original rank comparison on the same row with its actual errors. -/
theorem squareMQWidth_of_left_pole_and_ranks
    (bounds : ∀ (n : ℕ) (J : Set (Mono (n+1))), 2 ≤ n+1 → SquareStaircase J →
      ∀ (i : Fin (n+1)) (k : ℕ) (hk : 0 < k), i.val+1+k=n+1 →
        cutoff J i.val+2 ≤ cutoff J (i.val+1) →
        ∀ {r : ℕ → ℝ} (R : MirrorRootSystem (n+1) k r) {p : ℝ}
          (P : HeightPeak (smoothHeight (n+1) k) (r 0) p),
          (∀ l ∈ Ioo 0 p, iteratedDeriv 2 (smoothHeight (n+1) k) l < 0 →
            gammaPowerSum 3 (l+1) - gammaPowerSum 3 (((n+1:ℕ):ℝ)+k+1-l) ≤ rootPowerSum k 3 r l) ∧
          ExceptionalRanks J i (mirrorRowError J i (mirrorDisplacement R hk P))) : SquareMQWidth := by
  apply squareMQWidth_of_pair_comparisons
  intro n J hn hJ i k hk order span r R p P
  obtain ⟨test,ranks⟩ := bounds n J hn hJ i k hk order span R P
  exact ⟨mirrorPairComparison_of_positive_pole_bound hJ i hk order span R P test,ranks⟩

end F4Support.SquareMQ
