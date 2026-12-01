import F4Proofs.Mirror.CurvatureZero
import F4Proofs.Hilbert.CutoffLocation

namespace F4Support.SquareMQ
open Finset Set

/-- Since the mean root is (m+k)/2, the inverse cubic moment times
the cube of the mean gap is at least the number of roots. -/
theorem rootPowerSum_mean_gap {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (hk : 0 < k) {t : ℝ} (ht : t ∈ Ioo 0 (r 0)) :
    (k:ℝ) ≤ (((m:ℝ)+k)/2-t)^3 * rootPowerSum k 3 r t := by
  let s := ((m:ℝ)+k)/2-t
  let A := rootPowerSum k 1 r t
  have gap (i : ℕ) (hi : i ∈ range k) : 0 < r i-t := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact sub_pos.mpr ht.2
    · linarith [ht.2,R.separated 0 i h (mem_range.mp hi)]
  have total : ∑ i ∈ range k, (r i-t) = k*s := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mirrorRoots_sum R]
    dsimp only [s]; ring
  have total_pos := sum_pos gap (nonempty_range_iff.mpr hk.ne')
  rw [total] at total_pos
  have pk : (0:ℝ) < k := by exact_mod_cast hk
  have ps : 0 < s := pos_of_mul_pos_right total_pos pk.le
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (range k) (r := fun _ => (1:ℝ))
    (f := fun i => r i-t) (g := fun i => (r i-t)⁻¹) (fun i hi => (gap i hi).le)
    (fun i hi => (inv_pos.mpr (gap i hi)).le)
    (fun i hi => by rw [mul_inv_cancel₀ (gap i hi).ne']; norm_num)
  rw [total] at h
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at h
  have hA : (k:ℝ)^2 ≤ ((k:ℝ)*s)*A := by simpa [A,rootPowerSum] using h
  have lower : (k:ℝ) ≤ s*A := (mul_le_mul_iff_right₀ pk).mp (by linarith only [hA])
  have upper := (rootPowerSum_cube_bounds R hk ht).1
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos pk)).mp
  change (k:ℝ)^2*k ≤ (k:ℝ)^2*(s^3*rootPowerSum k 3 r t)
  calc
    _ = (k:ℝ)^3 := by ring
    _ ≤ (s*A)^3 := pow_le_pow_left₀ pk.le lower 3
    _ = s^3*A^3 := mul_pow ..
    _ ≤ s^3*(k^2*rootPowerSum k 3 r t) := mul_le_mul_of_nonneg_left upper (pow_nonneg ps.le _)
    _ = _ := by ring

/-- The recurrence before the cutoff and positivity through 2k+3
give a uniform upper bound of 7/11 on the largest reflected root
divided by c'. This suffices in all three regimes for the 89/100 test. -/
theorem firstRoot_reflected_bound {m k : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) (hi : i.val+1 < m) (order : i.val+1+k=m)
    (span : cutoff J i.val+2 ≤ cutoff J (i.val+1))
    {r : ℕ → ℝ} (R : MirrorRootSystem m k r) :
    ((m:ℝ)+k-2*r 0)/((m:ℝ)+k+1) ≤ 7/11 := by
  let j : Fin m := ⟨i.val+1,hi⟩
  have alive := (prefix_nonempty_iff_le_cutoff hJ j _).mpr span
  have peak := peak_lower_of_span hJ i order alive
  have growth := cutoff_growth_bound hJ j order
  have root := (firstRoot_cutoff R hJ j order).1
  have lo : 2*k+3 ≤ cutoff J j.val := by dsimp [j]; omega
  have lo' : 2*(k:ℝ)+3 ≤ cutoff J j.val := by exact_mod_cast lo
  have gr : 2*(m:ℝ) < 5*cutoff J j.val+10*(k:ℝ)+13 := by exact_mod_cast growth
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [lo',gr,root]

/-- The possible positive zero lies in the normalized range used by
the rational brackets. The small-g constraint comes from the mean
gap. For the upper endpoint, compare the lower Gamma bound with the
largest reciprocal root term, using only the discrete cutoff bound. -/
theorem curvature_zero_location {m k : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) (hi : i.val+1 < m) (order : i.val+1+k=m)
    (span : cutoff J i.val+2 ≤ cutoff J (i.val+1))
    {r : ℕ → ℝ} (R : MirrorRootSystem m k r) {t : ℝ} (ht : t ∈ Ioo 0 (r 0))
    (zero : iteratedDeriv 3 (mirrorLogHeight m k) t = 0) :
    let u := 2/((m:ℝ)+k+1)
    let g := (((m:ℝ)+k)/2-t)*u
    0 < g ∧ g < 89/100 ∧ k*u ≤ 2*g^4/(1-g^2)^2 := by
  let s := ((m:ℝ)+k)/2-t
  let u := 2/((m:ℝ)+k+1)
  let g := s*u
  let w := 1+u/2
  have hk : 0 < k := by omega
  have pu : 0 < u := by dsimp [u]; positivity
  obtain ⟨pg,one,cubelo,cubehi⟩ := curvature_zero_cube_sum R hk ht zero
  change 0 < g at pg
  change g < 1 at one
  change 2*w*g*u^2/(w^2-g^2)^2 ≤ rootPowerSum k 3 r t at cubelo
  change rootPowerSum k 3 r t ≤ 2*g*u^2/(1-g^2)^2 at cubehi
  have ps := pos_of_mul_pos_left pg pu.le
  have small : (k:ℝ)*u ≤ 2*g^4/(1-g^2)^2 := by
    calc
      _ ≤ (s^3*rootPowerSum k 3 r t)*u := mul_le_mul_of_nonneg_right (rootPowerSum_mean_gap R hk ht) pu.le
      _ ≤ (s^3*(2*g*u^2/(1-g^2)^2))*u := by gcongr
      _ = _ := by dsimp only [g]; ring
  refine ⟨pg,?_,small⟩
  by_contra! high
  change 89/100 ≤ g at high
  obtain ⟨_,orderOne,orderTwo,orderMany⟩ := mirror_order_parameters hJ i hi order span hk le_rfl
  have pars : u ≤ 1/8 ∧ (k:ℝ)*u ≤ 1/4 := by
    rcases lt_trichotomy k 2 with h | h | h
    · obtain ⟨h₁,h₂⟩ := orderOne (by omega)
      change u ≤ 1/8 at h₁; change (k:ℝ)*u ≤ 1/8 at h₂
      exact ⟨h₁,by linarith⟩
    · obtain ⟨h₁,h₂⟩ := orderTwo h
      change u ≤ 1/11 at h₁; change (k:ℝ)*u ≤ 2/11 at h₂
      exact ⟨by linarith,by linarith⟩
    · obtain ⟨h₁,h₂⟩ := orderMany h
      change u ≤ 1/14 at h₁
      exact ⟨by linarith,h₂⟩
  let b : ℝ := 89/100-7/11
  have pb : 0 < b := by norm_num [b]
  have α := firstRoot_reflected_bound hJ i hi order span R
  have central : (((m:ℝ)+k)/2-r 0)*u ≤ 7/11 := by
    convert α using 1; dsimp [u]; ring
  have gap (j : ℕ) (hj : j ∈ range k) : b ≤ (r j-t)*u := by
    have le : r 0 ≤ r j := by
      rcases Nat.eq_zero_or_pos j with rfl | pos
      · exact le_rfl
      · linarith [R.separated 0 j pos (mem_range.mp hj)]
    dsimp [b,g,s] at *
    linarith only [central,high,mul_le_mul_of_nonneg_right le pu.le]
  have term (j : ℕ) (hj : j ∈ range k) : ((r j-t)^3)⁻¹ ≤ u^3/b^3 := by
    have lower := pow_le_pow_left₀ pb.le (gap j hj) 3
    rw [mul_pow] at lower
    have gp := pos_of_mul_pos_left (pb.trans_le (gap j hj)) pu.le
    field_simp [gp,pb]
    linarith only [lower]
  have sum := sum_le_sum term
  change rootPowerSum k 3 r t ≤ ∑ _j ∈ range k, u^3/b^3 at sum
  simp only [sum_const,card_range,nsmul_eq_mul] at sum
  let v : ℝ := (17/16)^2-(89/100)^2
  have pw : 1 ≤ w := by dsimp [w]; linarith
  have den : 0 < w^2-g^2 := by nlinarith [sq_lt_sq' (by linarith : -w < g) (one.trans_le pw)]
  have du : w^2-g^2 ≤ v := by
    have wu : w ≤ 17/16 := by dsimp [w]; linarith [pars.1]
    exact sub_le_sub (pow_le_pow_left₀ (by linarith) wu 2) (pow_le_pow_left₀ (by norm_num) high 2)
  have combo := cubelo.trans sum
  have bound : 2*w*g*b^3 ≤ (k*u)*(w^2-g^2)^2 := by
    field_simp [den.ne',pb.ne',pu.ne'] at combo
    linarith only [combo]
  have low : 2*(89/100:ℝ)*b^3 ≤ 2*w*g*b^3 := by
    exact mul_le_mul_of_nonneg_right (by linarith only [high,le_mul_of_one_le_left pg.le pw]) (pow_nonneg pb.le 3)
  have top := (mul_le_mul pars.2 (pow_le_pow_left₀ den.le du 2) (sq_nonneg _) (by norm_num)).trans'
    (low.trans bound)
  norm_num [b,v] at top

end F4Support.SquareMQ
