import F4Proofs.Width.LargeWidth
import F4Proofs.Ranks.LowerBound
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace F4Support.SquareMQ

open Finset Filter
open scoped Topology

/-- The peak in the exponential-rate statement includes the input round. -/
noncomputable def peakCard {m : ℕ} (J : Set (Mono m)) : ℕ :=
  (Icc 2 (m+2)).sup fun d => (reachableSlice J d).card

/-- A central coefficient on four fewer variables fits in the reflected
degree by binomial symmetry. Summing that smaller binomial row loses at
most a linear factor, which suffices for the exponential rate. -/
private theorem peak_lower_poly {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hm : 32 ≤ m) : 2^m ≤ m^3 * peakCard J := by
  obtain _ | n := m
  · omega
  let m := n+1
  let p := m/2
  let a := m%2
  let d := p+a+2
  have eq : 2*p+a=n+1 := by dsimp [p,a,m]; omega
  have lower := lower_count hJ (by dsimp [p,m]; omega : 0<p) eq
  have slice : (reachableSlice J d).card ≤ peakCard J :=
    le_sup (f := fun d => (reachableSlice J d).card) (mem_Icc.mpr (by dsimp [d,p,a,m]; omega))
  have bound : m.choose d ≤ peakCard J+1 := by
    change m.choose d-1 ≤ (reachableSlice J d).card at lower
    omega
  have center : (m-4)/2=m-d := by dsimp [d,p,a,m]; omega
  have small : (m-4).choose ((m-4)/2) ≤ m.choose d := by
    rw [center,← Nat.choose_symm (by dsimp [d,p,a,m]; omega : d ≤ m)]
    exact Nat.choose_le_choose _ (Nat.sub_le m 4)
  have poly : 2^(m-4) ≤ (m-4+1)*(peakCard J+1) := by
    rw [← Nat.sum_range_choose]
    calc
      _ ≤ ∑ _ ∈ range (m-4+1), (peakCard J+1) := sum_le_sum fun i _ =>
        ((Nat.choose_le_middle i (m-4)).trans small).trans bound
      _ = _ := by simp
  have positive : 0 < peakCard J := by
    have q := le_sup (f := fun d => (reachableSlice J d).card) (mem_Icc.mpr (by omega : 2 ≤ 2 ∧ 2 ≤ n+1+2))
    change (reachableSlice J 2).card ≤ peakCard J at q
    rw [reachable_quadrics,card_degSlice] at q
    exact (Nat.choose_pos (by omega)).trans_le q
  change 2^m ≤ m^3 * _
  calc
    2^m = 16 * 2^(m-4) := by
      conv_lhs => rw [show m=4+(m-4) by dsimp [m]; omega, pow_add]
      rfl
    _ ≤ 16 * ((m-4+1)*(peakCard J+1)) := Nat.mul_le_mul_left _ poly
    _ ≤ 16 * (m*(2*peakCard J)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (by dsimp [m]; omega) (by omega))
    _ = (32*m)*peakCard J := by ring
    _ ≤ m^3*peakCard J := by
      apply Nat.mul_le_mul_right
      have hm' : 32 ≤ m := hm
      calc
        32*m ≤ m*m := Nat.mul_le_mul_right _ hm'
        _ ≤ m^3 := by rw [pow_succ,pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)

private theorem peak_upper_poly {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hm : 5000 ≤ m) : peakCard J ≤ m^3 * 2^m := by
  unfold peakCard
  apply Finset.sup_le
  intro d _
  apply (width_large hm hJ d).le.trans
  apply Nat.mul_le_mul_right
  rw [Nat.choose_two_right,Nat.add_sub_cancel]
  calc
    _ ≤ (m+1)*m := Nat.div_le_self _ _
    _ ≤ m^2*m := Nat.mul_le_mul_right _ (by nlinarith [show 2 ≤ m by omega])
    _ = _ := (pow_succ ..).symm

/-- The normalized binary logarithm of the peak tends to one for every
family satisfying the square staircase hypotheses eventually from 5000. -/
theorem peakReachability_rate (J : (m : ℕ) → Set (Mono m))
    (hJ : ∀ m, 5000 ≤ m → SquareStaircase (J m)) :
    Tendsto (fun m : ℕ => Real.logb 2 (peakCard (J m)) / m) atTop (𝓝 1) := by
  have tiny : Tendsto (fun m : ℕ => 3 * Real.logb 2 m / m) atTop (𝓝 0) := by
    have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have c := (h.const_mul 3).div_const (Real.log 2)
    simpa [Function.comp_def,Real.logb,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using c
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun m : ℕ => 1-3*Real.logb 2 m/m) (h := fun m : ℕ => 1+3*Real.logb 2 m/m)
    (by simpa using tendsto_const_nhds.sub tiny) (by simpa using tendsto_const_nhds.add tiny)
  all_goals
    filter_upwards [eventually_ge_atTop 5000] with m hm
    have pm : (0:ℝ)<m := by exact_mod_cast (by omega : 0<m)
    have lo : (2:ℝ)^m ≤ (m:ℝ)^3 * peakCard (J m) := by exact_mod_cast peak_lower_poly (hJ m hm) (by omega)
    have hi : (peakCard (J m):ℝ) ≤ (m:ℝ)^3 * 2^m := by exact_mod_cast peak_upper_poly (hJ m hm) hm
    have pp : (0:ℝ)<peakCard (J m) := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg pm.le 3) h, pow_pos (by norm_num : (0:ℝ)<2) m]
    have low := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) lo
    have high := Real.logb_le_logb_of_le (b := 2) (by norm_num) pp hi
    rw [Real.logb_mul (by positivity) pp.ne',Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] at low
    rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] at high
    norm_num1 at low high
    field_simp [pm.ne']
    linarith only [low,high]

end F4Support.SquareMQ
