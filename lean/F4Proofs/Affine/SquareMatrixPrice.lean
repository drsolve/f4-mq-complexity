import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

namespace F4Support.AffineReturns.SquareReplay

open Finset

/-- Unit-price matrix model. Reducer entries, target entries and coefficient
updates are counted separately. An empty batch incurs no assembly charge. -/
noncomputable def matrixPrice (ω : ℝ) (C B V z k reducers targets updates : ℕ) : ℝ :=
  if k = 0 then 0 else
    (V : ℝ) * k * (max 1 (min k (min V z)) : ℕ) ^ (ω-2) +
      min (if B = 0 then 0 else (C : ℝ) * B * k / (min B k : ℕ) ^ (3-ω))
        (reducers + targets + 2*updates : ℕ)

theorem matrixPrice_nonneg (ω : ℝ) (C B V z k W T U : ℕ) : 0 ≤ matrixPrice ω C B V z k W T U := by
  unfold matrixPrice
  split_ifs <;> positivity

private theorem triangular_eq (ω : ℝ) (hi : ω ≤ 3) (C B k : ℕ)
    (bpos : B ≠ 0) (kpos : k ≠ 0) :
    (C : ℝ) * B * k / (min B k : ℕ) ^ (3-ω) =
      C * max ((B : ℝ) * (k : ℝ) ^ (ω-2)) ((k : ℝ) * (B : ℝ) ^ (ω-2)) := by
  have bp : 0 < (B : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero bpos
  have kp : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero kpos
  have power (x : ℝ) (pos : 0 < x) : x ^ (ω-2) = x / x ^ (3-ω) := by
    rw [show ω-2 = 1-(3-ω) by ring, Real.rpow_sub pos, Real.rpow_one]
  rw [power _ bp, power _ kp]
  have dp := Real.rpow_pos_of_pos bp (3-ω)
  have ep := Real.rpow_pos_of_pos kp (3-ω)
  by_cases h : B ≤ k
  · have den := Real.rpow_le_rpow bp.le (Nat.cast_le.mpr h : (B : ℝ) ≤ k) (sub_nonneg.mpr hi)
    have cmp : (B : ℝ) * (k / (k : ℝ) ^ (3-ω)) ≤ k * (B / (B : ℝ) ^ (3-ω)) := by
      rw [← mul_div_assoc, ← mul_div_assoc, mul_comm (k : ℝ) B]
      exact div_le_div_of_nonneg_left (by positivity) dp den
    rw [min_eq_left h,max_eq_right cmp]; ring
  · have h' := Nat.le_of_not_ge h
    have den := Real.rpow_le_rpow kp.le (Nat.cast_le.mpr h' : (k : ℝ) ≤ B) (sub_nonneg.mpr hi)
    have cmp : (k : ℝ) * (B / (B : ℝ) ^ (3-ω)) ≤ B * (k / (k : ℝ) ^ (3-ω)) := by
      rw [← mul_div_assoc, ← mul_div_assoc, mul_comm (k : ℝ) B]
      exact div_le_div_of_nonneg_left (by positivity) ep den
    rw [min_eq_right h',max_eq_left cmp]; ring

/-- Simultaneous substitution of the width, reducer, residual, rank, row,
assembly and update budgets. This also covers vanishing Schur ranks. -/
theorem matrixPrice_mono {ω : ℝ} (lo : 2 ≤ ω) (hi : ω ≤ 3)
    {C B V z k W T U C' B' V' z' k' W' T' U' : ℕ}
    (hc : C ≤ C') (hb : B ≤ B') (hv : V ≤ V') (hz : z ≤ z') (hk : k ≤ k')
    (hw : W ≤ W') (ht : T ≤ T') (hu : U ≤ U') :
    matrixPrice ω C B V z k W T U ≤ matrixPrice ω C' B' V' z' k' W' T' U' := by
  have residual : (V : ℝ) * k * (max 1 (min k (min V z)) : ℕ) ^ (ω-2) ≤
      (V' : ℝ) * k' * (max 1 (min k' (min V' z')) : ℕ) ^ (ω-2) := by
    apply mul_le_mul_of_nonneg
    · exact_mod_cast Nat.mul_le_mul hv hk
    · exact Real.rpow_le_rpow (by positivity)
        (Nat.cast_le.mpr (max_le_max_left 1 (min_le_min hk (min_le_min hv hz)))) (sub_nonneg.mpr lo)
    all_goals positivity
  unfold matrixPrice
  by_cases empty : k = 0
  · rw [if_pos empty]
    split_ifs <;> positivity
  have used : k' ≠ 0 := by omega
  rw [if_neg empty, if_neg used]
  apply add_le_add residual (min_le_min _ (Nat.cast_le.mpr (by omega)))
  by_cases none : B = 0
  · rw [if_pos none]; split_ifs <;> positivity
  have someB : B' ≠ 0 := by omega
  rw [if_neg none, if_neg someB, triangular_eq ω hi _ _ _ none empty,
    triangular_eq ω hi _ _ _ someB used]
  have powK := Real.rpow_le_rpow (by positivity : 0 ≤ (k : ℝ)) (Nat.cast_le.mpr hk) (sub_nonneg.mpr lo)
  have powB := Real.rpow_le_rpow (by positivity : 0 ≤ (B : ℝ)) (Nat.cast_le.mpr hb) (sub_nonneg.mpr lo)
  gcongr

/-- Input elimination in each stage, followed by exactly one price for
each degree from 3 through m+2. -/
noncomputable def squareTotal (ω : ℝ) (m : ℕ) (learn replay : ℕ → ℝ) :=
  ((m+1).choose 2 : ℝ) * (m : ℝ) ^ (ω-1) + ∑ j ∈ range m, learn (j+3) +
  ((m+2).choose 2 : ℝ) * (m : ℝ) ^ (ω-1) + ∑ j ∈ range m, replay (j+3)

theorem squareTotal_mono (ω : ℝ) (m : ℕ) {learn replay learnBound replayBound : ℕ → ℝ}
    (learning : ∀ d, 3 ≤ d → d ≤ m+2 → learn d ≤ learnBound d)
    (replaying : ∀ d, 3 ≤ d → d ≤ m+2 → replay d ≤ replayBound d) :
    squareTotal ω m learn replay ≤ squareTotal ω m learnBound replayBound := by
  unfold squareTotal
  have cost (j : ℕ) (hj : j ∈ range m) : j+3 ≤ m+2 := by
    have := mem_range.mp hj
    omega
  exact add_le_add (add_le_add (add_le_add le_rfl (sum_le_sum fun j hj =>
    learning (j+3) (by omega) (cost j hj))) le_rfl) (sum_le_sum fun j hj =>
    replaying (j+3) (by omega) (cost j hj))

end F4Support.AffineReturns.SquareReplay
