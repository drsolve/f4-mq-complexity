import F4Proofs.Hilbert.Span
import F4Proofs.Closure.Chords

namespace F4Support.SquareMQ
open Mono Finset
open scoped Classical

/-- Theorem 5, the two applications of (2.1). Here u and w are reciprocal
    adjacent ratios, x and v are forward ratios, N=m+k and j=m-k. -/
theorem coupled_ratio_step {N j d p u v w x : ℝ}
    (left : (d+1)*x+(N+1-d)*u = j)
    (right : (p+1)*v+(N+1-p)*w = j)
    (hu : v ≤ u) (hb : j ≤ (N+2)*v) (hc : d+p ≤ N)
    (hd : 0 ≤ d) (hp : 0 ≤ p) : x ≤ w := by
  have hd' : 0 < d+1 := by linarith
  have hp' : 0 < N+1-p := by linarith
  have same : (d+1)*(N+1-p)*(w-x) =
      ((N+2)*v-j)*(N-d-p) + (N+1-p)*(N+1-d)*(u-v) := by
    linear_combination (d+1)*right - (N+1-p)*left
  have a := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ N-d-p by linarith)
  have b := mul_nonneg (mul_nonneg hp'.le (show 0 ≤ N+1-d by linarith)) (sub_nonneg.mpr hu)
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (mul_pos hd' hp')).mp (same ▸ add_nonneg a b))

/-- Recurrence (2.1) for the ratios of actual, positive Hilbert slices. -/
theorem hilbert_ratio_recurrence {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    {j k t : ℕ} (order : j+k=m) (hp : (prefixSlice J j (t+2)).Nonempty) :
    let h := fun d => ((prefixSlice J j d).card:ℝ)
    ((t:ℝ)+2)*(h (t+2)/h (t+1)) + ((m:ℝ)+k-t)*(h t/h (t+1)) = (m:ℝ)-k := by
  dsimp only
  have h1 := prefix_nonempty_down hJ hp (show t+1 ≤ t+2 by omega)
  have h0 := prefix_nonempty_down hJ h1 (Nat.le_succ t)
  have recurrence := signed_recurrence m k t
  rw [signed_of_nonempty hJ order hp, signed_of_nonempty hJ order h0, signed_of_nonempty hJ order h1] at recurrence
  have eq := congrArg (fun n : ℤ => (n:ℝ)) recurrence
  push_cast at eq
  have ne : ((prefixSlice J j (t+1)).card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h1).ne'
  field_simp [ne]
  linarith

/-- T2.3, the backward update on its positive-denominator branch. -/
theorem backward_ratio_upper {a b c r upper : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hu : r ≤ upper) (hden : 0 < b-c*upper) :
    a/(b-c*r) ≤ a/(b-c*upper) := by
  apply div_le_div_of_nonneg_left ha hden
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hu hc) b

/-- C3, the peak-indexed lower iteration. After s updates the coefficient
    reached is n+s. The recurrence itself is needed only for positive
    preceding ratios. -/
theorem peak_ratio_iteration {R X a l : ℕ → ℝ} {aMax lMax : ℝ} (s : ℕ)
    (start : X 0 ≤ R 0) (positive : ∀ i, i < s → 0 < X i)
    (unit : ∀ i, i < s → X i ≤ 1) (up : ∀ i, i < s → a i ≤ aMax)
    (nonneg : ∀ i, i < s → 0 ≤ l i) (upL : ∀ i, i < s → l i ≤ lMax)
    (recurrence : ∀ i, i < s → 0 < R i → R (i+1) = 1-a i+l i*(1-1/R i))
    (outward : ∀ i, i < s → X (i+1) ≤ 1-aMax+lMax*(1-1/X i)) :
    X s ≤ R s := by
  induction s with
  | zero => exact start
  | succ s ih =>
    have sub (i : ℕ) (h : i < s) : i < s+1 := by omega
    have cmp := ih (fun i hi => positive i (sub i hi)) (fun i hi => unit i (sub i hi))
      (fun i hi => up i (sub i hi)) (fun i hi => nonneg i (sub i hi))
      (fun i hi => upL i (sub i hi)) (fun i hi => recurrence i (sub i hi))
      (fun i hi => outward i (sub i hi))
    have lt := Nat.lt_succ_self s
    rw [recurrence s lt ((positive s lt).trans_le cmp)]
    exact (outward s lt).trans (ratio_update_lower (up s lt) (nonneg s lt)
      (upL s lt) (positive s lt) (unit s lt) cmp)

end F4Support.SquareMQ
