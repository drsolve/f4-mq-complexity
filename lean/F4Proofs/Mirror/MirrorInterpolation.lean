import F4Proofs.Hilbert.PositiveSegment
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

namespace F4Support.SquareMQ
open Polynomial

/-- The polynomial 2^k P_k(t) of Section 2, in the normalization that
clears the Gamma factors. The order difference constructs it over ℝ. -/
noncomputable def krawtchoukFactor (m : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | k+1 =>
    (C ((m:ℝ)+k+1) - X) * krawtchoukFactor m k -
      X * (krawtchoukFactor m k).comp (X-1)

/-- The reciprocal Gamma factors extend the interpolation through zeros
of either reciprocal, including the predecessor of degree zero. -/
noncomputable def smoothHeight (m k : ℕ) (t : ℝ) : ℝ :=
  m.factorial * (krawtchoukFactor m k).eval t *
    (Real.Gamma (t+1))⁻¹ * (Real.Gamma ((m:ℝ)+k+1-t))⁻¹

theorem inv_gamma_step (x : ℝ) : (Real.Gamma x)⁻¹ = x * (Real.Gamma (x+1))⁻¹ := by
  by_cases h : x=0
  · simp [h]
  · rw [Real.Gamma_add_one h, mul_inv, mul_inv_cancel_left₀ h]

theorem smoothHeight_order_difference (m k : ℕ) (t : ℝ) :
    smoothHeight m (k+1) t = smoothHeight m k t - smoothHeight m k (t-1) := by
  simp only [smoothHeight, krawtchoukFactor, eval_sub, eval_mul, eval_C, eval_X, eval_comp,
    eval_one, Nat.cast_succ]
  rw [show t-1+1=t by ring, inv_gamma_step t, inv_gamma_step ((m:ℝ)+k+1-t)]
  rw [show (m:ℝ)+k+1-(t-1)=m+k+1-t+1 by ring,
      show (m:ℝ)+(k+1)+1-t=m+k+1-t+1 by ring]
  ring

private theorem smoothHeight_base (m t : ℕ) : smoothHeight m 0 t = m.choose t := by
  simp only [smoothHeight,krawtchoukFactor,eval_one,mul_one,Nat.cast_zero,add_zero,
    Real.Gamma_nat_eq_factorial]
  by_cases ht : t ≤ m
  · rw [show (m:ℝ)+1-t = (m-t:ℕ)+1 by rw [Nat.cast_sub ht]; ring,
      Real.Gamma_nat_eq_factorial]
    have eq := Nat.choose_mul_factorial_mul_factorial ht
    have realEq : (m.choose t : ℝ)*t.factorial*(m-t).factorial=m.factorial := by exact_mod_cast eq
    field_simp
    linarith
  · let r := t-(m+1)
    have diff : (m:ℝ)+1-t= -(r:ℝ) := by dsimp [r]; rw [Nat.cast_sub (by omega)]; push_cast; ring
    simp [diff,Real.Gamma_neg_nat_eq_zero,Nat.choose_eq_zero_of_lt (by omega : m<t)]

/-- Exact agreement at every nonnegative integer degree, including the
signed coefficients past the first nonpositive one. -/
theorem smoothHeight_nat (m k t : ℕ) : smoothHeight m k t = signedCoeff m k t := by
  induction k generalizing t with
  | zero => simpa [signedCoeff] using smoothHeight_base m t
  | succ k ih =>
    rw [smoothHeight_order_difference,ih]
    cases t with
    | zero => simp [smoothHeight,signed_zero]
    | succ t =>
      rw [show ((t+1:ℕ):ℝ)-1=t by push_cast; ring,ih,signedCoeff,Int.cast_sub]

theorem smoothHeight_prefix {m j k d : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (order : j+k=m) (alive : (prefixSlice J j d).Nonempty) :
    smoothHeight m k d = (prefixSlice J j d).card := by
  rw [smoothHeight_nat,signed_of_nonempty hJ order alive,Int.cast_natCast]

end F4Support.SquareMQ
