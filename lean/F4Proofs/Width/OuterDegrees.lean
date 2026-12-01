import F4Proofs.Staircase.LastBound

namespace F4Support.SquareMQ
open Finset

/-- Bound one term of (1+2)^(m+r), using 3^5 ≤ 4^4 for
    each group of four variables. -/
private theorem choose_quarter {m r : ℕ} (hr : 4*r ≤ m) :
    (m+r).choose r ≤ 2^m := by
  have term : 2^m * (m+r).choose r ≤ 3^(m+r) := by
    have sum := add_pow (1:ℕ) 2 (m+r)
    have le := single_le_sum (f := fun i => 1^i * 2^(m+r-i) * (m+r).choose i)
      (fun i _ => Nat.zero_le _) (mem_range.mpr (show r < m+r+1 by omega))
    simpa using le.trans_eq sum.symm
  have growth : (3:ℕ)^(m+r) ≤ 4^m := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [show 4*r+s+r = 5*r+s by omega, pow_add, pow_add, pow_mul, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 3^5 ≤ 4^4) r)
      (Nat.pow_le_pow_left (by decide : 3 ≤ 4) s)
  have bound := term.trans growth
  rw [show (4:ℕ) = 2*2 by decide, mul_pow] at bound
  exact Nat.le_of_mul_le_mul_left bound (by positivity)

/-- Uniform in the dimension. At either end of the degree range the
    common power alone gives at most 2^m reachable monomials. -/
theorem width_outer_degrees {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hm : 2 ≤ m) (d : ℕ) (band : 4*d ≤ m ∨ 3*m+16 ≤ 4*d) :
    (reachableSlice J d).card ≤ 2^m := by
  obtain _ | n := m
  · omega
  let r := d-(2*(d-2)-(n+1))
  have hr : 4*r ≤ n+1 := by dsimp [r]; omega
  have last := width_last_bound hJ d
  change _ ≤ (n+1+r-1).choose r at last
  exact last.trans ((Nat.choose_le_choose r (Nat.sub_le _ 1)).trans (choose_quarter hr))

end F4Support.SquareMQ
