import Std.Tactic

namespace F4Support.SquareMQ

/-- The weights are the integer drops s_w-1 in the prefix thresholds. -/
def suffixWeight (weight : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => suffixWeight weight x n + weight (x + n + 1)

private theorem distance_le_weight {w : Nat → Nat} {x n : Nat}
    (hpos : ∀ i, x < i → i ≤ x + n → 1 ≤ w i) :
    n ≤ suffixWeight w x n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h := ih (fun i hi he => hpos i hi (by omega))
    have ht := hpos (x + n + 1) (by omega) (by omega)
    simp only [suffixWeight]
    omega

private theorem distance_lt_weight {w : Nat → Nat} {x n i : Nat}
    (hpos : ∀ a, x < a → a ≤ x + n → 1 ≤ w a)
    (hi : x < i) (hin : i ≤ x + n) (heavy : 2 ≤ w i) :
    n < suffixWeight w x n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hp : ∀ a, x < a → a ≤ x + n → 1 ≤ w a :=
      fun a ha hb => hpos a ha (by omega)
    have ht := hpos (x + n + 1) (by omega) (by omega)
    simp only [suffixWeight]
    by_cases h : i ≤ x + n
    · have := ih hp h
      omega
    · have he : i = x + n + 1 := by omega
      have := distance_le_weight hp
      rw [he] at heavy
      omega

/-- Exhaustion of the two distances in Step 2.6. The heavy step in the
    witness interval also rules out three unit weights on the y interval. -/
theorem exceptional_distances {w : Nat → Nat} {A y z i : Nat}
    (hy : y < A) (hz : z < A) (hne : y ≠ z)
    (pos : ∀ a, min y z < a → a ≤ A → 1 ≤ w a)
    (byBound : suffixWeight w y (A - y) ≤ 3)
    (bzBound : suffixWeight w z (A - z) ≤ 3)
    (zi : z < i) (ia : i ≤ A) (heavy : 2 ≤ w i) :
    (A - z = 2 ∧ A - y = 1) ∨ (A - y = 2 ∧ A - z = 1) := by
  have pz : ∀ a, z < a → a ≤ z + (A - z) → 1 ≤ w a :=
    fun a ha hb => pos a (by omega) (by omega)
  have py : ∀ a, y < a → a ≤ y + (A - y) → 1 ≤ w a :=
    fun a ha hb => pos a (by omega) (by omega)
  have dz := distance_lt_weight pz zi (show i ≤ z + (A - z) by omega) heavy
  have dy := distance_le_weight py
  by_cases yi : y < i
  · have dy' := distance_lt_weight py yi (show i ≤ y + (A - y) by omega) heavy
    omega
  · omega

end F4Support.SquareMQ
