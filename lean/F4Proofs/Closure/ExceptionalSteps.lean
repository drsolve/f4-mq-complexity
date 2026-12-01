import F4Proofs.Closure.Chords

namespace F4Support.SquareMQ

/-- Step 2.6, including the order of both steps. A unit weight represents
    a threshold increment of two. Such a step lowers the rounding error. -/
theorem exceptional_step_orders {w : ℕ → ℕ} {κ : ℕ → ℝ} {A y z i : ℕ}
    (hy : y < A) (hz : z < A) (hne : y ≠ z)
    (pos : ∀ a, min y z < a → a ≤ A → 1 ≤ w a)
    (byBound : suffixWeight w y (A-y) ≤ 3) (bzBound : suffixWeight w z (A-z) ≤ 3)
    (zi : z < i) (ia : i ≤ A) (heavy : 2 ≤ w i)
    (unit : ∀ x, w (x+1) = 1 → κ (x+1) < κ x)
    (za : κ z < κ A) (ay : κ A < κ y) :
    (A = z+2 ∧ y = z+1 ∧ w y = 2 ∧ w A = 1 ∧ 3-suffixWeight w z (A-z) = 0) ∨
    (A = y+2 ∧ z = y+1 ∧ w z = 1 ∧ w A = 2 ∧ 3-suffixWeight w z (A-z) = 1) := by
  rcases exceptional_distances hy hz hne pos byBound bzBound zi ia heavy with h | h
  · left
    have ya : y = z+1 := by omega
    have aa : A = z+2 := by omega
    subst y; subst A
    have p₁ := pos (z+1) (by omega) (by omega)
    have p₂ := pos (z+2) (by omega) (by omega)
    have neq : w (z+1) ≠ 1 := by
      intro h₁; exact (not_lt_of_ge (za.trans ay).le) (unit z h₁)
    simp [suffixWeight, Nat.add_assoc] at bzBound ⊢
    omega
  · right
    have zz : z = y+1 := by omega
    have aa : A = y+2 := by omega
    subst z; subst A
    have p₁ := pos (y+1) (by omega) (by omega)
    have p₂ := pos (y+2) (by omega) (by omega)
    have neq : w (y+2) ≠ 1 := fun h₂ => (not_lt_of_ge za.le) (unit (y+1) h₂)
    simp [suffixWeight, Nat.add_assoc, show y+2-(y+1)=1 by omega] at byBound ⊢
    omega

/-- In Config I the smooth increment over the step of size three is
    strictly smaller than the next smooth increment, over the step of size two. -/
theorem config_one_gap {kz ky kA c₁ c₂ : ℝ} (ord : kz < kA)
    (first : c₁ = 3-ky+kz) (second : c₂ = 2-kA+ky) (convex : c₁ < c₂) :
    (1:ℝ)/2 < ky-kz := by linarith

/-- In triggered Config II, strict convexity compares the doubled last
    unit chord with the earlier two-unit chord of length at least five. -/
theorem config_two_gap {kz ky chord earlier : ℝ} (eq : chord = 2+ky-kz)
    (convex : earlier < 2*chord) (trigger : 5 ≤ earlier) : (1:ℝ)/2 < ky-kz := by linarith

end F4Support.SquareMQ
