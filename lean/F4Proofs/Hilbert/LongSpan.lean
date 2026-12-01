import F4Proofs.Ranks.RightSkew

namespace F4Support.SquareMQ
open Finset

/-- Two consecutive recurrence steps after the peak. The first upper-bounds
    H(D+2) using H(D+1) ≤ H(D). Positivity of H(D+3) gives the strict
    opposite comparison needed to eliminate the heights. -/
private theorem long_span_arithmetic {m k D h₀ h₁ h₂ h₃ : ℤ}
    (hk : 0 ≤ k) (km : k ≤ m) (half : 2*D ≤ m) (peak : 2*k+1 ≤ D)
    (pos₁ : 0 < h₁) (pos₃ : 0 < h₃) (fall : h₁ ≤ h₀)
    (first : (D+2)*h₂ + (m+k-D)*h₀ = (m-k)*h₁)
    (second : (D+3)*h₃ + (m+k-D-1)*h₁ = (m-k)*h₂) :
    (D+2)*(m+k-D-1) < (m-k)*(D-2*k) := by
  have upper : (D+2)*h₂ ≤ (D-2*k)*h₁ := by
    linarith only [first, mul_le_mul_of_nonneg_left fall (show 0 ≤ m+k-D by omega)]
  have lower : (m+k-D-1)*h₁ < (m-k)*h₂ := by
    linarith only [second, mul_pos (show 0 < D+3 by omega) pos₃]
  have both := (mul_lt_mul_of_pos_left lower (show 0 < D+2 by omega)).trans_le (by
    calc (D+2)*((m-k)*h₂) = (m-k)*((D+2)*h₂) := by ring
         _ ≤ (m-k)*((D-2*k)*h₁) := mul_le_mul_of_nonneg_left upper (by omega))
  exact (mul_lt_mul_iff_left₀ pos₁).mp (by simpa only [mul_assoc] using both)

/-- The strict location inequality obtained by eliminating the three
    positive heights just past the peak of a proper prefix. -/
theorem long_span_inequality {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) {k : ℕ} (order : i.val+1+k=m) (hi : i.val+1 < m)
    (span : cutoff J i.val+3 ≤ cutoff J (i.val+1)) :
    let D : ℤ := cutoff J i.val
    (D+2)*((m:ℤ)+k-D-1) < ((m:ℤ)-k)*(D-2*k) := by
  let D := cutoff J i.val
  let H (d : ℕ) := ((prefixSlice J (i.val+1) d).card : ℤ)
  have alive (r : ℕ) (hr : r ≤ 3) : (prefixSlice J (i.val+1) (D+r)).Nonempty :=
    (prefix_nonempty_iff_le_cutoff hJ ⟨i.val+1,hi⟩ _).2 (by dsimp [D]; omega)
  have first := signed_recurrence m k D
  have second := signed_recurrence m k (D+1)
  have h0 := signed_of_nonempty hJ order (by simpa using alive 0 (by decide))
  have h1 := signed_of_nonempty hJ order (alive 1 (by decide))
  have h2 := signed_of_nonempty hJ order (alive 2 (by decide))
  have h3 := signed_of_nonempty hJ order (alive 3 (by decide))
  rw [h0,h1,h2] at first
  rw [h1,h2,h3] at second
  have half := cutoff_double_le hJ i
  have peak := peak_lower_of_span hJ i order (alive 2 (by decide))
  have empty : prefixSlice J i.val (D+1) = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    intro h
    have le := (prefix_nonempty_iff_le_cutoff hJ i _).1 h
    omega
  have diff := hilbert_prefix_difference hJ i D
  rw [empty, card_empty] at diff
  have fall := Nat.sub_eq_zero_iff_le.mp diff.symm
  have bound := long_span_arithmetic (m := (m:ℤ)) (k := (k:ℤ)) (D := (D:ℤ))
    (h₀ := H D) (h₁ := H (D+1)) (h₂ := H (D+2)) (h₃ := H (D+3))
    (by omega) (by omega) (by dsimp [D]; omega) (by dsimp [D]; omega)
    (by dsimp [H]; exact_mod_cast card_pos.mpr (alive 1 (by decide)))
    (by dsimp [H]; exact_mod_cast card_pos.mpr (alive 3 (by decide))) (by dsimp [H]; exact_mod_cast fall)
    first (by dsimp [H]; push_cast at second; linarith only [second])
  exact bound

/-- A proper prefix with three degrees after the lower cutoff has
    codimension strictly less than m/11. -/
theorem codimension_of_long_span {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) {k : ℕ} (order : i.val+1+k=m) (hi : i.val+1 < m)
    (span : cutoff J i.val+3 ≤ cutoff J (i.val+1)) : 11*k < m := by
  let D : ℤ := cutoff J i.val
  have gain := long_span_inequality hJ i order hi span
  change (D+2)*((m:ℤ)+k-D-1) < ((m:ℤ)-k)*(D-2*k) at gain
  have half : 2*D ≤ m := by dsimp [D]; exact_mod_cast cutoff_double_le hJ i
  have alive := (prefix_nonempty_iff_le_cutoff hJ ⟨i.val+1,hi⟩ (cutoff J i.val+2)).2
    (by change _ ≤ cutoff J (i.val+1); omega)
  have peak : (2:ℤ)*k+1 ≤ D := by dsimp [D]; exact_mod_cast peak_lower_of_span hJ i order alive
  have hk : 0 ≤ (k:ℤ) := by positivity
  suffices (11:ℤ)*k < m by exact_mod_cast this
  by_contra! bad
  have hkD := mul_nonneg (show 0 ≤ (m:ℤ)-2*D by omega) hk
  by_cases large : 4*(k:ℤ) ≤ D
  · nlinarith only [gain, half, peak, hk, hkD,
      mul_nonneg (show 0 ≤ 11*(k:ℤ)-2*D by omega) (show 0 ≤ D by omega),
      mul_nonneg (sub_nonneg.mpr large) hk]
  · nlinarith only [gain, half, peak, hk, hkD,
      mul_nonneg (show 0 ≤ 4*(k:ℤ)-D by omega) (show 0 ≤ D by omega),
      mul_nonneg (show 0 ≤ D-k by omega) hk]

end F4Support.SquareMQ
