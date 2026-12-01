import F4Proofs.Mirror.CurvatureCertificate
import F4Proofs.Ranks.RightSkew

namespace F4Support.SquareMQ

/-- A positive segment through degree `2*k+3` forces the order bound of
L1.1. Sum the five instances of (2.1) centered at `2*k-2,...,2*k+2`
with weights 9, 9, 6, 3, 1. If `m < 7*k`, all coefficients in the sum
are nonnegative and the coefficient of the final height is positive. -/
private theorem order_bound_of_positive_segment {m k : ℕ} (hk : 2 ≤ k) (km : k ≤ m)
    (positive : ∀ t ≤ 2*k+3, 0 < signedCoeff m k t) : 7*k ≤ m := by
  by_contra! small
  let start := 2*k-3
  let H (q : ℕ) := signedCoeff m k (start+q)
  have start_eq : (start : ℤ) = 2*(k : ℤ)-3 := by dsimp [start]; omega
  have pos (q : ℕ) (hq : q ≤ 6) : 0 < H q := positive _ (by dsimp [start]; omega)
  have eqn (q : ℕ) :
      (2*(k:ℤ)-3+q+2)*H (q+2) + ((m:ℤ)+k-(2*k-3+q))*H q =
        ((m:ℤ)-k)*H (q+1) := by
    simpa only [H, Nat.add_assoc, Nat.cast_add, start_eq] using
      signed_recurrence m k (start+q)
  let gap : ℤ := 7*(k:ℤ)-m
  have sum_zero :
      9*((m:ℤ)-k+3)*H 0 + 18*H 1 + 3*(gap-1)*H 2 + 3*gap*H 3 +
        (2*gap+5)*H 4 + (gap+6)*H 5 + (2*(k:ℤ)+3)*H 6 = 0 := by
    dsimp only [gap]
    linear_combination 9 * eqn 0 + 9 * eqn 1 + 6 * eqn 2 + 3 * eqn 3 + eqn 4
  have gap_pos : 1 ≤ gap := by dsimp [gap]; omega
  linarith only [sum_zero,
    mul_nonneg (show 0 ≤ 9*((m:ℤ)-k+3) by omega) (pos 0 (by decide)).le,
    pos 1 (by decide),
    mul_nonneg (show 0 ≤ 3*(gap-1) by omega) (pos 2 (by decide)).le,
    mul_nonneg (show 0 ≤ 3*gap by omega) (pos 3 (by decide)).le,
    mul_nonneg (show 0 ≤ 2*gap+5 by omega) (pos 4 (by decide)).le,
    mul_nonneg (show 0 ≤ gap+6 by omega) (pos 5 (by decide)).le,
    mul_nonneg (show 0 ≤ 2*(k:ℤ)+3 by omega) (pos 6 (by decide)).le]

/-- All three dimension regimes in Theorem 7, for the actual prefix row.
The finite check for orders one through three uses its certified Hilbert rows. -/
theorem mirror_span_regimes {m k : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) (hi : i.val+1 < m) (order : i.val+1+k = m)
    (span : cutoff J i.val+2 ≤ cutoff J (i.val+1)) :
    7*k ≤ m ∧ (k = 1 → 14 ≤ m) ∧ (k = 2 → 19 ≤ m) ∧ (3 ≤ k → 24 ≤ m) := by
  let j : Fin m := ⟨i.val+1,hi⟩
  have alive (t : ℕ) (ht : t ≤ cutoff J (i.val+1)) :=
    (prefix_nonempty_iff_le_cutoff hJ j t).2 ht
  have peak := peak_lower_of_span hJ i order (alive _ span)
  have half := cutoff_double_le hJ i
  have checked {lim : ℕ} (entry : (k,lim) ∈ [(1,13),(2,18),(3,23)]) : lim < m := by
    by_contra! stop
    have test := List.all_eq_true.mp (List.all_eq_true.mp small_span_base_cases _ entry) m
      (List.mem_range'.mpr ⟨m-(k+2), by omega, by omega⟩)
    have len : (hilbertRow m k).length ≤ (hilbertRow m (k+1)).length+1 := of_decide_eq_true test
    rw [hilbertRow_correct hJ j k order, hilbertRow_correct hJ i (k+1) (by omega)] at len
    simp only [List.length_map, List.length_range', j] at len
    omega
  have one (eq : k = 1) : 14 ≤ m := checked (lim := 13) (by simp [eq])
  have two (eq : k = 2) : 19 ≤ m := checked (lim := 18) (by simp [eq])
  have seven : 7*k ≤ m := by
    by_cases hk : 2 ≤ k
    · apply order_bound_of_positive_segment hk (by omega)
      intro t ht
      have mem := alive t (by omega)
      rw [signed_of_nonempty hJ order mem]
      exact_mod_cast Finset.card_pos.mpr mem
    · have eq : k = 1 := by omega
      have := one eq
      omega
  refine ⟨seven,one,two,fun hk => ?_⟩
  by_cases eq : k = 3
  · exact checked (lim := 23) (by simp [eq])
  · omega

/-- The ceilings on u = 1/c' and λ = a/c' used by the L1.2 brackets
hold at every positive order a up to the order of the target row. -/
theorem mirror_order_parameters {m k : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) (hi : i.val+1 < m) (order : i.val+1+k = m)
    (span : cutoff J i.val+2 ≤ cutoff J (i.val+1)) {a : ℕ} (ha : 0 < a) (ak : a ≤ k) :
    let u : ℝ := 2/((m:ℝ)+a+1)
    let ratio := a*u
    0 < u ∧ (a=1 → u ≤ 1/8 ∧ ratio ≤ 1/8) ∧ (a=2 → u ≤ 1/11 ∧ ratio ≤ 2/11) ∧
      (3 ≤ a → u ≤ 1/14 ∧ ratio ≤ 1/4) := by
  obtain ⟨seven,one,two,three⟩ := mirror_span_regimes hJ i hi order span
  have small₁ : 14 ≤ m := by
    rcases lt_trichotomy k 2 with lt | eq | gt
    · exact one (by omega)
    · have := two eq; omega
    · have := three gt; omega
  have small₂ (h : 2 ≤ a) : 19 ≤ m := by
    rcases eq_or_lt_of_le (h.trans ak) with eq | lt
    · exact two eq.symm
    · have := three lt; omega
  dsimp only
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rintro rfl
    have hm : (14:ℝ) ≤ m := by exact_mod_cast small₁
    norm_num
    field_simp
    linarith
  · rintro rfl
    have hm : (19:ℝ) ≤ m := by exact_mod_cast small₂ le_rfl
    constructor <;> push_cast <;> field_simp <;> linarith
  · intro large
    have hm : (24:ℝ) ≤ m := by exact_mod_cast three (large.trans ak)
    have aa : (3:ℝ) ≤ a := by exact_mod_cast large
    have ma : 7*(a:ℝ) ≤ m := by exact_mod_cast (by omega : 7*a ≤ m)
    constructor <;> field_simp <;> linarith

end F4Support.SquareMQ
