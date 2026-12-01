import F4Proofs.Hilbert.LongSpan

namespace F4Support.SquareMQ

/-- The signed recurrence preserves a growth ratio of at least 3/2 on
    this initial segment, including the step from degree zero to one. -/
theorem signed_growth {m K t : ℕ} (small : 10*K + 5*t + 13 ≤ 2*m) :
    0 < signedCoeff m K t ∧ 3*signedCoeff m K t ≤ 2*signedCoeff m K (t+1) := by
  induction t with
  | zero => simp only [Nat.zero_add,signed_zero,signed_one]; omega
  | succ t ih =>
    obtain ⟨pos,growth⟩ := ih (by omega)
    let A := signedCoeff m K t
    let B := signedCoeff m K (t+1)
    let C := signedCoeff m K (t+2)
    change 3*A ≤ 2*B at growth
    change 0 < A at pos
    have hb : 0 < B := by omega
    refine ⟨hb, ?_⟩
    change 3*B ≤ 2*C
    have relation := signed_recurrence m K t
    change ((t:ℤ)+2)*C + ((m:ℤ)+K-t)*A = ((m:ℤ)-K)*B at relation
    have prev := mul_nonneg (show 0 ≤ (m:ℤ)+K-t by omega) (sub_nonneg.mpr growth)
    have loc := mul_nonneg (show 0 ≤ 2*(m:ℤ)-10*K-5*t-18 by omega) hb.le
    apply (mul_le_mul_iff_right₀ (show 0 < (t:ℤ)+2 by omega)).mp
    nlinarith only [relation, prev, loc]

/-- The first nonpositive coefficient at D+1 puts a lower bound on the
    cutoff D of every proper Hilbert row of codimension K. -/
theorem cutoff_growth_bound {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) {K : ℕ} (order : i.val+K=m) : 2*m < 5*cutoff J i.val+10*K+13 := by
  let D := cutoff J i.val
  have alive := (prefix_nonempty_iff_le_cutoff hJ i D).2 le_rfl
  have empty : prefixSlice J i.val (D+1) = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    intro h
    have := (prefix_nonempty_iff_le_cutoff hJ i _).mp h
    omega
  have stop := signed_at_first_empty hJ order alive empty
  by_contra! small
  obtain ⟨p,g⟩ := signed_growth (m := m) (K := K) (t := D) (by dsimp [D]; omega)
  omega

/-- In all dimensions the lower cutoff of a long row lies above 8m/25
    after a shift of five degrees. -/
theorem cutoff_of_long_span {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) {k : ℕ} (order : i.val+1+k=m) (hi : i.val+1 < m)
    (span : cutoff J i.val+3 ≤ cutoff J (i.val+1)) : 8*m < 25*(cutoff J i.val+5) := by
  let D : ℤ := cutoff J i.val
  let L := D+5
  have gain := long_span_inequality hJ i order hi span
  change (D+2)*((m:ℤ)+k-D-1) < ((m:ℤ)-k)*(D-2*k) at gain
  have half : 2*D ≤ m := by dsimp [D]; exact_mod_cast cutoff_double_le hJ i
  have alive := (prefix_nonempty_iff_le_cutoff hJ ⟨i.val+1,hi⟩ (cutoff J i.val+2)).2
    (by change _ ≤ cutoff J (i.val+1); omega)
  have peak : (2:ℤ)*k+1 ≤ D := by dsimp [D]; exact_mod_cast peak_lower_of_span hJ i order alive
  have hk : 0 < k := by omega
  have lower := cutoff_growth_bound hJ i (K := k+1) (by omega)
  have growth : 2*(m:ℤ) < 5*L+10*k := by dsimp [L,D]; omega
  have homogeneous : 0 < L^2 - 2*k*L + 2*(k:ℤ)^2 - 2*k*m := by
    dsimp [L]
    nlinarith only [gain,half,peak,show (1:ℤ) ≤ k by omega]
  suffices (8:ℤ)*m < 25*L by dsimp [L,D] at this; exact_mod_cast this
  by_contra! bad
  have factor := mul_nonpos_of_nonpos_of_nonneg (show L-8*k ≤ 0 by omega)
    (show 0 ≤ 4*L-k by dsimp [L]; omega)
  have scaled := mul_nonneg (show 0 ≤ 8*(m:ℤ)-25*L by omega) (show 0 ≤ (k:ℤ) by positivity)
  nlinarith only [homogeneous,factor,scaled]

end F4Support.SquareMQ
