import F4Proofs.Hilbert.CutoffLocation

namespace F4Support.SquareMQ
open Finset

/-- Propagate a rational lower bound on a consecutive-coefficient ratio,
    without dividing by coefficient heights. -/
private theorem ratio_step {m K t : ℕ} {u v b c : ℤ}
    (hu : 0 < u) (hc : 0 ≤ c) (pos : 0 < signedCoeff m K (t+1))
    (factor : 0 ≤ (m:ℤ)+K-t)
    (old : u*signedCoeff m K t ≤ v*signedCoeff m K (t+1))
    (step : 0 ≤ c*(u-v)*m-c*(u+v)*K+(c*v-b*u)*t-2*b*u) :
    b*signedCoeff m K (t+1) ≤ c*signedCoeff m K (t+2) := by
  have rel := signed_recurrence m K t
  have one := mul_nonneg (mul_nonneg hc factor) (sub_nonneg.mpr old)
  have two := mul_nonneg step pos.le
  have eq := congrArg (fun x : ℤ => c*u*x) rel
  apply (mul_le_mul_iff_right₀ (mul_pos hu (show 0 < (t:ℤ)+2 by omega))).mp
  nlinarith only [one,two,eq]

/-- Five steps near the first zero sharpen the location estimate in the
    range D ≥ 50 and 7k ≤ D. The successive ratio bounds are 3/2, 7/5, 13/10,
    6/5, 1 and 1/2. -/
private theorem early_growth {m k D : ℕ} (codim : 7*k ≤ D)
    (large : 50 ≤ D) (stop : signedCoeff m (k+1) (D+1) ≤ 0) : 2*m < 5*D+10*k := by
  by_contra! small
  let t := D-5
  have idx : t+5=D := by dsimp [t]; omega
  let A := signedCoeff m (k+1)
  obtain ⟨pos,step⟩ := signed_growth (m := m) (K := k+1) (t := t) (by omega)
  change 0 < A t at pos
  change 3*A t ≤ 2*A (t+1) at step
  have s₂ : 7*A (t+1) ≤ 5*A (t+2) :=
    ratio_step (u := 3) (v := 2) (by decide) (by decide) (by change 0 < A (t+1); omega)
      (by omega) step (by push_cast; omega)
  have s₃ : 13*A (t+2) ≤ 10*A (t+3) :=
    ratio_step (t := t+1) (u := 7) (v := 5) (by decide) (by decide)
      (by change 0 < A (t+2); omega) (by omega) s₂ (by push_cast; omega)
  have s₄ : 6*A (t+3) ≤ 5*A (t+4) :=
    ratio_step (t := t+2) (u := 13) (v := 10) (by decide) (by decide)
      (by change 0 < A (t+3); omega) (by omega) s₃ (by push_cast; omega)
  have s₅ : 1*A (t+4) ≤ 1*A (t+5) :=
    ratio_step (t := t+3) (u := 6) (v := 5) (by decide) (by decide)
      (by change 0 < A (t+4); omega) (by omega) s₄ (by push_cast; omega)
  have s₆ : 1*A (t+5) ≤ 2*A (t+6) :=
    ratio_step (t := t+4) (u := 1) (v := 1) (by decide) (by decide)
      (by change 0 < A (t+5); omega) (by omega) s₅ (by push_cast; omega)
  change A (D+1) ≤ 0 at stop
  rw [← idx] at stop
  change A (t+6) ≤ 0 at stop
  omega

/-- Comparison of the last positive degrees before and after the peak.
    The order K row consists of the first differences of the enclosing row. -/
private theorem four_differences {m K D P Q R S : ℤ}
    (hD : 50 ≤ D) (hK : 0 ≤ K) (band : 2*D ≤ m) (codim : 7*(K-1) ≤ D)
    (loc : 4*(m+K-1) ≤ 13*D) (pR : 0 < R) (pQ : 0 < Q)
    (back : D*R + (m+K+2-D)*P = (m-K)*Q)
    (front : (D+1)*S + (m+K+1-D)*Q = (m-K)*R) :
    0 < P+Q+R+S := by
  let V := m+K+2-D
  have vpos : 0 < V := by dsimp [V]; omega
  have coeffQ : 0 ≤ (2*D-m-K)*V+(D+1)*(m-K) := by
    have prod := mul_le_mul (show 4*(V-2*D-3) ≤ D by dsimp [V]; omega)
      (show 4*V ≤ 9*D+12 by dsimp [V]; omega) (by omega : 0 ≤ 4*V) (by omega : 0 ≤ D)
    have lower := mul_le_mul_of_nonneg_left (show 9*D+12 ≤ 16*(D-2*K-2) by omega)
      (by omega : 0 ≤ D+1)
    dsimp [V] at *
    nlinarith only [prod,lower,hD]
  have coeffR : 0 < (m-K+D+1)*V-D*(D+1) := by
    have p := mul_lt_mul_of_pos_left (show D+1 < V by dsimp [V]; omega) (by omega : 0 < D)
    have q := mul_le_mul_of_nonneg_right (show D ≤ m-K+D+1 by omega) vpos.le
    linarith only [p,q]
  have total := add_pos_of_nonneg_of_pos (mul_nonneg coeffQ pQ.le) (mul_pos coeffR pR)
  have a := congrArg (fun x : ℤ => (D+1)*x) back
  have b := congrArg (fun x : ℤ => V*x) front
  apply pos_of_mul_pos_right (a := (D+1)*V) _ (mul_nonneg (by omega) vpos.le)
  dsimp [V] at *
  nlinarith only [a,b,total]

/-- A proper row with D ≥ 50, at least three post-peak degrees and 25(D+5) ≤ 9m
    has exactly three. Its first threshold is at most three. -/
theorem third_prefix_bounds {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) {k : ℕ} (ord : i.val+1+k=m) (hi : i.val+1 < m)
    (span : cutoff J i.val+3 ≤ cutoff J (i.val+1)) (big : 50 ≤ cutoff J i.val)
    (band : 25*(cutoff J i.val+5) ≤ 9*m) :
    cutoff J (i.val+1) = cutoff J i.val+3 ∧ thresholdAt J i (cutoff J i.val+1) ≤ 3 := by
  let D := cutoff J i.val
  change 25*(D+5) ≤ 9*m at band
  change 50 ≤ D at big
  let H := signedCoeff m k
  let A := signedCoeff m (k+1)
  have gain := long_span_inequality hJ i ord hi span
  change ((D:ℤ)+2)*(m+k-D-1) < ((m:ℤ)-k)*(D-2*k) at gain
  have alive (t : ℕ) (ht : t ≤ cutoff J (i.val+1)) : (prefixSlice J (i.val+1) t).Nonempty :=
    (prefix_nonempty_iff_le_cutoff hJ ⟨i.val+1,hi⟩ t).2 ht
  have peak := peak_lower_of_span hJ i ord (alive (D+2) (by dsimp [D]; omega))
  change 2*k+1 ≤ D at peak
  have kpos : 0 < k := by omega
  have seven : 7*k ≤ D := by
    suffices 7*(k:ℤ) ≤ D by exact_mod_cast this
    by_contra! bad
    nlinarith only [gain, mul_nonneg (show 0 ≤ 9*(m:ℤ)-25*D-125 by omega)
        (show 0 ≤ 2*(k:ℤ)+2 by omega),
      mul_nonpos_of_nonpos_of_nonneg (by omega : (D:ℤ)-7*k ≤ 0) (by omega : 0 ≤ 9*(D:ℤ)-5*k),
      sq_nonneg (k:ℤ), show (0:ℤ) ≤ D by positivity, show (0:ℤ) ≤ k by positivity]
  have hab (e : ℕ) (he : e ≤ D) := (prefix_nonempty_iff_le_cutoff hJ i e).2 he
  have empty : prefixSlice J i.val (D+1) = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    intro h
    have := (prefix_nonempty_iff_le_cutoff hJ i _).1 h
    change D+1 ≤ D at this; omega
  have stop := signed_at_first_empty hJ (k := k+1) (by omega) (hab D le_rfl) empty
  have growth := early_growth seven big stop
  have loc : 4*((m:ℤ)+k) ≤ 13*D := by
    by_contra! bad
    have hk : (D:ℤ) ≤ 8*k := by omega
    nlinarith only [gain, mul_nonneg (show 0 ≤ 4*((m:ℤ)+k)-13*D by omega)
        (show 0 ≤ (k:ℤ)+1 by omega),
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk) (show 0 ≤ 2*(D:ℤ)-k by omega),
      band, peak, show (0:ℤ) ≤ k by positivity]
  have height (t : ℕ) (ht : t ≤ cutoff J (i.val+1)) :
      H t = ((prefixSlice J (i.val+1) t).card : ℤ) := signed_of_nonempty hJ ord (alive t ht)
  have positive (t : ℕ) (ht : t ≤ cutoff J (i.val+1)) : 0 < H t := by
    rw [height t ht]; exact_mod_cast card_pos.mpr (alive t ht)
  change D+3 ≤ cutoff J (i.val+1) at span
  constructor
  · by_contra! bad
    have fall : H (D+1) ≤ H D := by
      change H (D+1)-H D ≤ 0 at stop; omega
    have step₁ := signed_recurrence m k D
    have step₂ := signed_recurrence m k (D+1)
    have step₃ := signed_recurrence m k (D+2)
    change ((D:ℤ)+2)*H (D+2) + (m+k-D)*H D = ((m:ℤ)-k)*H (D+1) at step₁
    change (((D+1:ℕ):ℤ)+2)*H (D+3) + (m+k-(D+1:ℕ))*H (D+1) = ((m:ℤ)-k)*H (D+2) at step₂
    change (((D+2:ℕ):ℤ)+2)*H (D+4) + (m+k-(D+2:ℕ))*H (D+2) = ((m:ℤ)-k)*H (D+3) at step₃
    push_cast at step₂ step₃
    have upper : 9*H (D+2) ≤ 8*H (D+1) := by
      apply (mul_le_mul_iff_right₀ (show 0 < (D:ℤ)+2 by omega)).mp
      nlinarith only [step₁, mul_le_mul_of_nonneg_left fall (show 0 ≤ (m:ℤ)+k-D by omega),
        mul_nonneg (show 0 ≤ 18*(k:ℤ)+16-D by omega) (positive (D+1) (by omega)).le]
    have half : 3*H (D+3) ≤ 2*H (D+2) := by
      apply (mul_le_mul_iff_right₀ (show 0 < 8*((D:ℤ)+3) by omega)).mp
      nlinarith only [step₂, mul_le_mul_of_nonneg_left upper (show 0 ≤ (m:ℤ)+k-D-1 by omega),
        mul_nonneg (show 0 ≤ 3*(m:ℤ)+51*k+21-11*D by omega) (positive (D+2) (by omega)).le]
    nlinarith only [step₃, mul_le_mul_of_nonneg_left half (show 0 ≤ (m:ℤ)-k by omega),
      mul_pos (show 0 < (D:ℤ)+4 by omega) (positive (D+4) (by dsimp [D] at *; omega)),
      mul_nonneg (show 0 ≤ (m:ℤ)+5*k-3*D-6 by omega) (positive (D+2) (by omega)).le]
  · let t := D-3
    have eq : t+3=D := by dsimp [t]; omega
    have posA (e : ℕ) (he : e ≤ D) : 0 < A e := by
      have rel := signed_of_nonempty hJ (k := k+1) (by omega) (hab e he)
      change A e = _ at rel; rw [rel]; exact_mod_cast card_pos.mpr (hab e he)
    have back := signed_recurrence m (k+1) (t+1)
    have front := signed_recurrence m (k+1) (t+2)
    change (((t+1:ℕ):ℤ)+2)*A (t+3) + ((m:ℤ)+(k+1:ℕ)-(t+1:ℕ))*A (t+1) =
      ((m:ℤ)-(k+1:ℕ))*A (t+2) at back
    change (((t+2:ℕ):ℤ)+2)*A (t+4) + ((m:ℤ)+(k+1:ℕ)-(t+2:ℕ))*A (t+2) =
      ((m:ℤ)-(k+1:ℕ))*A (t+3) at front
    push_cast at back front
    have diff := four_differences (m := (m:ℤ)) (K := (k:ℤ)+1) (D := (t:ℤ)+3)
      (P := A (t+1)) (Q := A (t+2)) (R := A (t+3)) (S := A (t+4))
      (by omega) (by omega) (by omega) (by omega) (by omega) (posA _ (by omega)) (posA _ (by omega))
      (by linarith only [back]) (by linarith only [front])
    change 0 < (H (t+1)-H t)+(H (t+2)-H (t+1))+(H (t+3)-H (t+2))+(H (t+4)-H (t+3)) at diff
    have lt : H t < H (D+1) := by rw [← eq]; change H t < H (t+4); omega
    rw [height t (by omega),height (D+1) (by omega)] at lt
    have cmp := height_at_mirror J i (D+1)
    change D+1-mirrorIndex J i (D+1) ≤ 3
    by_contra! large
    have inc := prefix_height_le_of_lower_nonempty hJ (k := i) (a := mirrorIndex J i (D+1))
      (b := t) (by omega) (hab t (by omega))
    omega

end F4Support.SquareMQ
