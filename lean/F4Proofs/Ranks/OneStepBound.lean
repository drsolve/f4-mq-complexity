import F4Proofs.Ranks.RightSkew

namespace F4Support.SquareMQ

open Finset
open scoped Classical

variable {m : ℕ} {J : Set (Mono m)}

/-- Heights and adjacent ratios of the actual (truncated) prefix Hilbert row. -/
noncomputable def prefixHeight (J : Set (Mono m)) (j d : ℕ) : ℝ :=
  (prefixSlice J j d).card

noncomputable def prefixRatio (J : Set (Mono m)) (j d : ℕ) : ℝ :=
  prefixHeight J j (d+1) / prefixHeight J j d

theorem prefixHeight_pos (hJ : SquareStaircase J) {j d : ℕ} (hj : j < m)
    (hd : d ≤ cutoff J j) : 0 < prefixHeight J j d := by
  unfold prefixHeight
  exact_mod_cast card_pos.mpr ((prefix_nonempty_iff_le_cutoff hJ ⟨j,hj⟩ d).2 hd)

private theorem cutoff_up (hJ : SquareStaircase J) {j : ℕ} (hj : j+1 < m) :
    cutoff J j ≤ cutoff J (j+1) := by
  apply (prefix_nonempty_iff_le_cutoff hJ ⟨j+1,hj⟩ _).1
  exact prefix_nonempty_up_level (Nat.le_succ j)
    ((prefix_nonempty_iff_le_cutoff hJ ⟨j,by omega⟩ _).2 le_rfl)

private theorem height_zero (hJ : SquareStaircase J) {j : ℕ} (hj : j ≤ m) :
    prefixHeight J j 0 = 1 := by
  unfold prefixHeight
  rw [prefixHilbert_computed hJ (m-j) j (by omega)]
  cases m-j <;> simp [iteratedHilbert]

theorem prefixHeight_diff_before_cutoff (hJ : SquareStaircase J) {j d : ℕ} (hj : j < m)
    (hd : d+1 ≤ cutoff J j) :
    prefixHeight J j (d+1) = prefixHeight J (j+1) (d+1) - prefixHeight J (j+1) d := by
  have split := hilbert_prefix_difference hJ (⟨j,hj⟩ : Fin m) d
  have pos := card_pos.mpr ((prefix_nonempty_iff_le_cutoff hJ ⟨j,hj⟩ _).2 hd)
  change (prefixSlice J j (d+1)).card =
    (prefixSlice J (j+1) (d+1)).card - (prefixSlice J (j+1) d).card at split
  change 0 < (prefixSlice J j (d+1)).card at pos
  unfold prefixHeight
  rw [split, Nat.cast_sub (by omega)]

theorem prefixRatio_gt_one_before_peak (hJ : SquareStaircase J) {j d : ℕ} (hj : j+1 < m)
    (hd : d+1 ≤ cutoff J j) : 1 < prefixRatio J (j+1) d := by
  have pos := prefixHeight_pos hJ (by omega : j < m) hd
  rw [prefixHeight_diff_before_cutoff hJ (by omega : j < m) hd] at pos
  apply (one_lt_div (prefixHeight_pos hJ hj (by have := cutoff_up hJ hj; omega))).2
  linarith

private theorem ratio_recurrence (hJ : SquareStaircase J) {j k t : ℕ}
    (ord : j+k=m) (alive : (prefixSlice J j (t+2)).Nonempty) :
    ((t:ℝ)+2)*prefixRatio J j (t+1) + ((m:ℝ)+k-t)/prefixRatio J j t = m-k := by
  simpa only [prefixRatio, prefixHeight, div_div_eq_mul_div, mul_div_assoc]
    using hilbert_ratio_recurrence hJ ord alive

/-- Increasing the prefix by one variable strictly increases every ratio
    on the initial positive segment of the smaller prefix. -/
theorem prefixRatio_lt_next_level (hJ : SquareStaircase J) {j t : ℕ} (hj : j+1 < m)
    (alive : t+1 ≤ cutoff J j) : prefixRatio J j t < prefixRatio J (j+1) t := by
  let k := m-(j+1)
  have ord : j+1+k=m := by dsimp [k]; omega
  have inc := cutoff_up hJ hj
  induction t with
  | zero =>
    have start {l K : ℕ} (order : l+K=m) (hl : l < m) (h : 1 ≤ cutoff J l) :
        prefixRatio J l 0 = (m:ℝ)-K := by
      have eq := signed_of_nonempty hJ order ((prefix_nonempty_iff_le_cutoff hJ ⟨l,hl⟩ 1).2 h)
      rw [signed_one] at eq
      unfold prefixRatio
      rw [height_zero hJ hl.le, div_one]
      unfold prefixHeight
      exact_mod_cast eq.symm
    rw [start (K := k+1) (by omega) (by omega) alive, start ord hj (by omega)]
    push_cast
    linarith
  | succ t ih =>
    have old := ih (by omega)
    have lower := ratio_recurrence hJ (k := k+1) (j := j) (by omega)
      ((prefix_nonempty_iff_le_cutoff hJ ⟨j,by omega⟩ _).2 alive)
    have upper := ratio_recurrence hJ ord
      ((prefix_nonempty_iff_le_cutoff hJ ⟨j+1,hj⟩ _).2 (by omega : t+2 ≤ cutoff J (j+1)))
    have half := cutoff_double_le hJ (⟨j,by omega⟩ : Fin m)
    have hmt : (t:ℝ) ≤ m := by exact_mod_cast (show t ≤ m by change 2*cutoff J j ≤ m at half; omega)
    have pos : 0 < prefixRatio J j t := div_pos
      (prefixHeight_pos hJ (by omega) (by omega)) (prefixHeight_pos hJ (by omega) (by omega))
    have fac : 0 ≤ (m:ℝ)+k-t := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have cmp := div_le_div_of_nonneg_left fac pos old.le
    have larger := div_lt_div_of_pos_right (show (m:ℝ)+k-t < m+(k+1)-t by linarith) pos
    push_cast at lower
    have h := cmp.trans_lt larger
    apply (mul_lt_mul_iff_right₀ (by positivity : 0 < (t:ℝ)+2)).mp
    linarith only [lower,upper,h]

theorem prefixHeight_mono_before_peak (hJ : SquareStaircase J) {j a b : ℕ} (hj : j < m)
    (ab : a ≤ b) (hb : b ≤ cutoff J j) :
    prefixHeight J (j+1) a ≤ prefixHeight J (j+1) b := by
  unfold prefixHeight
  exact_mod_cast prefix_height_le_of_lower_nonempty hJ (k := ⟨j,hj⟩) ab
    ((prefix_nonempty_iff_le_cutoff hJ ⟨j,hj⟩ b).2 hb)

theorem prefixHeight_le_peak (hJ : SquareStaircase J) {j : ℕ} (hj : j < m) (d : ℕ) :
    prefixHeight J (j+1) d ≤ prefixHeight J (j+1) (cutoff J j) := by
  induction d with
  | zero => exact prefixHeight_mono_before_peak hJ hj (Nat.zero_le _) le_rfl
  | succ d ih =>
    by_cases h : d+1 ≤ cutoff J j
    · exact prefixHeight_mono_before_peak hJ hj h le_rfl
    have empty := not_nonempty_iff_eq_empty.mp
      (fun hn => h ((prefix_nonempty_iff_le_cutoff hJ ⟨j,hj⟩ _).1 hn))
    have diff := hilbert_prefix_difference hJ (⟨j,hj⟩ : Fin m) d
    change (prefixSlice J j (d+1)).card = _ at diff
    rw [empty, card_empty] at diff
    unfold prefixHeight at ih ⊢
    exact le_trans (by exact_mod_cast Nat.sub_eq_zero_iff_le.mp diff.symm) ih

/-- On the rising branch the ratio at two successive degrees strictly drops.
    Use the order comparison on the first-difference row. -/
theorem prefixRatio_succ_lt (hJ : SquareStaircase J) {j t : ℕ} (hj : j+1 < m)
    (alive : t+2 ≤ cutoff J j) : prefixRatio J (j+1) (t+1) < prefixRatio J (j+1) t := by
  have inc := cutoff_up hJ hj
  have cmp := prefixRatio_lt_next_level hJ hj (t := t+1) alive
  unfold prefixRatio at cmp ⊢
  have cross := (div_lt_div_iff₀ (prefixHeight_pos hJ (by omega) (by omega))
    (prefixHeight_pos hJ hj (by omega))).mp cmp
  rw [prefixHeight_diff_before_cutoff hJ (by omega : j < m) alive,
    prefixHeight_diff_before_cutoff hJ (by omega : j < m) (by omega : t+1 ≤ cutoff J j)] at cross
  apply (div_lt_div_iff₀ (prefixHeight_pos hJ hj (by omega)) (prefixHeight_pos hJ hj (by omega))).2
  linarith only [cross]

/-- After two prefix differences, the degree-(t+1) height is strictly
    bounded in terms of a single ratio of the enclosing row. -/
private theorem second_diff_bound (hJ : SquareStaircase J) {j t : ℕ} (hj : j+2 < m)
    (alive : t+1 ≤ cutoff J j) :
    let R := prefixRatio J (j+2) t
    prefixHeight J j (t+1) < prefixHeight J (j+2) t * ((R-1)^2/R) := by
  dsimp only
  have inc₁ := cutoff_up hJ (by omega : j+1 < m)
  have inc₂ : cutoff J (j+1) ≤ cutoff J (j+2) := cutoff_up hJ hj
  have h₀ := prefixHeight_pos hJ hj (by omega : t ≤ cutoff J (j+2))
  have h₁ := prefixHeight_pos hJ hj (by omega : t+1 ≤ cutoff J (j+2))
  have b₀ := prefixHeight_pos hJ (by omega : j+1 < m) (by omega : t ≤ cutoff J (j+1))
  have cmp := prefixRatio_lt_next_level hJ hj (by omega : t+1 ≤ cutoff J (j+1))
  have cross := (div_lt_div_iff₀ b₀ h₀).mp cmp
  have diff := prefixHeight_diff_before_cutoff hJ (by omega : j+1 < m) (by omega : t+1 ≤ cutoff J (j+1))
  calc
    prefixHeight J j (t+1) <
        (prefixHeight J (j+2) (t+1) - prefixHeight J (j+2) t)^2 / prefixHeight J (j+2) (t+1) := by
      rw [prefixHeight_diff_before_cutoff hJ (by omega : j < m) alive, diff]
      rw [diff] at cross
      apply (lt_div_iff₀ h₁).2
      linarith only [cross]
    _ = _ := by unfold prefixRatio; field_simp

/-- H(-1)=0 in the denominator of (4.2), including b=0. -/
noncomputable def precedingHeight (J : Set (Mono m)) (j b : ℕ) : ℝ :=
  if b=0 then 0 else prefixHeight J j (b-1)

theorem precedingHeight_nonneg (J : Set (Mono m)) (j b : ℕ) : 0 ≤ precedingHeight J j b := by
  unfold precedingHeight
  split
  · exact le_rfl
  · exact Nat.cast_nonneg _

/-- The ratio F_r(b) of (4.2). Here l is the prefix of length j-4 in the
    manuscript, so the two numerator rows have lengths l+3 and l+2. -/
noncomputable def clippedRankRatio (J : Set (Mono m)) (l r b : ℕ) : ℝ :=
  (prefixHeight J (l+3) r + prefixHeight J (l+2) (min (b+1) (cutoff J (l+1)))) /
    (precedingHeight J (l+3) r + precedingHeight J (l+2) b)

private theorem height_le_before_add (hJ : SquareStaircase J) {j : ℕ} (hj : j < m) (b : ℕ) :
    prefixHeight J (j+1) b ≤ precedingHeight J (j+1) b + prefixHeight J j b := by
  cases b with
  | zero => simp [precedingHeight, height_zero hJ (show j ≤ m by omega), height_zero hJ (show j+1 ≤ m by omega)]
  | succ b =>
    simp only [precedingHeight, Nat.succ_ne_zero, if_false, Nat.add_one_sub_one]
    have eq := hilbert_prefix_difference hJ (⟨j,hj⟩ : Fin m) b
    change (prefixSlice J j (b+1)).card =
      (prefixSlice J (j+1) (b+1)).card - (prefixSlice J (j+1) b).card at eq
    unfold prefixHeight
    exact_mod_cast (show (prefixSlice J (j+1) (b+1)).card ≤
      (prefixSlice J (j+1) b).card + (prefixSlice J j (b+1)).card by omega)

private theorem clipped_height_le (hJ : SquareStaircase J) {j b : ℕ} (hj : j < m) (hb : b ≤ cutoff J j) :
    let a := min (b+1) (cutoff J j)
    prefixHeight J (j+1) a ≤ precedingHeight J (j+1) b + (prefixHeight J j b + prefixHeight J j a) := by
  dsimp only
  have first := height_le_before_add hJ hj b
  by_cases h : b+1 ≤ cutoff J j
  · rw [min_eq_left h]
    have next := height_le_before_add hJ hj (b+1)
    simp [precedingHeight] at next
    linarith
  · have eq : min (b+1) (cutoff J j) = b := by omega
    rw [eq]
    have nonneg : 0 ≤ prefixHeight J j b := Nat.cast_nonneg _
    linarith

/-- The sum of the two lower-row heights in T10, before division by
    H(r-1). At and beyond D₄ use the peak twice; before D₄ use the two
    distinct successive heights and strict decrease of the ratios. -/
private theorem two_heights_lt (hJ : SquareStaircase J) {l n b : ℕ} (hl : l+3 < m)
    (peakPos : 1 ≤ cutoff J l) (hr : n+1 ≤ cutoff J (l+2)) (hb : b ≤ n+1) :
    let a := min (b+1) (cutoff J (l+1))
    let R := prefixRatio J (l+3) (min n (cutoff J l-1))
    prefixHeight J (l+1) b + prefixHeight J (l+1) a <
      prefixHeight J (l+3) n * ((1+1/R)*(R-1)^2) := by
  let a := min (b+1) (cutoff J (l+1))
  let H := prefixHeight J (l+3)
  let C := prefixHeight J (l+1)
  let R := prefixRatio J (l+3)
  change C b + C a < H n * ((1+1/R (min n (cutoff J l-1)))*(R (min n (cutoff J l-1))-1)^2)
  have d₁ := cutoff_up hJ (show l+1 < m by omega)
  have d₂ : cutoff J (l+1) ≤ cutoff J (l+2) := cutoff_up hJ (by omega)
  have d₃ : cutoff J (l+2) ≤ cutoff J (l+3) := cutoff_up hJ hl
  have hn : 0 < H n := prefixHeight_pos hJ hl (by omega)
  by_cases later : cutoff J l ≤ n+1
  · let p := cutoff J l-1
    have degree : p+1 = cutoff J l := by dsimp [p]; omega
    have pn : p ≤ n := by omega
    rw [min_eq_right pn]
    change C b + C a < H n * ((1+1/R p)*(R p-1)^2)
    have top (i : ℕ) : C i ≤ C (p+1) := by
      rw [degree]; exact prefixHeight_le_peak hJ (by omega : l < m) i
    have localBound := second_diff_bound hJ (j := l+1) (t := p) hl (by omega)
    change C (p+1) < H p * ((R p-1)^2/R p) at localBound
    have rising : 1 < R p := prefixRatio_gt_one_before_peak hJ hl (by omega)
    have leH : H p ≤ H n := prefixHeight_mono_before_peak hJ (by omega : l+2 < m) pn (by omega)
    have pos : 0 < R p := by linarith
    have nonneg : 0 ≤ (R p-1)^2 / R p := div_nonneg (sq_nonneg _) pos.le
    have co : 2*((R p-1)^2/R p) ≤ (1+1/R p)*(R p-1)^2 := by
      field_simp
      nlinarith only [mul_nonneg (sub_nonneg.mpr rising.le) (sq_nonneg (R p-1))]
    calc
      C b + C a ≤ C (p+1) + C (p+1) := add_le_add (top b) (top a)
      _ < 2 * (H n * ((R p-1)^2/R p)) := by
        have le := mul_le_mul_of_nonneg_right leH nonneg
        linarith
      _ ≤ _ := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left co hn.le
  · have before : n+2 ≤ cutoff J l := by omega
    rw [min_eq_left (by omega)]
    have le₁ : C b ≤ C (n+1) := prefixHeight_mono_before_peak hJ (by omega : l < m) hb (by omega)
    have le₂ : C a ≤ C (n+2) := prefixHeight_mono_before_peak hJ (by omega : l < m) (by dsimp [a]; omega) before
    have first := second_diff_bound hJ (j := l+1) (t := n) hl (by omega)
    have next := second_diff_bound hJ (j := l+1) (t := n+1) hl (by omega)
    change C (n+1) < H n * ((R n-1)^2/R n) at first
    change C (n+2) < H (n+1) * ((R (n+1)-1)^2/R (n+1)) at next
    have dec : R (n+1) < R n := prefixRatio_succ_lt hJ hl (by omega)
    have one : 1 < R (n+1) := prefixRatio_gt_one_before_peak hJ hl (by omega)
    have xy : R n * ((R (n+1)-1)^2/R (n+1)) < (R n-1)^2 := by
      rw [← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < R (n+1))]
      have prod := mul_lt_mul_of_pos_right (one.trans dec) (by linarith : 0 < R (n+1))
      nlinarith only [mul_pos (sub_pos.mpr dec) (show 0 < R n*R (n+1)-1 by linarith)]
    have hR : H (n+1) = H n * R n := by
      change H (n+1) = H n * (H (n+1)/H n)
      field_simp
    rw [hR, mul_assoc] at next
    have low := next.trans (mul_lt_mul_of_pos_left xy hn)
    calc
      C b + C a ≤ C (n+1) + C (n+2) := add_le_add le₁ le₂
      _ < H n * ((R n-1)^2/R n) + H n*(R n-1)^2 := add_lt_add first low
      _ = _ := by ring

private theorem clippedRankRatio_lt_of_two_heights (hJ : SquareStaircase J) {l n b : ℕ}
    (hl : l+3 < m) (hrPeak : n+1 ≤ cutoff J (l+2)) (hb : b ≤ min (n+1) (cutoff J (l+1)))
    {corr : ℝ} (cp : 0 ≤ corr)
    (small : prefixHeight J (l+1) b + prefixHeight J (l+1) (min (b+1) (cutoff J (l+1))) <
      prefixHeight J (l+3) n * corr) :
    clippedRankRatio J l (n+1) b < prefixRatio J (l+3) n + corr := by
  let H := prefixHeight J (l+3)
  let prev := precedingHeight J (l+2) b
  let B := prefixHeight J (l+2)
  let C := prefixHeight J (l+1)
  let a := min (b+1) (cutoff J (l+1))
  let base := prefixRatio J (l+3) n
  have cap : cutoff J (l+2) ≤ cutoff J (l+3) := cutoff_up hJ hl
  have hn : 0 < H n := prefixHeight_pos hJ hl (by omega)
  have base₁ : 1 < base := prefixRatio_gt_one_before_peak hJ hl hrPeak
  have pp : 0 ≤ prev := precedingHeight_nonneg J _ _
  have eq : base * H n = H (n+1) := div_mul_cancel₀ _ hn.ne'
  have numer : B a ≤ prev + (C b + C a) := clipped_height_le hJ (by omega : l+1 < m) (by omega)
  have keep : prev ≤ (base+corr)*prev := by
    simpa using mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ base+corr by linarith) pp
  change (H (n+1)+B a)/(H n+prev) < base+corr
  apply (div_lt_iff₀ (by linarith : 0 < H n+prev)).2
  rw [mul_add]
  linarith only [numer,small,eq,keep]

/-- Theorem T10, equation (4.3), on the actual Hilbert rows in arbitrary
    dimension. The previous-height convention covers r=1 and b=0, and the
    numerator clips the next degree at D₃. -/
theorem clippedRankRatio_lt_one_step (hJ : SquareStaircase J) {l r b : ℕ}
    (hl : l+3 < m) (peakPos : 1 ≤ cutoff J l) (hr : 1 ≤ r)
    (hrPeak : r ≤ cutoff J (l+2)) (hb : b ≤ min r (cutoff J (l+1))) :
    let R := prefixRatio J (l+3) (min (r-1) (cutoff J l-1))
    clippedRankRatio J l r b < prefixRatio J (l+3) (r-1) + (1+1/R)*(R-1)^2 := by
  obtain _ | n := r
  · omega
  let R := prefixRatio J (l+3) (min n (cutoff J l-1))
  have one : 1 < R := prefixRatio_gt_one_before_peak hJ hl (by omega)
  have pos := zero_lt_one.trans one
  apply clippedRankRatio_lt_of_two_heights hJ hl hrPeak hb (corr := (1+1/R)*(R-1)^2)
  · positivity
  · exact two_heights_lt hJ hl peakPos hrPeak (by omega)

/-- Beyond the fourth cutoff the denominator contains at least H(D₄).
Keeping this height gains a full factor of the ratio at D₄-1. -/
theorem clippedRankRatio_lt_past_cutoff (hJ : SquareStaircase J) {l n b : ℕ}
    (hl : l+3 < m) (peakPos : 1 ≤ cutoff J l) (past : cutoff J l ≤ n)
    (hrPeak : n+1 ≤ cutoff J (l+2)) (hb : b ≤ min (n+1) (cutoff J (l+1))) :
    let R := prefixRatio J (l+3) (cutoff J l-1)
    clippedRankRatio J l (n+1) b < prefixRatio J (l+3) n + 2*(1-1/R)^2 := by
  let p := cutoff J l-1
  let H := prefixHeight J (l+3)
  let R := prefixRatio J (l+3) p
  let C := prefixHeight J (l+1)
  have idx : p+1 = cutoff J l := by dsimp [p]; omega
  have cap : cutoff J (l+2) ≤ cutoff J (l+3) := cutoff_up hJ hl
  have first : cutoff J l ≤ cutoff J (l+1) := cutoff_up hJ (by omega)
  have hp : 0 < H p := prefixHeight_pos hJ hl (by omega)
  have one : 1 < R := prefixRatio_gt_one_before_peak hJ hl (by omega)
  have localBound := second_diff_bound hJ (j := l+1) (t := p) hl (by omega)
  change C (p+1) < H p*((R-1)^2/R) at localBound
  have ratio : H (p+1) = H p*R := by change H (p+1) = H p*(H (p+1)/H p); rw [mul_div_cancel₀ _ hp.ne']
  have mono : H (p+1) ≤ H n := prefixHeight_mono_before_peak hJ (by omega : l+2 < m) (by omega) (by omega)
  have top (t : ℕ) : C t ≤ C (p+1) := by
    rw [idx]; exact prefixHeight_le_peak hJ (by omega : l < m) t
  apply clippedRankRatio_lt_of_two_heights hJ hl hrPeak hb (corr := 2*(1-1/R)^2) (by positivity)
  calc
    _ ≤ C (p+1)+C (p+1) := add_le_add (top _) (top _)
    _ < 2*(H p*((R-1)^2/R)) := by linarith only [localBound]
    _ = H (p+1)*(2*(1-1/R)^2) := by rw [ratio]; field_simp [(zero_lt_one.trans one).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right mono (by positivity)

/-- A proper prefix of span at least two has all four predecessors used
    by T10. The fourth predecessor contains degree one. -/
theorem t10_prefix_indices (hJ : SquareStaircase J) {i : Fin m} (hi : i.val+1 < m)
    (span : cutoff J i.val+2 ≤ cutoff J (i.val+1)) :
    4 ≤ i.val ∧ 1 ≤ cutoff J (i.val-3) := by
  let k := m-(i.val+1)
  have ord : i.val+1+k=m := by dsimp [k]; omega
  have peak := peak_lower_of_span hJ i ord ((prefix_nonempty_iff_le_cutoff hJ ⟨i.val+1,hi⟩ _).2 span)
  have half := cutoff_double_le hJ i
  have deep : 4 ≤ i.val := by omega
  refine ⟨deep, ?_⟩
  let l := i.val-3
  have hl : l < m := by dsimp [l]; omega
  by_contra! empty
  have hz : prefixSlice J l 1 = ∅ := not_nonempty_iff_eq_empty.mp fun hn =>
    (Nat.not_le_of_lt empty) ((prefix_nonempty_iff_le_cutoff hJ ⟨l,hl⟩ _).1 hn)
  have unit := (prefix_nonempty_iff_le_cutoff hJ ⟨l,hl⟩ 0).2 (Nat.zero_le _)
  have stop := signed_at_first_empty hJ (k := m-l) (by change l+(m-l)=m; omega) unit hz
  rw [signed_one] at stop
  dsimp [l] at stop
  omega

/-- Equation (4.3) with the manuscript's span hypothesis alone supplying
    the lower rows. The variable i is the last variable of the prefix. -/
theorem t10_of_span (hJ : SquareStaircase J) {i : Fin m} (hi : i.val+1 < m)
    (span : cutoff J i.val+2 ≤ cutoff J (i.val+1)) {r b : ℕ} (hr : 1 ≤ r)
    (hrPeak : r ≤ cutoff J (i.val-1)) (hb : b ≤ min r (cutoff J (i.val-2))) :
    let R := prefixRatio J i.val (min (r-1) (cutoff J (i.val-3)-1))
    clippedRankRatio J (i.val-3) r b < prefixRatio J i.val (r-1) + (1+1/R)*(R-1)^2 := by
  obtain ⟨deep,pos⟩ := t10_prefix_indices hJ hi span
  have e₁ : i.val-3+1 = i.val-2 := by omega
  have e₂ : i.val-3+2 = i.val-1 := by omega
  have e₃ : i.val-3+3 = i.val := by omega
  simpa only [e₃] using clippedRankRatio_lt_one_step hJ (l := i.val-3) (r := r) (b := b)
    (by omega) pos hr (e₂ ▸ hrPeak) (e₁ ▸ hb)

/-- The two independent ratio ceilings used by the discrete M4b checker.
Only the correction for the actual side of the fourth cutoff is needed. -/
theorem t10_discrete_ceiling (hJ : SquareStaircase J) {i : Fin m} (hi : i.val+1 < m)
    (span : cutoff J i.val+2 ≤ cutoff J (i.val+1)) {q b : ℕ} (hq : 2 ≤ q)
    (qp : q ≤ cutoff J (i.val-1)) (hb : b ≤ min (q-1) (cutoff J (i.val-2)))
    {V W : ℝ} (upper : prefixRatio J i.val (q-2) ≤ V)
    (fourth : prefixRatio J i.val (cutoff J (i.val-3)-1) ≤ W) :
    clippedRankRatio J (i.val-3) (q-1) b <
      V+max ((1+1/V)*(V-1)^2) (2*(1-1/W)^2) := by
  obtain ⟨deep,pos⟩ := t10_prefix_indices hJ hi span
  let l := i.val-3
  let n := q-2
  let R := prefixRatio J i.val
  have e₁ : l+1=i.val-2 := by dsimp [l]; omega
  have e₂ : l+2=i.val-1 := by dsimp [l]; omega
  have e₃ : l+3=i.val := by dsimp [l]; omega
  have idx : n+1=q-1 := by dsimp [n]; omega
  have rise (t : ℕ) (le : t+1 ≤ cutoff J (i.val-1)) : 1 < R t := by
    simpa only [R,show i.val-1+1=i.val by omega] using
      prefixRatio_gt_one_before_peak hJ (j := i.val-1) (by omega) le
  have pn : 1 < R n := rise n (by omega)
  by_cases past : cutoff J l ≤ n
  · have raw := clippedRankRatio_lt_past_cutoff hJ (l := l) (n := n) (b := b) (by omega) pos past
      (by rw [e₂,idx]; omega) (by rwa [e₁,idx])
    rw [e₃,idx] at raw
    have pr := rise (cutoff J l-1) (by omega)
    have small := one_div_le_one_div_of_le (zero_lt_one.trans pr) fourth
    have bound : 0 ≤ 1-1/R (cutoff J l-1) := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans pr)).mpr pr.le)
    have sq := pow_le_pow_left₀ bound (sub_le_sub_left small 1) 2
    apply raw.trans_le
    exact add_le_add upper ((mul_le_mul_of_nonneg_left sq (by norm_num : (0:ℝ) ≤ 2)).trans (le_max_right ..))
  · have raw := t10_of_span hJ hi span (r := q-1) (by omega) (by omega) hb
    rw [show q-1-1=n by dsimp [n]; omega, min_eq_left (by change n ≤ cutoff J l-1; omega)] at raw
    have pv := zero_lt_one.trans pn
    have inv := one_div_le_one_div_of_le pv upper
    have shape {x : ℝ} (px : 0 < x) : (1+1/x)*(x-1)^2=(x-1)*(x-1/x) := by field_simp; ring
    have bound : (1+1/R n)*(R n-1)^2 ≤ (1+1/V)*(V-1)^2 := by
      rw [shape pv,shape (pv.trans_le upper)]
      exact mul_le_mul (sub_le_sub_right upper _) (sub_le_sub upper inv)
        (sub_nonneg.mpr (((div_le_one pv).mpr pn.le).trans pn.le)) (sub_nonneg.mpr (pn.le.trans upper))
    exact raw.trans_le (add_le_add upper (bound.trans (le_max_left ..)))

end F4Support.SquareMQ
