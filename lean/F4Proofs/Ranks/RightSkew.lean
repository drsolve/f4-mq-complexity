import F4Proofs.Ranks.RatioComparison
import F4Proofs.Mirror.MirrorIndex
import F4Proofs.Staircase.LastBound

namespace F4Support.SquareMQ

open Mono Finset
open scoped Classical

/-- Reflection bounds the cutoff of every proper prefix by half the dimension. -/
theorem cutoff_double_le {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) : 2 * cutoff J i.val ≤ m := by
  cases m with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨v, hv, hl, hd⟩ := cutoff_witnessed hJ i
    have last := standard_last_power hJ hv
    rw [hl (Fin.last n) (by simp; omega)] at last
    omega

/-- Strict right skewness of the positive prefix Hilbert row (Theorem 5).
    The first degree in the comparison lies strictly after the peak. -/
theorem mirrorIndex_succ_lt {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) {e : ℕ} (afterPeak : cutoff J i.val < e)
    (alive : (prefixSlice J (i.val+1) (e+1)).Nonempty) :
    mirrorIndex J i (e+1) < mirrorIndex J i e := by
  let D := cutoff J i.val
  let k := m-(i.val+1)
  have order : i.val+1+k=m := by dsimp [k]; omega
  let H := fun t => ((prefixSlice J (i.val+1) t).card : ℝ)
  let P := mirrorIndex J i
  have pos (t) (ht : t ≤ e+1) : 0 < H t := by
    dsimp [H]
    exact_mod_cast card_pos.mpr (prefix_nonempty_down hJ alive ht)
  have covers (a) : H a ≤ H (P a) := by
    dsimp [H, P]; exact_mod_cast height_at_mirror J i a
  have first (a b) (h : H a ≤ H b) : P a ≤ b := by
    dsimp [H] at h
    exact Nat.find_min' _ (show (prefixSlice J (i.val+1) a).card ≤
      (prefixSlice J (i.val+1) b).card by exact_mod_cast h)
  have rising (a b : ℕ) (hab : a ≤ b) (hb : b ≤ D) : H a ≤ H b := by
    induction b with
    | zero => have : a = 0 := by omega
              subst a; rfl
    | succ b ih =>
      by_cases heq : a = b+1
      · rw [heq]
      have prev := ih (by omega) (by omega)
      have hpos := card_pos.mpr ((prefix_nonempty_iff_le_cutoff hJ i _).2 hb)
      have diff := hilbert_prefix_difference hJ i b
      exact prev.trans (by dsimp [H]; exact_mod_cast (show (prefixSlice J (i.val+1) b).card ≤
        (prefixSlice J (i.val+1) (b+1)).card by omega))
  have recH (t : ℕ) (ht : 0 < t) (ht' : t ≤ e) :
      ((t:ℝ)+1)*(H (t+1)/H t) + ((m:ℝ)+k+1-t)*(H (t-1)/H t) = (m:ℝ)-k := by
    obtain _ | s := t
    · omega
    have eq := hilbert_ratio_recurrence hJ order (t := s)
      (prefix_nonempty_down hJ alive (by omega))
    change ((s:ℝ)+2)*(H (s+2)/H (s+1)) + ((m:ℝ)+k-s)*(H s/H (s+1)) = _ at eq
    push_cast
    convert eq using 1
    ring
  have twoD := cutoff_double_le hJ i
  change 2*D ≤ m at twoD
  change D < e at afterPeak
  obtain ⟨v, hv⟩ := alive
  obtain ⟨vd, vs, _⟩ := mem_prefixSlice.mp hv
  obtain ⟨u, hu, hm⟩ := mem_biUnion.mp ((mem_allStandard hJ).2 vs)
  have de := mem_degSlice.mp (mem_filter.mp hm).1
  have := mem_range.mp hu
  have em : e < m := by omega
  have ppos (a : ℕ) (ha : D < a) (ha' : a ≤ e) : 0 < P a := by
    obtain _ | s := a
    · omega
    have two := no_interior_one hJ order (t := s) (by omega)
      (prefix_nonempty_down hJ ⟨v,hv⟩ (by omega))
    have zeroH : (prefixSlice J (i.val+1) 0).card = 1 := by
      rw [prefixHilbert_computed hJ k _ order]
      cases k <;> simp [iteratedHilbert]
    by_contra! hz
    have eq : P (s+1) = 0 := by omega
    have cmp := covers (s+1)
    rw [eq] at cmp
    change ((prefixSlice J _ _).card:ℝ) ≤ ((prefixSlice J _ 0).card:ℝ) at cmp
    rw [zeroH] at cmp
    exact_mod_cast (show ¬ (prefixSlice J (i.val+1) (s+1)).card ≤ 1 by omega) (by exact_mod_cast cmp)
  -- Convert the ratio inequality back into a strict move of the first index.
  have dropP (a : ℕ) (ha : D < a) (ha' : a ≤ e) (hp : P a ≤ D)
      (r : H (a+1)/H a ≤ H (P a-1)/H (P a)) : P (a+1) < P a := by
    have cmp := (div_le_div_iff₀ (pos a (by omega)) (pos (P a) (by omega))).1 r
    have prod := mul_le_mul_of_nonneg_left (covers a) (pos (P a-1) (by omega)).le
    have le := le_of_mul_le_mul_right (cmp.trans prod) (pos (P a) (by omega))
    have idx := first _ _ le
    have := ppos a ha ha'
    omega
  have peak : H (D+1) ≤ H D := by
    have empty : prefixSlice J i.val (D+1) = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      intro h
      have z := (prefix_nonempty_iff_le_cutoff hJ i _).1 h
      change D+1 ≤ D at z; omega
    have diff := hilbert_prefix_difference hJ i D
    rw [empty, card_empty] at diff
    dsimp [H]; exact_mod_cast Nat.sub_eq_zero_iff_le.mp diff.symm
  -- At each degree retain both the index sum and the ratio for the next step.
  have inv (a : ℕ) (start : D+1 ≤ a) (stop : a ≤ e) :
      P a ≤ D ∧ a+P a ≤ m+k ∧ H (a+1)/H a ≤ H (P a-1)/H (P a) := by
    have advance (a : ℕ) (ha : D < a) (he : a ≤ e) (hp : P a ≤ D)
        (sum : a+P a ≤ m+k)
        (A : H (P a+1)/H (P a) ≤ H (a-1)/H a)
        (B : (m:ℝ)-k ≤ ((m:ℝ)+k+2)*(H (P a+1)/H (P a))) :=
      coupled_ratio_step (recH a (by omega) he)
        (recH (P a) (ppos a ha he) (by omega)) A B
        (by exact_mod_cast sum) (by positivity) (by positivity)
    have unitB (a : ℕ) (hp : P a < D) :
        (m:ℝ)-k ≤ ((m:ℝ)+k+2)*(H (P a+1)/H (P a)) := by
      have one : 1 ≤ H (P a+1)/H (P a) := (one_le_div (pos _ (by omega))).2
        (rising _ _ (by omega) (by omega))
      have cmp := mul_le_mul_of_nonneg_left one (show 0 ≤ (m:ℝ)+k+2 by positivity)
      linarith
    induction a, start using Nat.le_induction with
    | base =>
      let p := P (D+1)
      have bound : p ≤ D := first _ _ peak
      have pp : 0 < p := ppos _ (by omega) stop
      have sum : D+1+p ≤ m+k := by
        by_contra! bad
        have top : i.val+1 = m := by omega
        have even : m = 2*D := by omega
        have symmetry : H (D+1) = H (D-1) := by
          dsimp [H]; rw [top, prefix_top, prefix_top, hJ.2.2, hJ.2.2,
            ← Nat.choose_symm (show D+1 ≤ m by omega)]
          congr 2
          omega
        have := first _ _ symmetry.le
        change p ≤ D-1 at this
        omega
      refine ⟨bound, sum, advance _ (by omega) stop bound sum ?_ ?_⟩
      · simp only [Nat.add_sub_cancel]
        apply (div_le_div_iff₀ (pos p (by omega)) (pos (D+1) (by omega))).2
        by_cases eq : p = D
        · change H (p+1)*H (D+1) ≤ H D*H p
          rw [eq]; exact mul_le_mul peak peak (pos _ (by omega)).le (pos _ (by omega)).le
        · exact mul_le_mul (rising (p+1) D (by omega) le_rfl) (covers (D+1))
            (pos _ (by omega)).le (pos _ (by omega)).le
      · by_cases eq : p = D
        · change _ ≤ _ * (H (p+1)/H p)
          rw [eq]
          have cmp : H (D-1) ≤ H (D+1) := by
            by_contra! h
            have hh : p ≤ D-1 := first _ _ h.le
            omega
          have r := recH D (by omega) (by omega)
          have le := div_le_div_of_nonneg_right cmp (pos D (by omega)).le
          have prod := mul_le_mul_of_nonneg_left le (show 0 ≤ (m:ℝ)+k+1-D by
            have : (D:ℝ) ≤ m := by exact_mod_cast (show D ≤ m by omega)
            linarith)
          linarith only [r, prod]
        · exact unitB _ (by change p < D; omega)
    | succ a ha ih =>
      obtain ⟨bound, sum, ratio⟩ := ih (by omega)
      have drop := dropP a (by omega) (by omega) bound ratio
      have sum' : a+1+P (a+1) ≤ m+k := by omega
      refine ⟨by omega, sum', advance _ (by omega) stop (by omega) sum' ?_ (unitB _ (by omega))⟩
      simp only [Nat.add_sub_cancel]
      by_cases adj : P (a+1)+1 = P a
      · have eq : P (a+1) = P a-1 := by omega
        rw [adj, eq]
        exact (div_le_div_iff₀ (pos _ (by omega)) (pos _ (by omega))).2 (by
          have r := (div_le_div_iff₀ (pos a (by omega)) (pos (P a) (by omega))).1 ratio
          linarith only [r])
      · apply (div_le_div_iff₀ (pos _ (by omega)) (pos _ (by omega))).2
        have lt : H (P a-1) < H a := by
          by_contra! h
          have := first _ _ h
          omega
        exact mul_le_mul ((rising _ _ (show P (a+1)+1 ≤ P a-1 by omega) (by omega)).trans lt.le)
          (covers (a+1)) (pos _ (by omega)).le (pos _ (by omega)).le
  obtain ⟨bound, _, ratio⟩ := inv e (by omega) le_rfl
  exact dropP _ afterPeak le_rfl bound ratio

/-- Summing the threshold increments from y+1 through a never uses a
    two-unit rise at the first degree after the peak. -/
theorem threshold_rise {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) {y a : ℕ} (hy : cutoff J i.val < y) (hya : y ≤ a)
    (alive : (prefixSlice J (i.val+1) a).Nonempty) :
    thresholdAt J i y + 2*(a-y) ≤ thresholdAt J i a := by
  induction a, hya using Nat.le_induction with
  | base => simp
  | succ a ha ih =>
    have prev := ih (prefix_nonempty_down hJ alive (Nat.le_succ a))
    have drop := mirrorIndex_succ_lt hJ i (by omega : cutoff J i.val < a) alive
    have bound : mirrorIndex J i a ≤ a := Nat.find_min' _ le_rfl
    unfold thresholdAt at *
    omega

end F4Support.SquareMQ
