import Std.Tactic

namespace F4Support.SquareMQ

/-- Sum of the sizes of all blocks preceding block s. -/
def before (h : Nat → Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => before h s + h s

theorem before_mono {a b : Nat} (hab : a ≤ b) (h : Nat → Nat) :
    before h a ≤ before h b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [before]; omega

/-- A position strictly inside a nonempty block determines its block index. -/
private theorem block_unique {h : Nat → Nat} {a b i k : Nat}
    (hi : i < h a) (hk : k < h b) (eq : before h a + i = before h b + k) : a = b := by
  by_cases ne : a = b
  · exact ne
  rcases Nat.lt_or_gt_of_ne ne with hab | hba
  · have := before_mono (Nat.succ_le_of_lt hab) h
    simp only [before] at this
    omega
  · have := before_mono (Nat.succ_le_of_lt hba) h
    simp only [before] at this
    omega

/-- Number the prefixes of a path using the Hilbert slices as block sizes.
    p j is the total degree of the first j variables. -/
def pathRank (H : Nat → Nat → Nat) (p : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => before (H (j+1)) (p j) + pathRank H p j

/-- The positive prefix splitting identity is needed only at the totals of
    the path being counted. No smooth interpolation enters this estimate. -/
theorem pathRank_lt {H : Nat → Nat → Nat} {p : Nat → Nat} {j : Nat}
    (base : 0 < H 1 (p 0))
    (inc : ∀ i, i < j → p i ≤ p (i+1))
    (split : ∀ i, i < j →
      before (H (i+1)) (p (i+1) + 1) ≤ H (i+2) (p (i+1))) :
    pathRank H p j < H (j+1) (p j) := by
  induction j with
  | zero => exact base
  | succ j ih =>
    have hr := ih (fun i hi => inc i (by omega)) (fun i hi => split i (by omega))
    have hb := before_mono (Nat.succ_le_succ (inc j (by omega))) (H (j+1))
    have hs := split j (by omega)
    change before (H (j+1)) (p j) + H (j+1) (p j) ≤ _ at hb
    change before (H (j+1)) (p j) + pathRank H p j < _
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr _) (Nat.le_trans hb hs)

/-- Equal codes determine all preceding totals, even when the top total is
    larger than the cutoff in the last variable. -/
theorem pathRank_injective_prefix {H : Nat → Nat → Nat} {p q : Nat → Nat} {j : Nat}
    (hp : ∀ i, i < j → pathRank H p i < H (i+1) (p i))
    (hq : ∀ i, i < j → pathRank H q i < H (i+1) (q i))
    (he : pathRank H p j = pathRank H q j) : ∀ i, i < j → p i = q i := by
  induction j with
  | zero => omega
  | succ j ih =>
    change before (H (j+1)) (p j) + pathRank H p j =
      before (H (j+1)) (q j) + pathRank H q j at he
    have hj := block_unique (hp j (by omega)) (hq j (by omega)) he
    rw [hj] at he
    intro i hi
    by_cases hij : i = j
    · simpa [hij] using hj
    · exact ih (fun k hk => hp k (by omega)) (fun k hk => hq k (by omega))
        (Nat.add_left_cancel he) i (by omega)

end F4Support.SquareMQ
