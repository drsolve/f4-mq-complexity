import F4Proofs.Staircase.ThresholdCompression

namespace F4Support.SquareMQ

open Mono Finset
open scoped Classical
variable {m : ℕ} {J : Set (Mono m)}

/-- A standard divisor supports the threshold at every degree up to its
    prefix degree: truncate its restriction to the requested degree. -/
theorem threshold_of_standard_prefix (hJ : SquareStaircase J) (i : Fin m)
    {v : Mono m} (hs : restrictTo (i.val+1) v ∉ J) {a : ℕ}
    (ha : a ≤ prefixDegree v (i.val+1)) : thresholdAt J i a ≤ v i := by
  let s := restrictTo (i.val+1) v
  let u := s.trunc a
  have hu : u ≤ s := trunc_le _ _
  have level : inLevel (i.val+1) u := fun j hj =>
    Nat.eq_zero_of_le_zero ((restrict_level _ v j hj) ▸ hu j)
  have st : u ∉ J := fun h => hs (hJ.1 _ h _ hu)
  have deg : u.deg = a := by simp [u, s, restrict_degree, min_eq_right ha]
  have cmp := standard_above_threshold hJ level st
  rw [deg] at cmp
  simpa [s, restrictTo] using cmp.trans (hu i)

/-- Theorem 6, Part 1. Every nonquadratic seed starts with zero defect. -/
theorem seed_threshold (hJ : SquareStaircase J) {d : ℕ} {M : Mono m}
    (hd : 3 ≤ d) (hs : Seed J d M) (i : Fin m) :
    thresholdAt J i (prefixDegree M (i.val+1)-2) ≤ M i := by
  rcases hs with h | ⟨g, hg, gd, b, _, _, _, rfl⟩
  · omega
  let s := g.trunc (g.deg-1)
  have le : s ≤ g := trunc_le _ _
  have deg : s.deg = g.deg-1 := by simp [s]
  have st : s ∉ J := by
    intro h
    rw [hg.2 s h le] at deg
    omega
  let x : Mono m := fun j => if j = b then 1 else 0
  have dx : x.deg = 1 := by simp [x, Mono.deg]
  have upper : prefixDegree x (i.val+1) ≤ 1 := by unfold prefixDegree; omega
  change thresholdAt J i (prefixDegree (g+x) (i.val+1)-2) ≤ g i+x i
  rw [prefix_add]
  have cmp := threshold_of_standard_prefix hJ i (standard_restrict hJ st (i.val+1))
    (a := prefixDegree g (i.val+1)+prefixDegree x (i.val+1)-2)
    (by dsimp only [s]; rw [prefix_trunc]; omega)
  exact cmp.trans ((le i).trans (Nat.le_add_right _ _))

/-- Step 2.3. A reduction outside the prefix resets the defect to zero
    once the cofactor has at most two factors inside that prefix. -/
theorem reset_threshold (hJ : SquareStaircase J) {g t q : Mono m} (i : Fin m)
    (outside : ¬ inLevel (i.val+1) g) (ht : Tail J g t) (ne : t ≠ g)
    (small : prefixDegree q (i.val+1) ≤ 2) :
    thresholdAt J i (prefixDegree (t+q) (i.val+1)-2) ≤ (t+q) i := by
  rw [prefix_add]
  apply le_trans _ (Nat.le_add_right (t i) (q i))
  exact threshold_of_standard_prefix hJ i (tail_prefix_standard hJ outside ht ne) (by omega)

end F4Support.SquareMQ
