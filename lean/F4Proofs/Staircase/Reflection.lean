import F4Proofs.Ranks.RankCriterion

namespace F4Support.SquareMQ
open Mono Finset
open scoped Classical
variable {m : ℕ}

theorem string_degree (k : Fin m) (v : Mono m) (a : ℕ) :
    (lastString k v a).deg = v.deg+a := by
  induction a with
  | zero => simp [lastString]
  | succ a ih => rw [lastString, deg_timesVar, ih]; omega

theorem string_injective (k : Fin m) (a : ℕ) :
    Function.Injective (fun v => lastString k v a) := by
  intro v w h
  funext i
  have hi := congrFun h i
  simp only [string_apply] at hi
  exact Nat.add_right_cancel hi

/-- Multiplication by a power of the last variable has full rank on every
    standard prefix. This version gives the surviving monomials themselves. -/
theorem string_standard_iff {J : Set (Mono m)} (hJ : SquareStaircase J) {k : Fin m}
    {s : Mono m} (hs : s ∉ J) (hl : inLevel (k.val+1) s) (a : ℕ) :
    lastString k s a ∉ J ↔
      potential J s (k.val+1) < (prefixSlice J (k.val+1) (s.deg+a)).card := by
  constructor
  · intro h
    have hr := rank_lt_card (string_level a hl) h
    rwa [rank_eq_potential hJ (by omega) _ (string_level a hl) h,
      string_potential, string_degree] at hr
  · intro h block
    have hb := (blocked_string hJ hs hl a block).1
    rw [string_degree] at hb
    omega

theorem reflection_of_equal_slices {J : Set (Mono m)} (hJ : SquareStaircase J)
    (k : Fin m) (d a : ℕ)
    (hdim : (prefixSlice J (k.val+1) d).card = (prefixSlice J (k.val+1) (d+a)).card) :
    prefixSlice J (k.val+1) (d+a) =
      (prefixSlice J (k.val+1) d).image (fun s => lastString k s a) := by
  symm
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨s, hm, rfl⟩ := mem_image.mp hv
    obtain ⟨hsd, hs, hl⟩ := mem_prefixSlice.mp hm
    have hr := rank_lt_card hl hs
    rw [rank_eq_potential hJ (by omega) s hl hs, hsd, hdim] at hr
    refine mem_prefixSlice.mpr ⟨by rw [string_degree, hsd],
      (string_standard_iff hJ hs hl a).2 (by simpa [hsd] using hr), string_level a hl⟩
  · rw [card_image_of_injective _ (string_injective k a), hdim]

theorem prefix_top (J : Set (Mono m)) (d : ℕ) : prefixSlice J m d = standardSlice J d := by
  ext v
  simp [prefixSlice, inLevel_top]

/-- Proposition 3(2), reflection of the full square Hilbert staircase. -/
theorem square_reflection {J : Set (Mono (m+1))} (hJ : SquareStaircase J)
    (d : ℕ) (hd : d ≤ m+1) (hu : m+1 ≤ 2*d) :
    standardSlice J d = (standardSlice J (m+1-d)).image
      (fun s => lastString (Fin.last m) s (2*d-(m+1))) := by
  have eq : (m+1-d) + (2*d-(m+1)) = d := by omega
  have H := reflection_of_equal_slices hJ (Fin.last m) (m+1-d) (2*d-(m+1))
  simp only [Fin.val_last, prefix_top, eq] at H
  exact H (by rw [hJ.2.2, hJ.2.2, Nat.choose_symm hd])

end F4Support.SquareMQ
