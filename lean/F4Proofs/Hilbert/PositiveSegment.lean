import F4Proofs.Hilbert.Coefficients
import F4Proofs.Staircase.Reflection

namespace F4Support.SquareMQ
open Mono Finset
open scoped Classical
variable {m : ℕ}

theorem prefix_nonempty_down {J : Set (Mono m)} (hJ : SquareStaircase J)
    {j a b : ℕ} (hb : (prefixSlice J j b).Nonempty) (hle : a ≤ b) :
    (prefixSlice J j a).Nonempty := by
  obtain ⟨v, hv⟩ := hb
  obtain ⟨hd, hs, hl⟩ := mem_prefixSlice.mp hv
  let w := v.trunc a
  have le : w ≤ v := trunc_le _ _
  exact ⟨w, mem_prefixSlice.mpr ⟨by simp [w, hd, min_eq_right hle],
    fun h => hs (hJ.1 w h v le),
    fun i hi => Nat.eq_zero_of_le_zero ((hl i hi) ▸ le i)⟩⟩

theorem prefix_nonempty_up_level {J : Set (Mono m)} {i j d : ℕ} (h : i ≤ j)
    (hi : (prefixSlice J i d).Nonempty) : (prefixSlice J j d).Nonempty := by
  obtain ⟨v, hv⟩ := hi
  obtain ⟨hd, hs, hl⟩ := mem_prefixSlice.mp hv
  exact ⟨v, mem_prefixSlice.mpr ⟨hd, hs, inLevel_mono h hl⟩⟩

/-- Theorem 1(1), agreement with the signed coefficients throughout the
    positive segment, proved directly from the prefix splitting identity. -/
theorem signed_of_nonempty {J : Set (Mono m)} (hJ : SquareStaircase J)
    {j k d : ℕ} (order : j+k=m) (pos : (prefixSlice J j d).Nonempty) :
    signedCoeff m k d = ((prefixSlice J j d).card:ℤ) := by
  induction k generalizing j d with
  | zero =>
    have hj : j = m := by omega
    subst j
    rw [prefix_top, hJ.2.2]; rfl
  | succ k ih =>
    let i : Fin m := ⟨j, by omega⟩
    cases d with
    | zero =>
      rw [prefixHilbert_computed hJ (k+1) j order, iteratedHilbert, signed_zero]; rfl
    | succ d =>
      let A := prefixSlice J (j+1) (d+1)
      let B := prefixSlice J (j+1) d
      have ha : A.Nonempty := prefix_nonempty_up_level (Nat.le_succ j) pos
      have hb : B.Nonempty := prefix_nonempty_down hJ ha (Nat.le_succ _)
      have split := hilbert_prefix_difference hJ i d
      change (prefixSlice J j (d+1)).card = A.card-B.card at split
      have hp := card_pos.mpr pos
      have cmp : B.card ≤ A.card := by omega
      change signedCoeff m k (d+1) - signedCoeff m k d = _
      rw [ih (j := j+1) (by omega) ha, ih (j := j+1) (by omega) hb, split]
      exact (Int.natCast_sub cmp).symm

theorem prefix_nonempty_iff_le_cutoff {J : Set (Mono m)} (hJ : SquareStaircase J)
    (j : Fin m) (d : ℕ) : (prefixSlice J j.val d).Nonempty ↔ d ≤ cutoff J j.val := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨hd, hs, hl⟩ := mem_prefixSlice.mp hv
    have hz : v.suffix j.val = 0 := sum_eq_zero (fun a ha => hl a (mem_filter.mp ha).2)
    simpa [prefixDegree, hz, hd] using standard_prefix_bound hJ hs j.val
  · intro hd
    obtain ⟨r, hs, hl, hr⟩ := cutoff_witnessed hJ j
    exact prefix_nonempty_down hJ ⟨r, mem_prefixSlice.mpr ⟨rfl, hs, hl⟩⟩ (hd.trans hr)

/-- The signed coefficient at the first empty degree is nonpositive,
    including when two consecutive prefix cutoffs coincide. -/
theorem signed_at_first_empty {J : Set (Mono m)} (hJ : SquareStaircase J)
    {j k d : ℕ} (order : j+k=m) (hp : (prefixSlice J j d).Nonempty)
    (hz : prefixSlice J j (d+1) = ∅) : signedCoeff m k (d+1) ≤ 0 := by
  induction k generalizing j d with
  | zero =>
    have eq : j=m := by omega
    subst j
    have he := congrArg Finset.card hz
    rw [prefix_top, hJ.2.2, card_empty] at he
    simp [signedCoeff, he]
  | succ k ih =>
    let i : Fin m := ⟨j, by omega⟩
    have pos := prefix_nonempty_up_level (Nat.le_succ j) hp
    have low := signed_of_nonempty hJ (k := k) (by omega) pos
    change signedCoeff m k (d+1) - signedCoeff m k d ≤ 0
    rw [low]
    by_cases ha : (prefixSlice J (j+1) (d+1)).Nonempty
    · have hi := signed_of_nonempty hJ (k := k) (by omega) ha
      have split := hilbert_prefix_difference hJ i d
      change (prefixSlice J j (d+1)).card = (prefixSlice J (j+1) (d+1)).card -
        (prefixSlice J (j+1) d).card at split
      rw [hz, card_empty] at split
      rw [hi]; exact sub_nonpos.mpr (by exact_mod_cast Nat.sub_eq_zero_iff_le.mp split.symm)
    · have hb := ih (j := j+1) (by omega) pos (not_nonempty_iff_eq_empty.mp ha)
      omega

end F4Support.SquareMQ
