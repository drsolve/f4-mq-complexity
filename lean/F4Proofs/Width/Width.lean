import F4Proofs.Hilbert.Shift

namespace F4Support.SquareMQ

open Mono Finset
open scoped Classical

/-- The disjoint degree slices contain every standard monomial. -/
noncomputable def allStandard {m : ℕ} (J : Set (Mono m)) : Finset (Mono m) :=
  (range (m+1)).biUnion (standardSlice J)

theorem mem_allStandard {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    {v : Mono m} : v ∈ allStandard J ↔ v ∉ J := by
  constructor
  · intro h
    obtain ⟨_, _, hs⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hs).2
  · intro hv
    have hs : v ∈ standardSlice J v.deg := mem_filter.mpr ⟨mem_degSlice.mpr rfl, hv⟩
    have hc := card_pos.mpr ⟨v, hs⟩
    rw [hJ.2.2] at hc
    have hd : v.deg ≤ m := by
      by_contra! hlt
      rw [Nat.choose_eq_zero_of_lt hlt] at hc
      omega
    exact mem_biUnion.mpr ⟨v.deg, mem_range.mpr (by omega), hs⟩

theorem card_allStandard_le {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J) :
    (allStandard J).card ≤ 2^m := by
  calc
    _ ≤ ∑ i ∈ range (m+1), (standardSlice J i).card := Finset.card_biUnion_le
    _ = _ := by simp_rw [hJ.2.2]; exact Nat.sum_range_choose m

private def firstVariable (m : ℕ) : Mono (m+1) := fun i => if i = 0 then 1 else 0

private theorem first_standard {m : ℕ} {J : Set (Mono (m+1))} (hJ : SquareStaircase J) :
    firstVariable m ∈ allStandard J := by
  have hd : (firstVariable m).deg = 1 := by simp [firstVariable, Mono.deg]
  have he : standardSlice J 1 = degSlice (m+1) 1 := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    change (degSlice (m+1) 1).card ≤ (standardSlice J 1).card
    rw [card_degSlice, hJ.2.2]; simp
  have hs : firstVariable m ∈ standardSlice J 1 := he ▸ mem_degSlice.mpr hd
  exact mem_biUnion.mpr ⟨1, mem_range.mpr (by omega), hs⟩

/-- A direct version of Theorem 4 for the actual staircase. Shifting indices
    injects an envelope of fixed degree into the standard monomials. Its image
    omits the first variable, so the inequality is strict. -/
theorem square_envelope_zero {m : ℕ} {J : Set (Mono (m+1))} {D : ℕ → ℕ}
    (hJ : SquareStaircase J) (hw : Witnessed J D) (d : ℕ) :
    (envelopeSlice (m+1) d D 0).card < 2 ^ (m+1) := by
  let E := envelopeSlice (m+1) d D 0
  have incl : E.image shift ⊆ (allStandard J).erase (firstVariable m) := by
    intro b hb
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
    refine mem_erase.mpr ⟨?_, (mem_allStandard hJ).2 (shift_standard hJ hw (mem_filter.mp hv).2)⟩
    intro he
    have h0 := congrFun he 0
    simp [shift, firstVariable] at h0
  have hinj : Set.InjOn (shift (m := m)) (E : Set (Mono (m+1))) := by
    intro v hv w hw eq
    exact shift_injective_at_degree
      ((mem_degSlice.mp (mem_filter.mp hv).1).trans (mem_degSlice.mp (mem_filter.mp hw).1).symm) eq
  calc
    E.card = (E.image shift).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := card_le_card incl
    _ < (allStandard J).card := card_erase_lt_of_mem (first_standard hJ)
    _ ≤ _ := card_allStandard_le hJ

theorem square_envelope_two {m : ℕ} {J : Set (Mono (m+1))} {D : ℕ → ℕ}
    (hJ : SquareStaircase J) (hw : Witnessed J D) {d : ℕ} (hd : 2 ≤ d) :
    (envelopeSlice (m+1) d D 2).card < (m+2).choose 2 * 2 ^ (m+1) := by
  have hs := card_envelope_slack (m := m+1) D hd
  have he : m+1+2-1 = m+2 := by omega
  rw [he] at hs
  exact lt_of_le_of_lt hs (Nat.mul_lt_mul_of_pos_left
    (square_envelope_zero hJ hw (d-2)) (Nat.choose_pos (by omega)))

end F4Support.SquareMQ
