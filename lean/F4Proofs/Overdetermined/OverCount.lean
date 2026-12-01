import F4Proofs.Overdetermined.OverRestriction

namespace F4Support.SquareMQ.Over

open Mono Finset
open scoped Classical

/-- Highest degree of the predicted nonempty prefix slice on j variables. -/
def rowCutoff (s j : ℕ) := (hilbertRow s (s-j)).length-1

theorem cutoff_eq {s : ℕ} {A : Set (Mono s)} (hA : SquareStaircase A) {j : ℕ} (hj : j<s) :
    rowCutoff s j = cutoff A j := by
  unfold rowCutoff
  rw [hilbertRow_correct hA (⟨j,hj⟩ : Fin s) (s-j) (by simp; omega)]
  simp

noncomputable abbrev heights {s : ℕ} (A : Set (Mono s)) (j d : ℕ) := (prefixSlice A j d).card

private theorem positive_zero {s : ℕ} {A : Set (Mono s)} (hA : SquareStaircase A) {j : ℕ}
    (hj : j ≤ s) : heights A j 0 = 1 := by
  rw [heights,prefixHilbert_computed hA (s-j) j (by omega)]
  cases s-j <;> simp [iteratedHilbert]

private theorem split_sum {s : ℕ} {A : Set (Mono s)} (hA : SquareStaircase A) {j : ℕ} (hj : j<s)
    (p : ℕ) (cap : p ≤ cutoff A j) :
    before (heights A j) (p+1) = heights A (j+1) p := by
  induction p with
  | zero => simp [before,positive_zero hA (by omega : j ≤ s),positive_zero hA (by omega : j+1 ≤ s)]
  | succ p ih =>
    have nonempty := (prefix_nonempty_iff_le_cutoff hA ⟨j,hj⟩ (p+1)).2 cap
    have split := hilbert_prefix_difference hA (⟨j,hj⟩ : Fin s) p
    change heights A j (p+1)=heights A (j+1) (p+1)-heights A (j+1) p at split
    have pos : 0 < heights A j (p+1) := card_pos.mpr nonempty
    rw [before,ih (by omega)]
    omega

private theorem before_sum (h : ℕ → ℕ) (d : ℕ) : before h d = ∑ t ∈ range d,h t := by
  induction d with
  | zero => simp [before]
  | succ d ih => rw [before,ih,sum_range_succ]

/-- The path code in the smaller ring lands in a partial sum of its own
Hilbert function. The last exponent is determined by the degree. -/
theorem count_zero {n s : ℕ} (hs : n+1<s) {A : Set (Mono s)} (hA : SquareStaircase A)
    (d : ℕ) : (envelopeSlice (n+1) d (cutoff A) 0).card ≤
      ∑ t ∈ range (min d (cutoff A n)+1),heights A (n+1) t := by
  let H := heights A
  let E := envelopeSlice (n+1) d (cutoff A) 0
  let code (v : Mono (n+1)) := pathRank H (prefixDegree v) (n+1)
  have fits {v : Mono (n+1)} (ve : Envelope (cutoff A) 0 v) {j : ℕ} (hj : j<n+1) :
      pathRank H (prefixDegree v) j < H (j+1) (prefixDegree v j) := by
    apply pathRank_lt
    · have := positive_zero hA (by omega : 1 ≤ s)
      simpa [H,prefixDegree] using this.ge.trans_lt' (by decide : 0<1)
    · exact fun i _ => prefix_mono v (Nat.le_succ _)
    · exact fun i hi => (split_sum hA (by omega : i+1<s) _ (by simpa using ve (i+1) (by omega))).le
  have bound {v} (hv : v ∈ E) : code v < before (H (n+1)) (min d (cutoff A n)+1) := by
    obtain ⟨vd,ve⟩ := mem_filter.mp hv
    have deg := mem_degSlice.mp vd
    have cap := ve n (by omega)
    have tot : prefixDegree v n ≤ d := deg ▸ Nat.sub_le v.deg (v.suffix n)
    have next := before_mono (Nat.succ_le_succ (le_min tot (by simpa using cap))) (H (n+1))
    exact ((Nat.add_lt_add_left (fits ve (j := n) (by omega)) _)).trans_le next
  have inj : Set.InjOn code E := by
    intro v hv w hw eq
    obtain ⟨vd,ve⟩ := mem_filter.mp hv
    obtain ⟨wd,we⟩ := mem_filter.mp hw
    have ed := (mem_degSlice.mp vd).trans (mem_degSlice.mp wd).symm
    have ep := pathRank_injective_prefix (fun i hi => fits ve hi) (fun i hi => fits we hi) eq
    apply eq_of_suffix_eq
    intro i
    by_cases hi : i<n+1
    · have he := ep i hi
      change v.deg-v.suffix i=w.deg-w.suffix i at he
      have := v.suffix_le_deg i; have := w.suffix_le_deg i; omega
    · rw [v.suffix_of_le (by omega),w.suffix_of_le (by omega)]
  rw [← before_sum]
  calc
    E.card = (E.image code).card := (card_image_of_injOn inj).symm
    _ ≤ (range (before (H (n+1)) (min d (cutoff A n)+1))).card := by
      apply card_le_card
      intro i hi
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (bound hv)
    _ = _ := card_range _


theorem count_two {m s d : ℕ} (hm : 0<m) (hs : m<s) {A : Set (Mono s)} (hA : SquareStaircase A)
    (hd : 2≤d) : (envelopeSlice m d (cutoff A) 2).card ≤
      (m+1).choose 2 * ∑ t ∈ range (min (d-2) (cutoff A (m-1))+1), heights A m t := by
  obtain _ | n := m
  · omega
  apply (card_envelope_slack (cutoff A) hd).trans
  simpa using Nat.mul_le_mul_left ((n+1+1).choose 2) (count_zero hs hA (d-2))

/-- Division of the signed polynomial by 1-z telescopes through the last
degree retained in the sum. -/
theorem sum_coefficient {s m u : ℕ} (hs : m<s) {A : Set (Mono s)} (hA : SquareStaircase A)
    (cap : u ≤ cutoff A m) : ((∑ t ∈ range (u+1), heights A m t : ℕ) : ℤ) =
      signedCoeff s (s-m-1) u := by
  induction u with
  | zero => simp [positive_zero hA (by omega : m ≤ s)]
  | succ u ih =>
    rw [sum_range_succ, Nat.cast_add,ih (by omega)]
    have here := signed_of_nonempty hA (show m+(s-m-1+1)=s by omega)
      ((prefix_nonempty_iff_le_cutoff hA (⟨m,hs⟩ : Fin s) (u+1)).2 cap)
    change signedCoeff s (s-m-1) (u+1) - signedCoeff s (s-m-1) u =
      (heights A m (u+1) : ℤ) at here
    omega

end F4Support.SquareMQ.Over
