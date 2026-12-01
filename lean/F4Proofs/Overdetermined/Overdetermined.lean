import F4Proofs.Overdetermined.OverLift
import F4Proofs.Overdetermined.OverEnvelope
import F4Proofs.Overdetermined.OverCount
import F4Proofs.Overdetermined.OverPeak

namespace F4Support.SquareMQ.Over

open Mono Finset
open scoped Classical

/-- The two staircase hypotheses of the overdetermined corollary. The
positive row truncates the signed coefficients at the first nonpositive term. -/
def Staircase (s : ℕ) {m : ℕ} (J : Set (Mono m)) : Prop :=
  Up J ∧ AlmostRevlex J ∧ ∀ t, (standardSlice J t).card = positiveRow s (s-m) t

noncomputable def hilbertPeak (s m : ℕ) :=
  (range (rowCutoff s m+1)).sup (positiveRow s (s-m))

/-- The ambient model is constructed from the coefficient rows; it is not
an input needed from the polynomial system. -/
theorem ambient {m s : ℕ} (hs : m<s) {J : Set (Mono m)} (hJ : Staircase s J) :
    ∃ A : Set (Mono s), SquareStaircase A ∧ J=restrictIdeal hs.le A := by
  obtain ⟨A,hA⟩ := square_exists s
  exact ⟨A,hA,identify hs.le hA hJ.1 hJ.2.1 (fun d => (hJ.2.2 d).trans (row_eq_iterated ..))⟩

private theorem prefix_row {s : ℕ} {A : Set (Mono s)} (hA : SquareStaircase A) {m : ℕ}
    (hs : m ≤ s) (t : ℕ) : heights A m t = positiveRow s (s-m) t :=
  (prefixHilbert_computed hA (s-m) m (by omega) t).trans (row_eq_iterated ..).symm

/-- The cutoff of the executable row is exactly the support endpoint of
the positive-truncated Hilbert series. -/
theorem positive_iff_cutoff {m s : ℕ} (hs : m<s) (t : ℕ) :
    0 < positiveRow s (s-m) t ↔ t ≤ rowCutoff s m := by
  obtain ⟨A,hA⟩ := square_exists s
  rw [← prefix_row hA hs.le,cutoff_eq hA hs]
  exact Finset.card_pos.trans (prefix_nonempty_iff_le_cutoff hA ⟨m,hs⟩ t)

/-- The finite Hilbert peak is attained and dominates the entire series. -/
theorem hilbertPeak_spec {m s : ℕ} (hs : m<s) :
    (∀ t, positiveRow s (s-m) t ≤ hilbertPeak s m) ∧
    ∃ t ≤ rowCutoff s m, positiveRow s (s-m) t = hilbertPeak s m := by
  unfold hilbertPeak
  constructor
  · intro t
    by_cases hit : t ≤ rowCutoff s m
    · exact Finset.le_sup (f := positiveRow s (s-m)) (mem_range.mpr (by omega))
    · have zero := mt (positive_iff_cutoff hs t).mp hit
      exact (Nat.eq_zero_of_not_pos zero) ▸ Nat.zero_le _
  · obtain ⟨t,ht,eq⟩ := Finset.exists_mem_eq_sup (range (rowCutoff s m+1))
      (show (range (rowCutoff s m+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩)
      (positiveRow s (s-m))
    exact ⟨t,by have := mem_range.mp ht; omega,eq.symm⟩

private theorem caps {s : ℕ} {A : Set (Mono s)} (hA : SquareStaircase A) {m : ℕ}
    (hs : m<s) : cutoff A (m-1) ≤ cutoff A m := by
  have prev : m-1<s := by omega
  have pos := (prefix_nonempty_iff_le_cutoff hA ⟨m-1,prev⟩ _).2 (le_refl (cutoff A (m-1)))
  exact (prefix_nonempty_iff_le_cutoff hA ⟨m,hs⟩ _).1 (prefix_nonempty_up_level (Nat.sub_le m 1) pos)

private theorem bounded {m s : ℕ} (hs : m<s) {A : Set (Mono s)} (hA : SquareStaircase A)
    {v : Mono m} (vs : v ∉ restrictIdeal hs.le A) : v.deg ≤ rowCutoff s m := by
  rw [cutoff_eq hA hs]
  apply (prefix_nonempty_iff_le_cutoff hA ⟨m,hs⟩ _).1
  exact ⟨extend hs.le v,mem_prefixSlice.mpr ⟨extend_deg hs.le v,vs,extend_level hs.le v⟩⟩

/-- The degree-wise reachability and envelope bounds, together with the
signed coefficient identity. -/
theorem reach_bound {s m d : ℕ} (hm : 2≤m) (hs : m<s) {J : Set (Mono m)}
    (hJ : Staircase s J) (hd : 2≤d) :
    let u := min (d-2) (rowCutoff s (m-1))
    let total := ∑ t ∈ range (u+1),positiveRow s (s-m) t
    (reachableSlice J d).card ≤ (envelopeSlice m d (rowCutoff s) 2).card ∧
    (envelopeSlice m d (rowCutoff s) 2).card ≤ (m+1).choose 2 * total ∧
    (total:ℤ) = signedCoeff s (s-m-1) u := by
  obtain ⟨A,hA,same⟩ := ambient hs hJ
  have env : envelopeSlice m d (rowCutoff s) 2=envelopeSlice m d (cutoff A) 2 := by
    ext v
    simp only [envelopeSlice,mem_filter]
    have iff : Envelope (rowCutoff s) 2 v ↔ Envelope (cutoff A) 2 v := by
      constructor <;> intro e j hj <;> simpa only [cutoff_eq hA (show j<s by omega)] using e j hj
    rw [iff]
  dsimp only
  rw [env,cutoff_eq hA (show m-1<s by omega)]
  refine ⟨card_le_card ?_,?_,?_⟩
  · intro v hv
    have hr := mem_reachableSlice.mp hv
    exact mem_filter.mpr ⟨mem_degSlice.mpr (reach_degree hr),reach_envelope hs.le hA (same ▸ hr) hd⟩
  · simpa only [prefix_row hA hs.le] using count_two (by omega : 0<m) hs hA hd
  · simpa only [prefix_row hA hs.le] using sum_coefficient hs hA
      ((min_le_right (d-2) (cutoff A (m-1))).trans (caps hA hs))

/-- All inequalities of the degree-wise F4 bound, together with the
signed coefficient identity. -/
theorem degree_bound {s m d : ℕ} (hm : 2≤m) (hs : m<s) {G : Pairs.GMUpdate m}
    (hJ : Staircase s G.J) {C : Finset (Mono m)} (round : RoundColumns G d C) (hd : 2≤d) :
    let u := min (d-2) (rowCutoff s (m-1))
    let total := ∑ t ∈ range (u+1),positiveRow s (s-m) t
    C.card ≤ (reachableSlice G.J d).card ∧
    (reachableSlice G.J d).card ≤ (envelopeSlice m d (rowCutoff s) 2).card ∧
    (envelopeSlice m d (rowCutoff s) 2).card ≤ (m+1).choose 2 * total ∧
    (total:ℤ) = signedCoeff s (s-m-1) u := by
  exact ⟨card_le_card (roundColumns_subset_reachable round),reach_bound hm hs hJ hd⟩

theorem vanishing {m s d : ℕ} (hs : m<s) {J : Set (Mono m)} (hJ : Staircase s J)
    (high : rowCutoff s m+2<d) : reachableSlice J d=∅ := by
  obtain ⟨A,hA,rfl⟩ := ambient hs hJ
  exact empty_above (fun _ => bounded hs hA) high

/-- The finite maximum covers all degrees in the statement, including
the empty rounds above the cutoff. -/
theorem le_peak {m s d : ℕ} (hs : m<s) {J : Set (Mono m)} (hJ : Staircase s J) (hd : 2≤d) :
    (reachableSlice J d).card ≤ reachPeak J (rowCutoff s m) := by
  by_cases cap : d ≤ rowCutoff s m+2
  · have inRange : d-2 ∈ range (rowCutoff s m+1) := mem_range.mpr (by omega)
    simpa only [reachPeak,Nat.sub_add_cancel hd] using
      (Finset.le_sup (f := fun e => (reachableSlice J (e+2)).card) inRange)
  · simp [vanishing hs hJ (by omega : rowCutoff s m+2<d)]

theorem cutoff_bounds {m s : ℕ} (hs : m<s) :
    rowCutoff s (m-1) ≤ rowCutoff s m ∧ rowCutoff s m ≤ s := by
  obtain ⟨A,hA⟩ := square_exists s
  rw [cutoff_eq hA hs,cutoff_eq hA (by omega : m-1<s)]
  refine ⟨caps hA hs,?_⟩
  obtain ⟨w,hw⟩ := (prefix_nonempty_iff_le_cutoff hA (⟨m,hs⟩ : Fin s) _).2 (le_refl (cutoff A m))
  obtain ⟨wd,ws,_⟩ := mem_prefixSlice.mp hw
  have pos := Finset.card_pos.mpr ⟨w,standard_mem.mpr ⟨wd,ws⟩⟩
  rw [hA.2.2] at pos
  by_contra! bad
  simp [Nat.choose_eq_zero_of_lt bad] at pos

/-- Both peak inequalities. The lower estimate is cross-multiplied to avoid
rounding and division conventions. The previous theorem bounds the support. -/
theorem peak_bounds {m s : ℕ} (hm : 2≤m) (hs : m<s) {J : Set (Mono m)} (hJ : Staircase s J) :
    let D := rowCutoff s m
    let P := hilbertPeak s m
    P ≤ (D+1)*reachPeak J D ∧
      reachPeak J D ≤ (m+1).choose 2 * (rowCutoff s (m-1)+1) * P := by
  obtain _ | n := m
  · omega
  obtain ⟨A,hA,same⟩ := ambient hs hJ
  let m := n+1
  have row (t) := hJ.2.2 t
  constructor
  · unfold hilbertPeak
    apply Finset.sup_le
    intro t _
    rw [← row,same]
    exact chain_lower (by omega : 0<n) hs.le hA (fun _ => bounded hs hA) _
  · unfold reachPeak
    apply Finset.sup_le
    intro e _
    have incl : reachableSlice J (e+2) ⊆ envelopeSlice m (e+2) (cutoff A) 2 := by
      intro v hv
      have hr := mem_reachableSlice.mp hv
      exact mem_filter.mpr ⟨mem_degSlice.mpr (reach_degree hr),reach_envelope hs.le hA (same ▸ hr) (by omega)⟩
    have b := count_two (by dsimp [m]; omega : 0<m) hs hA (by omega : 2≤e+2)
    apply ((card_le_card incl).trans b).trans
    have cap := caps hA hs
    let u := min (e+2-2) (cutoff A (m-1))
    have sc : (∑ t ∈ range (u+1), heights A m t) ≤ (rowCutoff s (m-1)+1)*hilbertPeak s m := by
      calc
        _ ≤ ∑ _ ∈ range (u+1),hilbertPeak s m := by
          apply sum_le_sum
          intro t ht
          rw [prefix_row hA hs.le]
          apply le_sup (f := positiveRow s (s-m))
          apply mem_range.mpr
          rw [cutoff_eq hA hs]
          have := mem_range.mp ht
          dsimp [u,m] at *
          omega
        _ = (u+1)*hilbertPeak s m := by simp
        _ ≤ _ := by
          rw [cutoff_eq hA (show m-1<s by dsimp [m]; omega)]
          apply Nat.mul_le_mul_right
          exact Nat.succ_le_succ (min_le_right ..)
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left ((m+1).choose 2) sc

theorem peak_attained {m : ℕ} (J : Set (Mono m)) (D : ℕ) :
    ∃ d, 2≤d ∧ d≤D+2 ∧ (reachableSlice J d).card=reachPeak J D := by
  obtain ⟨e,he,eq⟩ := Finset.exists_mem_eq_sup (range (D+1))
    (show (range (D+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩)
    (fun e => (reachableSlice J (e+2)).card)
  exact ⟨e+2,by omega,by have := mem_range.mp he; omega,eq.symm⟩

/-- With exactly one extra equation the untruncated coefficient is binomial. -/
theorem one_extra_coefficient (m u : ℕ) :
    signedCoeff (m+1) ((m+1)-m-1) u = ((m+1).choose u : ℤ) := by
  rw [show m+1-m-1=0 by omega]; rfl

theorem one_extra_bound {m d : ℕ} (hm : 2≤m) {J : Set (Mono m)}
    (hJ : Staircase (m+1) J) (hd : 2≤d) :
    (reachableSlice J d).card ≤
      (m+1).choose 2 * (m+1).choose (min (d-2) (rowCutoff (m+1) (m-1))) := by
  obtain ⟨reach,envelope,coeff⟩ := reach_bound hm (Nat.lt_succ_self m) hJ hd
  rw [one_extra_coefficient] at coeff
  exact (reach.trans envelope).trans_eq (congrArg (_ * ·) (Int.ofNat_inj.mp coeff))

end F4Support.SquareMQ.Over
