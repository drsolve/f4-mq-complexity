import F4Proofs.Hilbert.ThirdPrefix
import F4Proofs.Ranks.PairCertificate
import F4Proofs.Width.VerifiedWidth

namespace F4Support.SquareMQ

/-- A span-three scalar certificate. The drop from three to two with a
    head at one uses 2 T(1)+1 ≤ T(3), a consequence of T(1) ≤ 3. -/
private theorem scalar_span_three (T : ℕ → ℕ) (first : T 1 ≤ 3)
    (rise₂ : T 1+2 ≤ T 2) (rise₃ : T 2+2 ≤ T 3) :
    ∃ B, CompressedDivisorRow 3 T B := by
  let B (a : ℕ) := if a=3 then T 3 else if a=2 then T 1+1 else 0
  refine ⟨B, ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha
    interval_cases a <;> simp [B]
    omega
  · intro x a hxa ha
    interval_cases a <;> interval_cases x <;> simp [B]
    omega
  · intro y a b hy hya ha hb _
    interval_cases a <;> interval_cases y <;> interval_cases b <;> simp [B] <;> omega
  · intro y a hy hya ha
    interval_cases a <;> interval_cases y <;> simp [B] <;> omega

/-- At every degree and in arbitrary dimension, a separate row certificate
    is needed only when 9m/25 < D+5 ≤ r, where r is the available prefix
    degree. The span and codimension restrictions still apply. -/
theorem width_of_middle_prefix_checks {m : ℕ} (hm : 2 ≤ m) (d : ℕ) (hd : 2 ≤ d)
    (checks : ∀ k, 0 < k → 11*k < m → 4 ≤ (dimensionThresholds m k).length →
      let shift := (hilbertRow m (k+1)).length+4
      9*m < 25*shift → shift ≤ d-(2*(d-2)-m) →
      HasDivisorRow m k ∨ ∃ bs, checkExponentPairs m k bs = true)
    {J : Set (Mono m)} (hJ : SquareStaircase J) :
    (reachableSlice J d).card < (m+1).choose 2 * 2^m := by
  by_cases finite : m ≤ 252
  · exact width_through_252 hm finite hJ d
  apply width_of_relevant_prefix_checks hm d hd _ hJ
  intro k hk hkm long rem
  by_cases beyond : 9*m < 25*((hilbertRow m (k+1)).length+4)
  · exact checks k hk hkm long beyond rem
  let i : Fin m := ⟨m-(k+1), by omega⟩
  let D := cutoff J i.val
  let T := rowEntry (dimensionThresholds m k)
  have ord : i.val+1+k=m := by dsimp [i]; omega
  have hi : i.val+1 < m := by omega
  obtain ⟨len,val⟩ := threshold_table_spec hJ i hi
  rw [show m-(i.val+1)=k by omega] at len val
  have lower := hilbertRow_correct hJ i (k+1) (by omega)
  have dlen : (hilbertRow m (k+1)).length = D+1 := by simp [lower,D]
  have longSpan : cutoff J i.val+3 ≤ cutoff J (i.val+1) := by omega
  have before := cutoff_of_long_span hJ i ord hi longSpan
  obtain ⟨span,first⟩ := third_prefix_bounds hJ i ord hi longSpan (by omega) (by dsimp [D] at *; omega)
  have value (w : ℕ) (pos : 0 < w) (le : w ≤ 3) : T w = thresholdAt J i (D+w) := by
    rw [show T w = _ from val w (by omega)]
    simp [offsetThreshold,D,pos.ne']
  have rise (w : ℕ) (pos : 0 < w) (le : w+1 ≤ 3) : T w+2 ≤ T (w+1) := by
    rw [value w pos (by omega),value (w+1) (by omega) le]
    have alive := (prefix_nonempty_iff_le_cutoff hJ ⟨i.val+1,hi⟩ (D+(w+1))).2
      (by change _ ≤ cutoff J (i.val+1); dsimp [D]; omega)
    have inc := threshold_rise hJ i (y := D+w) (by dsimp [D]; omega) (by omega) alive
    omega
  left
  change ∃ B, CompressedDivisorRow ((dimensionThresholds m k).length-1) T B
  rw [show (dimensionThresholds m k).length-1 = 3 by omega]
  exact scalar_span_three T (by rw [value 1 (by decide) (by decide)]; exact first)
    (rise 1 (by decide) (by decide)) (rise 2 (by decide) (by decide))

/-- Both ends of the degree range, uniformly over all square staircases
    in every dimension. -/
theorem width_nine_twenty_fifths {m : ℕ} (hm : 2 ≤ m) {J : Set (Mono m)}
    (hJ : SquareStaircase J) (d : ℕ) (band : 25*d ≤ 9*m ∨ 16*m+100 ≤ 25*d) :
    (reachableSlice J d).card < (m+1).choose 2 * 2^m := by
  by_cases small : d < 2
  · exact width_below_two hm J d small
  apply width_of_middle_prefix_checks hm d (by omega) _ hJ
  intro k _ _ _ location rem
  omega

theorem width_eight_twenty_fifths {m : ℕ} (hm : 2 ≤ m) {J : Set (Mono m)}
    (hJ : SquareStaircase J) (d : ℕ) (band : 25*d ≤ 8*m ∨ 17*m+100 ≤ 25*d) :
    (reachableSlice J d).card < (m+1).choose 2 * 2^m :=
  width_nine_twenty_fifths hm hJ d (by omega)

end F4Support.SquareMQ
