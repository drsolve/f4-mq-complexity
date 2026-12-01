import F4Proofs.Hilbert.PositiveSegment
import F4Proofs.Closure.RowAlgorithm

namespace F4Support.SquareMQ
open Mono Finset
open scoped Classical

private def previous (m k : ℕ) : ℕ → ℤ
  | 0 => 0
  | t+1 => signedCoeff m k t

private theorem next_correct (m k t : ℕ) :
    nextCoeff m k t (previous m k t) (signedCoeff m k t) = signedCoeff m k (t+1) := by
  cases t with
  | zero => simp [nextCoeff, previous]
  | succ t =>
    have h := signed_recurrence m k t
    unfold nextCoeff
    simp only [Nat.cast_succ, previous]
    have eq : ((m:ℤ)-k)*signedCoeff m k (t+1) - (m+k+1-(t+1):ℤ)*signedCoeff m k t =
        signedCoeff m k (t+2) * (((t:ℤ)+1)+1) := by linarith
    rw [eq]
    apply Int.mul_ediv_cancel
    omega

private theorem positiveRun_eq (m k D : ℕ) (H : ℕ → ℕ)
    (pos : ∀ t, t ≤ D → 0 < H t)
    (agree : ∀ t, t ≤ D → signedCoeff m k t = H t)
    (stop : signedCoeff m k (D+1) ≤ 0)
    (fuel t : ℕ) (ht : t ≤ D+1) (cap : D+1 ≤ t+fuel) :
    positiveRun m k fuel t (previous m k t) (signedCoeff m k t) =
      (List.range' t (D+1-t)).map H := by
  induction fuel generalizing t with
  | zero =>
    have h : D+1-t = 0 := by omega
    simp [positiveRun, h]
  | succ fuel ih =>
    by_cases hend : t = D+1
    · subst t
      simp [positiveRun, not_lt_of_ge stop]
    · have hd : t ≤ D := by omega
      have hp : 0 < signedCoeff m k t := by rw [agree t hd]; exact_mod_cast pos t hd
      have ht' : D+1-t = (D+1-(t+1))+1 := by omega
      simp only [positiveRun, if_pos hp, next_correct, ht', List.range'_succ, List.map_cons]
      apply congrArg₂ List.cons
      · rw [agree t hd]; simp
      · exact ih (t+1) (by omega) (by omega)

/-- Every entry in the executable row is the cardinality of the corresponding
    standard prefix slice, and its final index is the staircase cutoff. -/
theorem hilbertRow_correct {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (j : Fin m) (k : ℕ) (order : j.val+k=m) :
    hilbertRow m k = (List.range' 0 (cutoff J j.val+1)).map (fun d => (prefixSlice J j.val d).card) := by
  let D := cutoff J j.val
  have pos (t : ℕ) (ht : t ≤ D) := (prefix_nonempty_iff_le_cutoff hJ j t).2 ht
  have hz : prefixSlice J j.val (D+1) = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    intro hn
    have h := (prefix_nonempty_iff_le_cutoff hJ j _).1 hn
    change D+1 ≤ D at h
    omega
  obtain ⟨r, rs, _, rd⟩ := cutoff_witnessed hJ j
  obtain ⟨e, he, hm⟩ := mem_biUnion.mp ((mem_allStandard hJ).2 rs)
  have ed := mem_degSlice.mp (mem_filter.mp hm).1
  have hle := mem_range.mp he
  have cap : D ≤ m := by change D ≤ r.deg at rd; omega
  have h := positiveRun_eq m k D (fun d => (prefixSlice J j.val d).card)
    (fun t ht => card_pos.mpr (pos t ht)) (fun t ht => signed_of_nonempty hJ order (pos t ht))
    (signed_at_first_empty hJ order (pos D le_rfl) hz) (m+1) 0 (by omega) (by omega)
  simpa [hilbertRow, previous, D] using h

end F4Support.SquareMQ
