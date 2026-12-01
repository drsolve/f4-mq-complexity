import F4Proofs.Hilbert.PositiveSegment
import Mathlib.Tactic.Linarith

namespace F4Support.SquareMQ
open Mono Finset
open scoped Classical
variable {m : ℕ}

/-- First step of L1.1. Two nonempty degrees after the peak force
    D ≥ 2k+1, directly from the exact signed recurrence. -/
theorem peak_lower_of_span {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) {k : ℕ} (order : i.val+1+k=m)
    (hs : (prefixSlice J (i.val+1) (cutoff J i.val+2)).Nonempty) :
    2*k+1 ≤ cutoff J i.val := by
  let D := cutoff J i.val
  have hz : prefixSlice J i.val (D+1) = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    intro hn
    have h := (prefix_nonempty_iff_le_cutoff hJ i _).1 hn
    change D+1 ≤ D at h; omega
  have diff := hilbert_prefix_difference hJ i D
  rw [hz, card_empty] at diff
  have mono := Nat.sub_eq_zero_iff_le.mp diff.symm
  have hd1 := prefix_nonempty_down hJ hs (show D+1 ≤ D+2 by omega)
  have hd := prefix_nonempty_down hJ hd1 (Nat.le_succ D)
  have h := signed_recurrence m k D
  rw [signed_of_nonempty hJ order hs, signed_of_nonempty hJ order hd1, signed_of_nonempty hJ order hd] at h
  obtain ⟨r, rs, _, rd⟩ := cutoff_witnessed hJ i
  obtain ⟨d, hdg, mem⟩ := mem_biUnion.mp ((mem_allStandard hJ).2 rs)
  have ed := mem_degSlice.mp (mem_filter.mp mem).1
  have he := mem_range.mp hdg
  change D ≤ r.deg at rd
  have fac : 0 ≤ (m:ℤ)+k-D := by omega
  have monoz : ((prefixSlice J (i.val+1) (D+1)).card:ℤ) ≤ (prefixSlice J (i.val+1) D).card :=
    by exact_mod_cast mono
  have mult := mul_nonneg fac (sub_nonneg.mpr monoz)
  have hp : (0:ℤ) < (prefixSlice J (i.val+1) (D+2)).card := by exact_mod_cast card_pos.mpr hs
  have hp' : (0:ℤ) < (prefixSlice J (i.val+1) (D+1)).card := by exact_mod_cast card_pos.mpr hd1
  have A : (0:ℤ) < ((D:ℤ)+2)*(prefixSlice J (i.val+1) (D+2)).card := mul_pos (by omega) hp
  by_contra! bad
  change D < 2*k+1 at bad
  have nonpos := mul_nonpos_of_nonpos_of_nonneg (show (D:ℤ)-2*k ≤ 0 by omega) hp'.le
  change (0:ℤ) < ((D:ℤ)+2)*(prefixSlice J (i.val+1) (D+2)).card at A
  change ((D:ℤ)+2)*(prefixSlice J (i.val+1) (D+2)).card +
    ((m:ℤ)+k-D)*(prefixSlice J (i.val+1) D).card =
    ((m:ℤ)-k)*(prefixSlice J (i.val+1) (D+1)).card at h
  linarith only [h, A, mult, nonpos]

/-- Theorem 5, no early ones: a positive interior coefficient is at least two. -/
theorem no_interior_one {J : Set (Mono m)} (hJ : SquareStaircase J)
    {j k t : ℕ} (order : j+k=m) (ht : t ≤ m)
    (hs : (prefixSlice J j (t+2)).Nonempty) : 2 ≤ (prefixSlice J j (t+1)).card := by
  have h1 := prefix_nonempty_down hJ hs (show t+1 ≤ t+2 by omega)
  have h0 := prefix_nonempty_down hJ h1 (Nat.le_succ t)
  have eq := signed_recurrence m k t
  rw [signed_of_nonempty hJ order hs, signed_of_nonempty hJ order h0, signed_of_nonempty hJ order h1] at eq
  have p := card_pos.mpr h1
  by_contra! bad
  have hone : (prefixSlice J j (t+1)).card = 1 := by omega
  rw [hone] at eq
  have p0 : (1:ℤ) ≤ (prefixSlice J j t).card := by exact_mod_cast card_pos.mpr h0
  have p2 : (1:ℤ) ≤ (prefixSlice J j (t+2)).card := by exact_mod_cast card_pos.mpr hs
  have ub := mul_nonneg (show (0:ℤ) ≤ m+k-t by omega) (sub_nonneg.mpr p0)
  have lb := mul_nonneg (show (0:ℤ) ≤ t+2 by omega) (sub_nonneg.mpr p2)
  norm_num at eq
  linarith

end F4Support.SquareMQ
