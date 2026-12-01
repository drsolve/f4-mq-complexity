import F4Proofs.Staircase.Reflection
import F4Proofs.Foundations.Lefschetz

namespace F4Support.SquareMQ
open Mono Finset
open scoped Classical
variable {m : ℕ}

theorem standard_last_power {J : Set (Mono (m+1))} (hJ : SquareStaircase J)
    {s : Mono (m+1)} (hs : s ∉ J) : 2*s.deg-(m+1) ≤ s (Fin.last m) := by
  by_cases hu : m+1 ≤ 2*s.deg
  · have hm := (mem_allStandard hJ).2 hs
    obtain ⟨d, hd, mem⟩ := mem_biUnion.mp hm
    have sd := mem_degSlice.mp (mem_filter.mp mem).1
    have hd' : d ≤ m+1 := Nat.le_of_lt_succ (mem_range.mp hd)
    rw [sd]
    rw [sd] at hu
    rw [square_reflection hJ d hd' hu] at mem
    obtain ⟨w, _, he⟩ := mem_image.mp mem
    rw [← he, string_apply]; simp
  · omega

/-- Theorem 6, last-variable component. Grevlex reduction cannot decrease
    the last exponent, so the common power persists throughout reachability. -/
theorem reach_last_power {J : Set (Mono (m+1))} (hJ : SquareStaircase J)
    {d : ℕ} {v : Mono (m+1)} (h : Reach J d v) :
    2*(d-2)-(m+1) ≤ v (Fin.last m) := by
  induction h with
  | seed hs =>
    rcases hs with hd | ⟨g, hg, hgd, i, _, _, _, rfl⟩
    · have := hd.1; omega
    by_cases lo : d ≤ 2
    · omega
    let s := g.trunc (g.deg-1)
    have sd : s.deg = d-2 := by simp [s]; omega
    have ne : s ≠ g := by intro h; rw [h] at sd; omega
    have st : s ∉ J := fun h => ne (hg.2 s h (trunc_le _ _))
    have b := standard_last_power hJ st
    rw [sd] at b
    exact b.trans ((trunc_le _ g (Fin.last m)).trans (Nat.le_add_right _ _))
  | @step q g t _ _ _ _ ht ih =>
    rcases ht with rfl | ⟨hd, ord, _⟩
    · exact ih
    · have hy := last_exponent_le (k := Fin.last m) (inLevel_top t) (inLevel_top g) hd ord
      exact ih.trans (Nat.add_le_add_right hy (q (Fin.last m)))

theorem width_last_bound {J : Set (Mono (m+1))} (hJ : SquareStaircase J) (d : ℕ) :
    let a := 2*(d-2)-(m+1)
    (reachableSlice J d).card ≤ (m+1+(d-a)-1).choose (d-a) := by
  apply F4Support.card_columns_of_common_power _ (Fin.last m)
  · exact fun _ hv => reach_degree (mem_reachableSlice.mp hv)
  · exact fun _ hv => reach_last_power hJ (mem_reachableSlice.mp hv)

private theorem numeric_bound {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 23) :
    (n-1+(n/2+2)).choose (n-1) < (n+1).choose 2 * 2^n := by
  rw [Nat.choose_eq_factorial_div_factorial (by omega : n-1 ≤ n-1+(n/2+2))]
  interval_cases n <;> decide

/-- The common-power estimate proves the conjecture for every staircase
    and every degree in two through twenty-three variables. -/
theorem width_through_twenty_three {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 23)
    {J : Set (Mono n)} (hJ : SquareStaircase J) (d : ℕ) :
    (reachableSlice J d).card < (n+1).choose 2 * 2^n := by
  obtain _ | m := n
  · omega
  let r := d-(2*(d-2)-(m+1))
  have hr : r ≤ (m+1)/2+2 := by unfold r; omega
  have h := width_last_bound hJ d
  change _ ≤ (m+1+r-1).choose r at h
  have he : m+1+r-1 = m+r := by omega
  rw [he, ← Nat.choose_symm_add (a := m) (b := r)] at h
  apply lt_of_le_of_lt (h.trans (Nat.choose_le_choose m (Nat.add_le_add_left hr m)))
  simpa using numeric_bound lo hi

end F4Support.SquareMQ
