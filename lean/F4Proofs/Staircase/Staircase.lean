import F4Proofs.Staircase.Reachability

namespace F4Support.SquareMQ

open Mono Finset
open scoped Classical

variable {m : ℕ}

theorem degree_lt_of_proper_divisor {v g : Mono m} (h : v ≤ g) (hne : v ≠ g) :
    v.deg < g.deg := by
  have hex : ∃ i, v i < g i := by
    by_contra! hge
    exact hne (funext fun i => le_antisymm (h i) (hge i))
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_lt_sum (fun j _ => h j) ⟨i, mem_univ _, hi⟩

theorem exists_minimal_divisor {J : Set (Mono m)} {v} (hv : v ∈ J) :
    ∃ g, Minimal J g ∧ g ≤ v := by
  classical
  by_cases h : Minimal J v
  · exact ⟨v, h, le_rfl⟩
  · have hex : ∃ w ∈ J, w ≤ v ∧ w ≠ v := by
      by_contra! h'
      exact h ⟨hv, fun w hw hle => h' w hw hle⟩
    obtain ⟨w, hw, hle, hne⟩ := hex
    obtain ⟨g, hg, hgw⟩ := exists_minimal_divisor hw
    exact ⟨g, hg, le_trans hgw hle⟩
termination_by v.deg
decreasing_by exact degree_lt_of_proper_divisor hle hne

/-- A standard prefix of sufficient degree prevents a new minimal generator
    using a later variable. This is the splitting argument of Theorem 1. -/
theorem smaller_degree_of_prefix_standard {J : Set (Mono m)}
    (up : ∀ a ∈ J, ∀ b, a ≤ b → b ∈ J) (ar : AlmostRevlex J)
    {j : ℕ} {g r : Mono m} (hg : Minimal J g) (hgr : ¬ inLevel j g)
    (hr : r ∉ J) (hl : inLevel j r) : r.deg < g.deg := by
  by_contra! hd
  let t := r.trunc g.deg
  have ht : t.deg = g.deg := by simp [t, min_eq_right hd]
  have htlev : inLevel j t := by
    intro i hi
    exact Nat.eq_zero_of_le_zero ((hl i hi) ▸ (trunc_le g.deg r i))
  have hlt := dlt_of_inLevel ht.symm htlev hgr
  exact hr (up t (ar g hg t ht hlt) r (trunc_le _ _))

theorem almostRevlex_strongly_stable {J : Set (Mono m)}
    (up : ∀ a ∈ J, ∀ b, a ≤ b → b ∈ J) (ar : AlmostRevlex J)
    {v : Mono m} (hv : v ∈ J) {i k : Fin m} (hik : i < k) (hk : 0 < v k) :
    move v k i ∈ J := by
  obtain ⟨g, hg, hle⟩ := exists_minimal_divisor hv
  by_cases small : g k < v k
  · apply up g hg.1
    intro j
    by_cases jk : j = k
    · subst j; simp [move]; omega
    · by_cases ji : j = i
      · subst j; simpa [move, jk] using Nat.le_succ_of_le (hle i)
      · simpa [move, jk, ji] using hle j
  · have same : g k = v k := le_antisymm (hle k) (Nat.le_of_not_gt small)
    have gpos : 0 < g k := same ▸ hk
    have hd := deg_move g (Ne.symm (ne_of_lt hik)) gpos
    have ltg : dlt g (move g k i) := by
      apply (dlt_iff_exists_exp hd.symm).2
      refine ⟨k, ?_, ?_⟩
      · simp [move]; omega
      · intro j hj
        have h1 : j ≠ k := by intro h; subst j; omega
        have h2 : j ≠ i := by intro h; subst j; omega
        simp [move, h1, h2]
    apply up (move g k i) (ar g hg _ hd ltg)
    intro j
    by_cases jk : j = k
    · subst j; simp [move, same]
    · by_cases ji : j = i
      · subst j; simpa [move, jk] using hle i
      · simpa [move, jk, ji] using hle j

end F4Support.SquareMQ
