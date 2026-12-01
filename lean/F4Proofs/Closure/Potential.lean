import F4Proofs.Ranks.StandardRank
import F4Proofs.Staircase.Seeds

namespace F4Support.SquareMQ

open Mono Finset
open scoped Classical

variable {m : ℕ}

/-- The telescoping potential of Theorem 2. The zero case implements H(-1)=0. -/
noncomputable def potential (J : Set (Mono m)) (v : Mono m) : ℕ → ℕ
  | 0 => 0
  | j+1 => (if prefixDegree v j = 0 then 0
              else (prefixSlice J (j+1) (prefixDegree v j - 1)).card) + potential J v j

theorem potential_congr (J : Set (Mono m)) {v w : Mono m} {j : ℕ}
    (h : ∀ i, i < j → prefixDegree v i = prefixDegree w i) :
    potential J v j = potential J w j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [potential, potential, h j (by omega), ih (fun i hi => h i (by omega))]

theorem prefix_timesVar (k : Fin m) (v : Mono m) (j : ℕ) (hj : j ≤ k.val) :
    prefixDegree (timesVar k v) j = prefixDegree v j := by
  rw [← restrict_degree, ← restrict_degree]
  apply congrArg Mono.deg
  funext a
  by_cases h : a.val < j
  · have ne : a ≠ k := by intro eq; subst a; omega
    simp [restrictTo, timesVar, h, ne]
  · simp [restrictTo, h]

private theorem prefix_at_level {v : Mono m} {j : ℕ} (h : inLevel j v) :
    prefixDegree v j = v.deg := by
  have eq : v.suffix j = 0 := sum_eq_zero (fun i hi => h i (mem_filter.mp hi).2)
  simp [prefixDegree, eq]

private theorem zero_of_deg_zero {v : Mono m} (h : v.deg = 0) : v = 0 := by
  funext i
  have le : v i ≤ v.deg := Finset.single_le_sum (fun a _ => Nat.zero_le (v a)) (mem_univ i)
  exact Nat.eq_zero_of_le_zero (h ▸ le)

private theorem empty_predecessors {J : Set (Mono m)} {v : Mono m} (j : ℕ)
    (hd : v.deg = 0) : predecessors J j v = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨wm, ho⟩ := mem_filter.mp hw
  have hw0 := zero_of_deg_zero ((mem_prefixSlice.mp wm).1.trans hd)
  have hv0 := zero_of_deg_zero hd
  rw [hw0, hv0] at ho
  exact dlt_irrefl _ ho

/-- Theorem 2(1). On each standard monomial the potential evaluates to the
    number of strictly smaller standard monomials in its prefix and degree. -/
theorem rank_eq_potential {J : Set (Mono m)} (hJ : SquareStaircase J)
    {j : ℕ} (hj : j ≤ m) (v : Mono m) (hl : inLevel j v) (hs : v ∉ J) :
    (predecessors J j v).card = potential J v j := by
  induction j generalizing v with
  | zero =>
    have eq : v = 0 := funext (fun i => hl i (Nat.zero_le _))
    have hd : v.deg = 0 := by simp [eq, Mono.deg]
    rw [empty_predecessors 0 hd]; rfl
  | succ j ih =>
    let k : Fin m := ⟨j, by omega⟩
    generalize eq : v.deg = d
    induction d generalizing v with
    | zero =>
      have he : v = 0 := zero_of_deg_zero eq
      have free : inLevel j v := by rw [he]; exact fun _ _ => rfl
      have hp := (prefix_at_level free).trans eq
      rw [potential, if_pos hp, Nat.zero_add, ← ih (by omega) v free hs,
          empty_predecessors _ eq, empty_predecessors _ eq]
    | succ d id =>
      by_cases hz : v k = 0
      · have free : inLevel j v := by
          intro a ha
          by_cases eq : a = k
          · simpa [eq] using hz
          · have hn : a.val ≠ j := fun h => eq (Fin.ext h)
            exact hl a (by omega)
        have hp := (prefix_at_level free).trans eq
        rw [rank_free_last hJ (k := k) eq free hs, potential, hp,
          if_neg (Nat.succ_ne_zero d), Nat.add_sub_cancel, ih (by omega) v free hs]
      · have mem : v ∈ prefixSlice J (k.val+1) (d+1) := mem_prefixSlice.mpr ⟨eq, hs, hl⟩
        obtain ⟨w, hw, rfl⟩ := divide_last hJ mem (Nat.pos_of_ne_zero hz)
        obtain ⟨wd, ws, wl⟩ := mem_prefixSlice.mp hw
        rw [rank_times_last hJ (k := k) wl hs, id w wl ws wd]
        exact potential_congr J (fun i hi => (prefix_timesVar k w i (by change i ≤ j; omega)).symm)

end F4Support.SquareMQ
