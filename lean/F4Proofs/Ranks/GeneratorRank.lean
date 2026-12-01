import F4Proofs.Closure.Potential

namespace F4Support.SquareMQ
open Mono Finset
open scoped Classical
variable {m : ℕ}

theorem rank_lt_card {J : Set (Mono m)} {j : ℕ} {v : Mono m} (hl : inLevel j v) (hs : v ∉ J) :
    (predecessors J j v).card < (prefixSlice J j v.deg).card := by
  apply card_lt_card
  apply Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.2
  exact ⟨v, mem_prefixSlice.mpr ⟨rfl, hs, hl⟩, fun h => dlt_irrefl _ (mem_filter.mp h).2⟩

theorem factor_minimal_last {J : Set (Mono m)} {k : Fin m} {g : Mono m}
    (hg : Minimal J g) (hl : inLevel (k.val+1) g) (hp : 0 < g k) :
    ∃ w, timesVar k w = g ∧ w ∉ J ∧ inLevel (k.val+1) w := by
  let w : Mono m := fun i => if i = k then g i - 1 else g i
  have eq : timesVar k w = g := by
    funext i
    by_cases he : i = k
    · subst i; simp [timesVar, w]; omega
    · simp [w, timesVar, he]
  have hle : w ≤ g := by intro i; by_cases he : i = k <;> simp [w, he]
  refine ⟨w, eq, ?_, fun i hi => Nat.eq_zero_of_le_zero ((hl i hi) ▸ hle i)⟩
  intro h
  have hd := deg_timesVar k w
  rw [eq, hg.2 w h hle] at hd
  omega

/-- Theorem 2(3). The rank window for a minimal generator whose largest
    variable is k. Both ends are computed from the actual prefix staircase. -/
theorem minimal_rank_window {J : Set (Mono m)} (hJ : SquareStaircase J)
    {k : Fin m} {g : Mono m} (hg : Minimal J g) (hl : inLevel (k.val+1) g) (hp : 0 < g k) :
    (prefixSlice J (k.val+1) g.deg).card ≤ potential J g (k.val+1) ∧
    potential J g (k.val+1) < (prefixSlice J (k.val+1) (g.deg-1)).card := by
  obtain ⟨v, rfl, hs, hv⟩ := factor_minimal_last hg hl hp
  have eqp := potential_congr J (v := timesVar k v) (w := v) (j := k.val+1)
    (fun i hi => prefix_timesVar k v i (by omega))
  rw [eqp, ← rank_eq_potential hJ (by omega) v hv hs, deg_timesVar, Nat.add_sub_cancel]
  refine ⟨?_, rank_lt_card hv hs⟩
  let P := predecessors J (k.val+1) v
  have incl : prefixSlice J (k.val+1) (v.deg+1) ⊆ P.image (timesVar k) := by
    intro a ha
    obtain ⟨ad, ast, al⟩ := mem_prefixSlice.mp ha
    have hd : a.deg = (timesVar k v).deg := ad.trans (deg_timesVar k v).symm
    have ho : dlt a (timesVar k v) := by
      rcases dlt_trichotomy hd with h | he | h
      · exact h
      · exact False.elim (ast (he ▸ hg.1))
      · exact False.elim (ast (hJ.2.1 _ hg a hd h))
    have hk := last_exponent_le al hl hd ho
    have pos : 0 < a k := by simp [timesVar] at hk; omega
    obtain ⟨w, hw, rfl⟩ := divide_last hJ ha pos
    exact mem_image.mpr ⟨w, mem_filter.mpr ⟨hw,
      (dlt_add_iff (v := fun i => if i = k then 1 else 0)).mp ho⟩, rfl⟩
  exact (card_le_card incl).trans_eq (card_image_of_injective _ (timesVar_injective k))

end F4Support.SquareMQ
