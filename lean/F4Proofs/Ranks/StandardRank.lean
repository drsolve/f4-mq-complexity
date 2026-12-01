import F4Proofs.Staircase.PrefixHilbert

namespace F4Support.SquareMQ

open Mono Finset
open scoped Classical

variable {m : ℕ}

noncomputable def predecessors (J : Set (Mono m)) (j : ℕ) (v : Mono m) :=
  (prefixSlice J j v.deg).filter (fun w => dlt w v)

theorem last_exponent_le {k : Fin m} {a b : Mono m}
    (ha : inLevel (k.val+1) a) (hb : inLevel (k.val+1) b)
    (hd : a.deg = b.deg) (hlt : dlt a b) : b k ≤ a k := by
  obtain ⟨i, hi, eq⟩ := (dlt_iff_exists_exp hd).mp hlt
  by_cases hik : i < k
  · exact (eq k hik).ge
  · by_cases he : i = k
    · subst i; omega
    · have hki : k.val+1 ≤ i.val := by omega
      rw [ha i hki, hb i hki] at hi
      omega

/-- The order-preserving bijection of Lemma 2.0(2), expressed as an equality
    of the actual finite predecessor sets. -/
theorem predecessors_times_last {J : Set (Mono m)} (hJ : SquareStaircase J)
    {k : Fin m} {v : Mono m} (hl : inLevel (k.val+1) v) (hs : timesVar k v ∉ J) :
    predecessors J (k.val+1) (timesVar k v) =
      (predecessors J (k.val+1) v).image (timesVar k) := by
  ext a
  constructor
  · intro h
    obtain ⟨ha, ho⟩ := mem_filter.mp h
    obtain ⟨hd, _, hal⟩ := mem_prefixSlice.mp ha
    have hk := last_exponent_le hal (level_timesVar hl) hd ho
    have hp : 0 < a k := by simp [timesVar] at hk; omega
    rw [deg_timesVar] at ha
    obtain ⟨w, hw, rfl⟩ := divide_last hJ ha hp
    refine mem_image.mpr ⟨w, mem_filter.mpr ⟨hw, ?_⟩, rfl⟩
    exact (dlt_add_iff (v := fun i => if i = k then 1 else 0)).mp ho
  · intro h
    obtain ⟨w, hw, rfl⟩ := mem_image.mp h
    obtain ⟨hm, ho⟩ := mem_filter.mp hw
    obtain ⟨hd, hs', hl'⟩ := mem_prefixSlice.mp hm
    refine mem_filter.mpr ⟨mem_prefixSlice.mpr ⟨by rw [deg_timesVar, deg_timesVar, hd],
      times_last_preserves_predecessors hJ hs' hl' hs hd ho, level_timesVar hl'⟩, ?_⟩
    exact (dlt_add_iff (v := fun i => if i = k then 1 else 0)).mpr ho

theorem rank_times_last {J : Set (Mono m)} (hJ : SquareStaircase J)
    {k : Fin m} {v : Mono m} (hl : inLevel (k.val+1) v) (hs : timesVar k v ∉ J) :
    (predecessors J (k.val+1) (timesVar k v)).card = (predecessors J (k.val+1) v).card := by
  rw [predecessors_times_last hJ hl hs, card_image_of_injective _ (timesVar_injective k)]

/-- At a standard monomial free of the last variable, all last-variable
    multiples form the first block in ascending grevlex order (Theorem 2). -/
theorem rank_free_last {J : Set (Mono m)} (hJ : SquareStaircase J)
    {k : Fin m} {v : Mono m} {d : ℕ} (hd : v.deg = d+1) (hl : inLevel k.val v)
    (hs : v ∉ J) :
    (predecessors J (k.val+1) v).card =
      (prefixSlice J (k.val+1) d).card + (predecessors J k.val v).card := by
  let multiples := (prefixSlice J (k.val+1) d).image (timesVar k)
  have last_pos (w : Mono m) : ¬ inLevel k.val (timesVar k w) := by
    intro h
    have hz := h k le_rfl
    simp [timesVar] at hz
  have disj : Disjoint multiples (predecessors J k.val v) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨w, _, rfl⟩ := mem_image.mp ha
    exact last_pos w (mem_prefixSlice.mp (mem_filter.mp hb).1).2.2
  have eq : predecessors J (k.val+1) v = multiples ∪ predecessors J k.val v := by
    ext a
    constructor
    · intro h
      obtain ⟨ha, ho⟩ := mem_filter.mp h
      obtain ⟨had, hast, hal⟩ := mem_prefixSlice.mp ha
      by_cases free : inLevel k.val a
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_prefixSlice.mpr ⟨had, hast, free⟩, ho⟩)
      · have hp : 0 < a k := by
          by_contra! hz
          apply free
          intro i hi
          by_cases he : i = k
          · subst i; omega
          · apply hal; omega
        rw [hd] at ha
        exact mem_union_left _ (mem_image.mpr (divide_last hJ ha hp))
    · intro h
      rcases mem_union.mp h with h | h
      · obtain ⟨w, hw, rfl⟩ := mem_image.mp h
        obtain ⟨hwd, hwst, hwl⟩ := mem_prefixSlice.mp hw
        have he : (timesVar k w).deg = v.deg := by rw [deg_timesVar, hwd, hd]
        have ho := dlt_of_inLevel he hl (last_pos w)
        refine mem_filter.mpr ⟨mem_prefixSlice.mpr ⟨he, ?_, level_timesVar hwl⟩, ho⟩
        exact fun h => hs (hJ.2.1 _ (minimal_of_times_last_mem hJ hwl hwst h) v he.symm ho)
      · obtain ⟨hm, ho⟩ := mem_filter.mp h
        obtain ⟨had, hast, hal⟩ := mem_prefixSlice.mp hm
        exact mem_filter.mpr ⟨mem_prefixSlice.mpr ⟨had, hast, inLevel_mono (by omega) hal⟩, ho⟩
  rw [eq, card_union_of_disjoint disj]
  unfold multiples
  rw [card_image_of_injective _ (timesVar_injective k)]

end F4Support.SquareMQ
