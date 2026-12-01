import F4Proofs.Staircase.LastVariable

namespace F4Support.SquareMQ

open Mono Finset
open scoped Classical

variable {m : ℕ}

noncomputable def prefixSlice (J : Set (Mono m)) (j d : ℕ) : Finset (Mono m) :=
  (standardSlice J d).filter (inLevel j)

@[simp] theorem mem_prefixSlice {J : Set (Mono m)} {j d : ℕ} {a : Mono m} :
    a ∈ prefixSlice J j d ↔ a.deg = d ∧ a ∉ J ∧ inLevel j a := by
  simp only [prefixSlice, standardSlice, mem_filter, mem_degSlice, and_assoc]

theorem deg_timesVar (k : Fin m) (v : Mono m) : (timesVar k v).deg = v.deg+1 :=
  F4Support.deg_add_single v k 1

theorem timesVar_injective (k : Fin m) : Function.Injective (timesVar k) := by
  intro a b h
  funext i
  exact Nat.add_right_cancel (congrFun h i)

theorem level_timesVar {k : Fin m} {a : Mono m} (h : inLevel (k.val+1) a) :
    inLevel (k.val+1) (timesVar k a) := by
  intro i hi
  have ne : i ≠ k := by intro e; subst i; omega
  simp [timesVar, h i hi, ne]

private theorem level_iff_last_zero {k : Fin m} {a : Mono m} (h : inLevel (k.val+1) a) :
    inLevel k.val a ↔ a k = 0 := by
  refine ⟨fun hl => hl k le_rfl, ?_⟩
  intro hk i hi
  by_cases eq : i = k
  · simpa [eq] using hk
  · apply h i; omega

theorem divide_last {J : Set (Mono m)} (hJ : SquareStaircase J)
    {k : Fin m} {d : ℕ} {a : Mono m} (ha : a ∈ prefixSlice J (k.val+1) (d+1))
    (hp : 0 < a k) :
    ∃ w ∈ prefixSlice J (k.val+1) d, timesVar k w = a := by
  obtain ⟨hd, hs, hl⟩ := mem_prefixSlice.mp ha
  let w : Mono m := fun i => if i = k then a i - 1 else a i
  have eq : timesVar k w = a := by
    funext i
    by_cases hi : i = k
    · subst i; simp [timesVar, w]; omega
    · simp [timesVar, w, hi]
  have hdeg := deg_timesVar k w
  rw [eq, hd] at hdeg
  have le : w ≤ a := by intro i; by_cases hi : i = k <;> simp [hi, w]
  refine ⟨w, mem_prefixSlice.mpr ⟨by omega, fun h => hs (hJ.1 w h a le), ?_⟩, eq⟩
  exact fun i hi => Nat.eq_zero_of_le_zero ((hl i hi) ▸ le i)

/-- Theorem 1, prefix splitting. At every positive degree the lower-prefix
    Hilbert function is exactly the nonnegative first difference. -/
theorem hilbert_prefix_difference {J : Set (Mono m)} (hJ : SquareStaircase J)
    (k : Fin m) (d : ℕ) :
    (prefixSlice J k.val (d+1)).card =
      (prefixSlice J (k.val+1) (d+1)).card - (prefixSlice J (k.val+1) d).card := by
  let A := prefixSlice J k.val (d+1)
  let B := prefixSlice J (k.val+1) (d+1)
  let C := prefixSlice J (k.val+1) d
  let image := C.image (timesVar k)
  have hcard : image.card = C.card := card_image_of_injective _ (timesVar_injective k)
  have hA : A ⊆ B := by
    intro a ha
    obtain ⟨hd, hs, hl⟩ := mem_prefixSlice.mp ha
    exact mem_prefixSlice.mpr ⟨hd, hs, inLevel_mono (by omega) hl⟩
  have hB : B ⊆ A ∪ image := by
    intro a ha
    obtain ⟨hd, hs, hl⟩ := mem_prefixSlice.mp ha
    by_cases hz : a k = 0
    · exact mem_union_left _ (mem_prefixSlice.mpr ⟨hd, hs, (level_iff_last_zero hl).2 hz⟩)
    · obtain ⟨w, hw, eq⟩ := divide_last hJ ha (Nat.pos_of_ne_zero hz)
      exact mem_union_right _ (mem_image.mpr ⟨w, hw, eq⟩)
  have disjoint : Disjoint A image := by
    apply Finset.disjoint_left.mpr
    intro a ha hi
    obtain ⟨w, _, rfl⟩ := mem_image.mp hi
    have hz := (mem_prefixSlice.mp ha).2.2 k le_rfl
    simp [timesVar] at hz
  by_cases hn : A.Nonempty
  · obtain ⟨a, ha⟩ := hn
    obtain ⟨ad, ast, al⟩ := mem_prefixSlice.mp ha
    have incl : image ⊆ B := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      obtain ⟨wd, ws, wl⟩ := mem_prefixSlice.mp hw
      have hd : (timesVar k w).deg = d+1 := (deg_timesVar k w).trans (congrArg (·+1) wd)
      refine mem_prefixSlice.mpr ⟨hd, ?_, level_timesVar wl⟩
      intro h
      have hg := minimal_of_times_last_mem hJ wl ws h
      have hnot : ¬ inLevel k.val (timesVar k w) := by
        intro hl
        have hz := hl k le_rfl
        simp [timesVar] at hz
      exact ast (hJ.2.1 _ hg a (ad.trans hd.symm) (dlt_of_inLevel (hd.trans ad.symm) al hnot))
    have he : B = A ∪ image := le_antisymm hB (union_subset hA incl)
    change A.card = B.card - C.card
    rw [he, card_union_of_disjoint disjoint, hcard]; omega
  · have ae : A = ∅ := not_nonempty_iff_eq_empty.mp hn
    rw [ae, empty_union] at hB
    have le := Finset.card_le_card hB
    change A.card = B.card - C.card
    rw [ae, card_empty]; omega

/-- Start with the binomial Hilbert function and take successive positive
    first differences, including degree zero at every level. -/
def iteratedHilbert (m : ℕ) : ℕ → ℕ → ℕ
  | 0, d => m.choose d
  | _+1, 0 => 1
  | r+1, d+1 => iteratedHilbert m r (d+1) - iteratedHilbert m r d

theorem prefixHilbert_computed {J : Set (Mono m)} (hJ : SquareStaircase J)
    (r j : ℕ) (hj : j+r = m) (d : ℕ) :
    (prefixSlice J j d).card = iteratedHilbert m r d := by
  induction r generalizing j d with
  | zero =>
    have eq : j = m := by omega
    subst j
    have he : prefixSlice J m d = standardSlice J d := by
      ext v
      simp [prefixSlice, inLevel_top]
    rw [he]; exact hJ.2.2 d
  | succ r ih =>
    let k : Fin m := ⟨j, by omega⟩
    cases d with
    | zero =>
      have eq : prefixSlice J j 0 = standardSlice J 0 := by
        ext v
        simp only [mem_prefixSlice, standardSlice, mem_filter, mem_degSlice]
        refine ⟨fun h => ⟨h.1, h.2.1⟩, ?_⟩
        rintro ⟨hd, hs⟩
        refine ⟨hd, hs, fun i _ => ?_⟩
        have hle : v i ≤ v.deg := Finset.single_le_sum (fun a _ => Nat.zero_le (v a)) (mem_univ i)
        omega
      rw [eq, hJ.2.2]; simp [iteratedHilbert]
    | succ d =>
      exact (hilbert_prefix_difference hJ k d).trans
        (congrArg₂ Nat.sub (ih (j+1) (by omega) (d+1)) (ih (j+1) (by omega) d))

end F4Support.SquareMQ
