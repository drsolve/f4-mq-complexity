import F4Proofs.Affine.SparseHeadCount

namespace F4Support.AffineReturns.SparseRow

open Finset Mono SquareMQ
open scoped Classical

variable {r : ℕ}

/-- One entry per prefix product. The first coordinate remembers the stored
head whose support is charged. Heights index the buckets. -/
private def extend (j : Fin r) (a t : ℕ) (x : Mono r × Mono r) : Mono r × Mono r :=
  (x.1, Function.update x.2 j (t-a))

/-- Extend older products from allowed entering heights, then introduce each
new head at its largest variable with the unique power giving height t. -/
noncomputable def prefixProducts (entry : Fin r → ℕ → ℕ) (cap : Fin r → ℕ)
    (birth : Fin r → ℕ → Finset (Mono r)) : ℕ → ℕ → List (Mono r × Mono r)
  | 0, _ => []
  | j+1, t => if h : j < r then
      let i : Fin r := ⟨j,h⟩
      if t ≤ cap i then
        ((List.range (entry i t + 1)).flatMap fun a =>
          (prefixProducts entry cap birth j a).map (extend i a t)) ++
        ((birth i t).toList.map fun g => extend i (prefixDegree g j) t (g, restrictTo j g))
      else []
    else []

/-- Scalar recurrence for the total reducer support at one prefix height. -/
def prefixMass (entry : Fin r → ℕ → ℕ) (cap : Fin r → ℕ)
    (headMass : Fin r → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, t => if h : j < r then
      let i : Fin r := ⟨j,h⟩
      if t ≤ cap i then (∑ a ∈ range (entry i t + 1), prefixMass entry cap headMass j a) +
        headMass i t else 0
    else 0

private theorem extend_restrict (g v : Mono r) (i : Fin r) :
    extend i (prefixDegree v i.val) (prefixDegree v (i.val+1)) (g, restrictTo i.val v) =
      (g, restrictTo (i.val+1) v) := by
  refine Prod.ext rfl ?_
  funext x
  by_cases eq : x = i
  · subst x; simp [extend, restrictTo, prefix_at_successor]
  · have iff : x.val < i.val+1 ↔ x.val < i.val := by
      have ne : x.val ≠ i.val := fun e => eq (Fin.ext e)
      omega
    simp [extend, Function.update_of_ne eq, restrictTo, iff]

/-- A column with cofactor supported at or beyond the head's largest variable
occurs in the final list whenever its successive heights pass the caps. -/
theorem prefix_product_mem (entry : Fin r → ℕ → ℕ) (cap : Fin r → ℕ)
    (birth : Fin r → ℕ → Finset (Mono r)) (g v : Mono r) (l : Fin r)
    (first : restrictTo l.val g = restrictTo l.val v)
    (born : g ∈ birth l (prefixDegree v (l.val+1)))
    (heights : ∀ i : Fin r, l ≤ i → prefixDegree v (i.val+1) ≤ cap i)
    (steps : ∀ i : Fin r, l < i → prefixDegree v i.val ≤ entry i (prefixDegree v (i.val+1))) :
    (g,v) ∈ prefixProducts entry cap birth r v.deg := by
  have hit (j : ℕ) (low : l.val < j) (high : j ≤ r) :
      (g,restrictTo j v) ∈ prefixProducts entry cap birth j (prefixDegree v j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      let i : Fin r := ⟨j, by omega⟩
      have le : l ≤ i := Nat.le_of_lt_succ low
      rw [prefixProducts, dif_pos i.isLt, if_pos (heights i le), List.mem_append]
      rcases lt_or_eq_of_le le with lt | eq
      · left
        refine List.mem_flatMap.mpr ⟨prefixDegree v j, List.mem_range.mpr (Nat.lt_succ_of_le (steps i lt)), ?_⟩
        exact List.mem_map.mpr ⟨_, ih lt (by omega), extend_restrict g v i⟩
      · right
        have same := eq ▸ first
        have deg := congrArg Mono.deg same
        simp only [restrict_degree] at deg
        have born' : g ∈ birth i (prefixDegree v (i.val+1)) := eq ▸ born
        refine List.mem_map.mpr ⟨g, mem_toList.mpr born', ?_⟩
        change extend i (prefixDegree g i.val) _ (g, restrictTo i.val g) = _
        rw [same, deg]
        exact extend_restrict g v i
  have full : restrictTo r v = v := by funext i; simp [restrictTo, i.isLt]
  simpa [← restrict_degree, full] using hit r l.isLt le_rfl

private theorem sum_flat {α : Type*} (xs : List α) (f : α → List ℕ) :
    (xs.flatMap f).sum = (xs.map (fun a => (f a).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

private theorem sum_range_list (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ a ∈ range n, f a := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]

/-- Every extension keeps its head weight. Thus the finite list of allowed
products is bounded by the prefix sum with the given class charges. -/
theorem prefix_mass_bound (entry : Fin r → ℕ → ℕ) (cap : Fin r → ℕ)
    (birth : Fin r → ℕ → Finset (Mono r)) (weight : Mono r → ℕ) (headMass : Fin r → ℕ → ℕ)
    (classes : ∀ i t, (∑ g ∈ birth i t, weight g) ≤ headMass i t) (j t : ℕ) :
    ((prefixProducts entry cap birth j t).map (fun x => weight x.1)).sum ≤
      prefixMass entry cap headMass j t := by
  induction j generalizing t with
  | zero => simp [prefixProducts, prefixMass]
  | succ j ih =>
    by_cases hj : j < r
    · let i : Fin r := ⟨j,hj⟩
      by_cases ht : t ≤ cap i
      · dsimp only [i] at ht
        simp only [prefixProducts, prefixMass, dif_pos hj, if_pos ht, List.map_append, List.sum_append,
          List.map_flatMap, List.map_map, Function.comp_def, extend, sum_flat]
        apply Nat.add_le_add
        · rw [sum_range_list]
          exact sum_le_sum (fun a _ => ih a)
        · simpa only [Finset.sum_map_toList] using classes i t
      · dsimp only [i] at ht
        simp [prefixProducts, prefixMass, hj, ht]
    · simp [prefixProducts, prefixMass, hj]

end F4Support.AffineReturns.SparseRow
