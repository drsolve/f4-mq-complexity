import F4Proofs.Affine.SquareBatchBudget

namespace F4Support.AffineReturns.SquareReplay.PriceEval

open Finset

/-- A class contributes its weight once for each of its available heads. -/
abbrev WeightGroup := ℕ × ℕ

def weightGroups {r : ℕ} (copies : Fin r → ℕ) (weight : Fin r → Fin r → ℕ) : List WeightGroup :=
  (List.ofFn fun l : Fin r => if copies l = 0 then [] else
    (List.ofFn fun i : Fin r => if i < l then [(weight i l,copies l)] else []).flatten).flatten

def groupedTake : ℕ → List WeightGroup → ℕ
  | _, [] => 0
  | k, (w,c) :: xs => min k c * w + groupedTake (k-c) xs

def greatest {r : ℕ} (copies : Fin r → ℕ) (weight : Fin r → Fin r → ℕ) (k : ℕ) : ℕ :=
  groupedTake k ((weightGroups copies weight).mergeSort (fun a b => a.1 ≥ b.1))

private def expand (xs : List WeightGroup) := xs.flatMap fun g => List.replicate g.2 g.1

private theorem take_expand (xs : List WeightGroup) (k : ℕ) :
    ((expand xs).take k).sum = groupedTake k xs := by
  induction xs generalizing k with
  | nil => simp [expand,groupedTake]
  | cons g xs ih =>
    obtain ⟨w,c⟩ := g
    change (((List.replicate c w) ++ expand xs).take k).sum = _
    rw [List.take_append,List.sum_append,List.take_replicate,List.sum_replicate,List.length_replicate,ih]
    simp [groupedTake]

private theorem expand_sorted {xs : List WeightGroup} (h : xs.Pairwise (fun a b => a.1 ≥ b.1)) :
    (expand xs).Pairwise (· ≥ ·) := by
  induction xs with
  | nil => simp [expand]
  | cons g xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp h
    change ((List.replicate g.2 g.1) ++ expand xs).Pairwise _
    apply List.pairwise_append.mpr
    refine ⟨by simp,ih rest,?_⟩
    intro a ha b hb
    have eq := (List.mem_replicate.mp ha).2
    obtain ⟨q,hq,mem⟩ := List.mem_flatMap.mp hb
    simpa [eq,(List.mem_replicate.mp mem).2] using first q hq

private theorem flat_sum {α β : Type*} (xs : List α) (g : α → List β) (f : β → ℕ) :
    ((xs.flatMap g).map f).sum = (xs.map fun x => ((g x).map f).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem count_weight (xs : List ℕ) (t : ℕ) :
    xs.count t = (xs.map fun w => if w = t then 1 else 0).sum := by
  induction xs with
  | nil => simp
  | cons w xs ih => by_cases eq : w = t <;> simp [eq,ih,Nat.add_comm]

private theorem expanded_sum {r : ℕ} (copies : Fin r → ℕ) (weight : Fin r → Fin r → ℕ) (f : ℕ → ℕ) :
    ((expand (weightGroups copies weight)).map f).sum =
      ∑ l : Fin r, ∑ i : Fin r, if i < l then copies l * f (weight i l) else 0 := by
  rw [expand,flat_sum]
  simp only [List.map_replicate,List.sum_replicate,smul_eq_mul,weightGroups]
  simp only [List.flatten_eq_flatMap,flat_sum,List.map_ofFn,Function.comp_def]
  simp only [List.sum_ofFn]
  apply sum_congr rfl
  intro l _
  by_cases zero : copies l = 0
  · simp [zero]
  · simp only [zero,if_false,id_eq,flat_sum,List.map_ofFn,Function.comp_def,List.sum_ofFn]
    apply sum_congr rfl
    intro i _
    split <;> simp_all

theorem greatest_eq {r : ℕ} (J : Set (Mono r)) (d k : ℕ) (weight : Fin r → Fin r → ℕ) :
    greatest (classCount J d) weight k = topUpdates J d k weight := by
  classical
  let groups := weightGroups (classCount J d) weight
  let sorted := groups.mergeSort (fun a b => a.1 ≥ b.1)
  let ws := (candidateSlots J d).toList.map (fun s => weight s.2.1 s.1)
  have perm : (expand groups).Perm ws := by
    apply List.perm_iff_count.mpr
    intro t
    rw [count_weight,count_weight,expanded_sum]
    simp only [ws,List.map_map,Finset.sum_map_toList,candidateSlots,Finset.sum_sigma]
    apply sum_congr rfl
    intro l _
    change _ = ∑ s ∈ (Iio l) ×ˢ (range (classCount J d l)), (if weight s.1 l = t then 1 else 0 : ℕ)
    rw [← Finset.sum_filter, Finset.sum_product]
    apply sum_congr (by ext i; simp)
    intro i hi
    by_cases eq : weight i l = t <;> simp [eq]
  have lifted : (expand sorted).Perm ws := ((List.mergeSort_perm groups _).flatMap_right _).trans perm
  have order : sorted.Pairwise (fun a b => a.1 ≥ b.1) := by
    simpa only [sorted,decide_eq_true_eq] using List.pairwise_mergeSort (le := fun (a b : WeightGroup) => decide (a.1 ≥ b.1))
      (fun a b c h₁ h₂ => by simpa using le_trans (of_decide_eq_true h₂) (of_decide_eq_true h₁))
      (fun a b => by simpa using le_total b.1 a.1) groups
  have equal : expand sorted = ws.mergeSort (· ≥ ·) :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => Nat.le_antisymm h₂ h₁) (expand_sorted order)
      ws.sortedGE_mergeSort.pairwise (lifted.trans (List.mergeSort_perm ..).symm)
  change groupedTake k sorted = ((ws.mergeSort (· ≥ ·)).take k).sum
  rw [← take_expand, equal]

end F4Support.AffineReturns.SquareReplay.PriceEval
