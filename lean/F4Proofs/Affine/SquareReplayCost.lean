import F4Proofs.Affine.SparsePrefixGeometry
import F4Proofs.Affine.SquareReplayProfile

namespace F4Support.AffineReturns.SparseRow

open MvPolynomial DegreeCompletion SquareMQ Mono Finset
open scoped Classical

variable {K : Type*} [Field K] {n k d : ℕ} {J : Set (Mono (n+1))} {κ : Fin (n+1) → ℕ → ℝ}

/-- Apply the paper's interior witness caps and last-layer endpoint directly
to the update count. Each stage supplies its stored support degrees and layers. -/
theorem square_half_cost {head : Fin k → Mono (n+1)} (hJ : SquareStaircase J)
    (est : RowEstimates J κ) (hd : 3 ≤ d) (opening : OrderedOpening J head)
    (stored : Mono (n+1) → Poly K (n+1))
    (rows : ∀ i u, u ∈ (stored (head i)).support → RowTerm J (head i) u)
    (degrees : ℕ → Finset ℕ) (allowed : ∀ i u, u ∈ (stored (head i)).support →
      Mono.deg (u : Mono (n+1)) ∈ degrees (head i).deg)
    (last : Fin k → Fin (n+1)) (level : ∀ i, inLevel ((last i).val+1) (head i))
    (pos : ∀ i, 0 < head i (last i)) (older : ∀ i, (head i).deg < d)
    (cols : Finset (Mono (n+1))) (paths : ∀ c ∈ cols, AffinePath J d c)
    (layers : Finset ℕ) (layer : ∀ c ∈ cols, c.deg ∈ layers)
    {v : Mono (n+1)} (hv : SquareMQ.Minimal J v) (i l : Fin (n+1)) (lastPos : 0 < v l)
    (f : Poly K (n+1)) (raw : ∀ t ∈ f.support, RowTerm J v t)
    (order : List (Fin (pivotSet cols head).card)) (once : order.Nodup) :
    let piv := pivotLabel cols head
    let red := reducerProducts (stored ∘ head) head piv (firstAt cols head)
    let cap := squareCap J d
    let rowCap := fun j : Fin (n+1) => if j.val+1 ≤ l.val then
      min (cap j) (cutoff J (j.val+1) + if i.val < j.val+1 then 1 else 0) else cap j
    let entry := squareEntry J d
    let contribution := enteringCharge J degrees d entry
    updates (exponentColumns piv) red order (X i * f) ≤
      min (∑ b ∈ layers, prefixMass entry cap contribution (n+1) b)
        (∑ b ∈ layers, prefixMass entry rowCap contribution (n+1) b) := by
  classical
  intro piv red cap rowCap entry contribution
  have caps (c) (hc : c ∈ cols) := path_caps hJ est hd (paths c hc)
  have mem (a) : piv a ∈ cols := (mem_pivotSet.mp ((pivotSet cols head).equivFin.symm a).property).1
  apply le_min
  · apply (halfRow_updates_le hJ opening (stored ∘ head) rows hv lastPos f raw cols order once).trans
    exact reducer_prefix_bound hJ opening stored rows degrees allowed last level pos older cols _ layers
      entry cap (fun a _ => layer _ (mem a)) (fun a _ j => (caps _ (mem a) j).1)
      (fun a _ j => (caps _ (mem a) j).2)
  · exact halfRow_prefix_cost hJ opening stored rows degrees allowed last level pos older cols layers entry cap
      layer (fun c hc j => (caps c hc j).1) (fun c hc j => (caps c hc j).2) hv i l lastPos f raw order once

private theorem sublist_sum_take {xs ys : List ℕ} (s : xs.Sublist ys)
    (sorted : ys.Pairwise (· ≥ ·)) : xs.sum ≤ (ys.take xs.length).sum := by
  induction s with
  | slnil => simp
  | @cons left right a sub ih =>
    obtain ⟨big, tail⟩ := List.pairwise_cons.mp sorted
    apply (ih tail).trans
    cases sz : left.length with
    | zero => simp
    | succ b =>
      have enough : b < right.length := by have h := sub.length_le; omega
      rw [List.take_succ_cons, List.sum_cons, List.take_succ_eq_append_getElem enough, List.sum_append]
      simp only [List.sum_singleton]
      have le := big _ (List.getElem_mem (n := b) enough)
      omega
  | cons_cons a sub ih =>
    simpa [List.take_succ_cons] using Nat.add_le_add_left (ih (List.pairwise_cons.mp sorted).2) a

/-- Charge the most expensive z candidates, counting repeated weights.
Any retained original sublist, including the empty profile, fits this sum. -/
theorem retained_cost {α : Type*} (all keep : List α) (subset : keep.Sublist all)
    (work bound : α → ℕ) (perRow : ∀ x ∈ keep, work x ≤ bound x) :
    (keep.map work).sum ≤ (((all.map bound).mergeSort (· ≥ ·)).take keep.length).sum := by
  have actual (xs : List α) (h : ∀ x ∈ xs, work x ≤ bound x) :
      (xs.map work).sum ≤ (xs.map bound).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      exact Nat.add_le_add (h _ List.mem_cons_self)
        (ih (fun y hy => h _ (List.mem_cons_of_mem _ hy)))
  apply (actual keep perRow).trans
  let sorted := (all.map bound).mergeSort (· ≥ ·)
  have perm : sorted.Perm (all.map bound) := List.mergeSort_perm ..
  obtain ⟨chosen, rearrange, sub⟩ := (subset.map bound).subperm.trans perm.symm.subperm
  have le := sublist_sum_take sub (all.map bound).sortedGE_mergeSort.pairwise
  simpa only [rearrange.sum_eq, rearrange.length_eq, List.length_map] using le

/-- The recorded profile pays the largest homogeneous-rank-many candidate
bounds. Indexing by candidate preserves equal-cost and repeated original rows. -/
theorem profile_updates {α : Type*} {m : MonomialOrder (Fin (n+1))} (all : List α)
    (row : α → Poly K (n+1)) (work bound : α → ℕ) (perRow : ∀ x ∈ all, work x ≤ bound x) :
    let keep := (SquareReplay.profile m row all).1
    (keep.map work).sum ≤ (((all.map bound).mergeSort (· ≥ ·)).take
      (ResidualEchelon.extract m (all.map row)).length).sum := by
  intro keep
  obtain ⟨sub, size, _, full⟩ := SquareReplay.profile_spec (m := m) row all
  have rank : keep.length = (ResidualEchelon.extract m (all.map row)).length :=
    size.trans (congrArg List.length full)
  rw [← rank]
  exact retained_cost all keep sub work bound (fun x hx => perRow x (sub.subset hx))

end F4Support.AffineReturns.SparseRow
