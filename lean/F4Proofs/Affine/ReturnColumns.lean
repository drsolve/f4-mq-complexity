import F4Proofs.Affine.ReturnLayerStep
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace F4Support.AffineReturns
open MvPolynomial Finset DegreeCompletion Pairs Mono
open scoped Classical
variable {K : Type*} [Field K] {r k : ℕ}

/-- All present columns are finitely enumerable because affine preprocessing
does not increase total degree. Reducible columns are the Schur pivot block. -/
noncomputable def presentSet (head : Fin k → Mono r) (tail : Fin k → Set (Mono r))
    (seed : Set (Mono r)) (d : ℕ) : Finset (Mono r) := by
  classical
  exact ((range (d+1)).biUnion (degSlice r)).filter (PreColumn head tail seed)

theorem mem_presentSet {head : Fin k → Mono r} {tail : Fin k → Set (Mono r)}
    {seed : Set (Mono r)} {d : ℕ} (small : ∀ v ∈ seed, v.deg ≤ d)
    (tails : ∀ i v, v ∈ tail i → v.deg ≤ (head i).deg) (u : Mono r) :
    u ∈ presentSet head tail seed d ↔ PreColumn head tail seed u := by
  classical
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨u.deg,mem_range.mpr (Nat.lt_succ_of_le
      (preColumn_degree_le head tail seed small tails h)),mem_degSlice.mpr rfl⟩,h⟩

noncomputable def pivotSet (cols : Finset (Mono r)) (head : Fin k → Mono r) :=
  cols.filter (fun u => ∃ i, head i ≤ u)

theorem mem_pivotSet {cols : Finset (Mono r)} {head : Fin k → Mono r} {u : Mono r} :
    u ∈ pivotSet cols head ↔ u ∈ cols ∧ ∃ i, head i ≤ u := by classical simp [pivotSet]

noncomputable def pivotLabel (cols : Finset (Mono r)) (head : Fin k → Mono r)
    (j : Fin (pivotSet cols head).card) : Mono r :=
  ((pivotSet cols head).equivFin.symm j).val

noncomputable def tailLabel (cols : Finset (Mono r)) (head : Fin k → Mono r)
    (j : ↥(cols \ pivotSet cols head)) : Exp r := Finsupp.equivFunOnFinite.symm j.val

theorem column_partition (cols : Finset (Mono r)) (head : Fin k → Mono r) :
    let f := Sum.elim (exponentColumns (pivotLabel cols head)) (tailLabel cols head)
    Function.Injective f ∧ ∀ u : Exp r, u ∈ Set.range f ↔ (u : Mono r) ∈ cols := by
  classical
  intro f
  let P := pivotSet cols head
  let pivot := pivotLabel cols head
  have pMem (i) : pivot i ∈ P := (P.equivFin.symm i).property
  have inj : Function.Injective pivot := fun i j eq => P.equivFin.symm.injective (Subtype.ext eq)
  have lhs (i) : (f (.inl i) : Mono r) = pivot i := Finsupp.equivFunOnFinite.apply_symm_apply _
  have rhs (j) : (f (.inr j) : Mono r) = j.val := Finsupp.equivFunOnFinite.apply_symm_apply _
  constructor
  · intro x y eq
    have h := congrArg (fun u : Exp r => (u : Mono r)) eq
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (inj ((lhs i).symm.trans (h.trans (lhs j))))
      | inr j => exact ((mem_sdiff.mp j.property).2 (((lhs i).symm.trans (h.trans (rhs j))) ▸ pMem i)).elim
    | inr i =>
      cases y with
      | inl j => exact ((mem_sdiff.mp i.property).2 (((lhs j).symm.trans (h.symm.trans (rhs i))) ▸ pMem j)).elim
      | inr j => exact congrArg Sum.inr (Subtype.ext ((rhs i).symm.trans (h.trans (rhs j))))
  · intro u
    constructor
    · rintro ⟨i,rfl⟩
      cases i with
      | inl j => exact lhs j ▸ (mem_pivotSet.mp (pMem j)).1
      | inr j => exact rhs j ▸ (mem_sdiff.mp j.property).1
    · intro h
      by_cases hp : (u : Mono r) ∈ P
      · let v : P := ⟨u,hp⟩
        refine ⟨.inl (P.equivFin v),Finsupp.ext (congrFun ?_)⟩
        rw [lhs]
        exact congrArg Subtype.val (P.equivFin.symm_apply_apply v)
      · exact ⟨.inr ⟨u,mem_sdiff.mpr ⟨h,hp⟩⟩,Finsupp.equivFunOnFinite.symm_apply_apply u⟩

noncomputable def firstAt (cols : Finset (Mono r)) (head : Fin k → Mono r)
    (j : Fin (pivotSet cols head).card) : Fin k := by
  let candidates := univ.filter (fun i => head i ≤ pivotLabel cols head j)
  apply candidates.min'
  obtain ⟨i,hi⟩ := (mem_pivotSet.mp ((pivotSet cols head).equivFin.symm j).property).2
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

theorem firstAt_spec (cols : Finset (Mono r)) (head : Fin k → Mono r)
    (j : Fin (pivotSet cols head).card) :
    head (firstAt cols head j) ≤ pivotLabel cols head j ∧
      ∀ i < firstAt cols head j, ¬ head i ≤ pivotLabel cols head j := by
  let candidates := univ.filter fun i => head i ≤ pivotLabel cols head j
  have ne : candidates.Nonempty := by
    obtain ⟨i,hi⟩ := (mem_pivotSet.mp ((pivotSet cols head).equivFin.symm j).property).2
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  change head (candidates.min' ne) ≤ _ ∧ _
  exact ⟨(mem_filter.mp (min'_mem candidates ne)).2,fun i lt hi =>
    lt.not_ge (min'_le candidates i (mem_filter.mpr ⟨mem_univ _,hi⟩))⟩

/-- No ordering of the enumeration is needed: the largest participating head
detects any nontrivial combination on a pivot column, even after restriction. -/
theorem reducer_block_isUnit {n : ℕ} (m : MonomialOrder (Fin r))
    (stored : Fin k → Poly K r) (head : Fin k → Mono r)
    (heads : ∀ i, (m.degree (stored i) : Mono r) = head i) (monic : ∀ i, m.Monic (stored i))
    (column : Fin n → Mono r) (distinct : Function.Injective column) (first : Fin n → Fin k)
    (dvd : ∀ j, head (first j) ≤ column j) :
    IsUnit (coeffBlock (reducerProducts stored head column first) (exponentColumns column)) := by
  classical
  let v := reducerProducts stored head column first
  let u := exponentColumns column
  have shape (j) : m.degree (v j) = u j ∧ m.Monic (v j) := by
    have dv : m.degree (stored (first j)) ≤ u j := fun i => by
      change (m.degree (stored (first j)) : Mono r) i ≤ _
      rw [heads]; exact dvd j i
    have hh := half_head m (monic (first j)) dv
    have eq : v j = halfRow m (stored (first j)) (u j) := by
      unfold v reducerProducts quotientMonomial halfRow
      apply congrArg (fun a : Exp r => monomial a 1 * stored (first j))
      ext i
      change column j i - head (first j) i = column j i - (m.degree (stored (first j))) i
      rw [← congrFun (heads (first j)) i]
    exact eq ▸ hh
  rw [← Matrix.linearIndependent_rows_iff_isUnit,Fintype.linearIndependent_iff]
  intro c eq j
  by_contra nz
  have inj : Function.Injective (fun i => m.degree (v i)) := by
    intro i l h
    change m.degree (v i) = m.degree (v l) at h
    rw [(shape i).1,(shape l).1] at h
    exact distinct (by simpa [u,exponentColumns] using congrArg Finsupp.equivFunOnFinite h)
  obtain ⟨i,nonzero,hi⟩ := combination_head v (fun l => (shape l).2) inj c ⟨j,nz⟩
  apply (m.coeff_degree_ne_zero_iff.mpr nonzero)
  rw [hi,(shape i).1,coeff_sum]
  have z := congrFun eq i
  simpa [Matrix.row,coeffBlock,Pi.smul_apply,Finset.sum_apply,coeff_smul,v,u] using z

end F4Support.AffineReturns
