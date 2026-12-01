import F4Proofs.Affine.ReturnHalves

namespace F4Support.AffineReturns
open MvPolynomial Finset DegreeCompletion Pairs
variable {K : Type*} [Field K] {r k e : ℕ}

private theorem preColumn_of_seeds {head : Fin k → Mono r} {tails : Fin k → Set (Mono r)}
    {s t : Set (Mono r)} (seeds : ∀ u ∈ s, PreColumn head tails t u) {v : Mono r}
    (present : PreColumn head tails s v) : PreColumn head tails t v := by
  induction present with
  | seed h => exact seeds _ h
  | reduce _ dvd early tail ih => exact .reduce ih dvd early tail

namespace ReturnTable

/-- The two selected halves seed exactly the table's column closure. -/
theorem matrix_columns (B : ReturnTable K r k e) (pairs : Set (Poly K r))
    (extras : Set.range (extraProducts B.active) ⊆ pairs)
    (halves : pairs ⊆ Set.range B.reducers ∪ Set.range (extraProducts B.active)) :
    ∀ u, PreColumn B.head B.tails {v | ∃ f ∈ pairs, ∃ a ∈ f.support, (a : Mono r) = v} u ↔
      u ∈ B.columns := by
  intro u
  rw [B.column_spec]
  constructor
  · apply preColumn_of_seeds
    rintro _ ⟨f,hf,a,ha,rfl⟩
    exact (B.column_spec _).mp (B.support_present (halves hf) ha)
  · apply preColumn_of_seeds
    rintro _ ⟨p,a,ha,rfl⟩
    exact .seed ⟨_,extras ⟨p,rfl⟩,a,ha,rfl⟩

/-- Seeding preprocessing with both halves gives exactly the table rows
when every extra half is selected and the other halves are table reducers.
This equality is for the polynomials, before taking a row space. -/
theorem matrix_rows (B : ReturnTable K r k e) (pairs : Set (Poly K r))
    (extras : Set.range (extraProducts B.active) ⊆ pairs)
    (halves : pairs ⊆ Set.range B.reducers ∪ Set.range (extraProducts B.active)) :
    matrixRows B.order B.stored pairs =
      Set.range B.reducers ∪ Set.range (extraProducts B.active) := by
  have same := B.matrix_columns pairs extras halves
  have half (j) : halfRow B.order (B.stored (B.first j)) (exponentColumns B.pivot j) = B.reducers j := by
    unfold reducers reducerProducts quotientMonomial halfRow
    apply congrArg (fun u : Exp r => monomial u 1 * B.stored (B.first j))
    ext l
    rfl
  ext v
  constructor
  · rintro (seed | ⟨T,present,i,dvd,early,rfl⟩)
    · exact halves seed
    · let p : ↥(pivotSet B.columns B.head) := ⟨T, mem_pivotSet.mpr ⟨(same T).mp present,i,dvd⟩⟩
      let j := (pivotSet B.columns B.head).equivFin p
      have label : B.pivot j = (T : Mono r) := congrArg Subtype.val
        ((pivotSet B.columns B.head).equivFin.symm_apply_apply p)
      have col : exponentColumns B.pivot j = T := Finsupp.ext (congrFun label)
      obtain ⟨found,first⟩ := firstAt_spec B.columns B.head j
      have eq : B.first j = i := by
        apply le_antisymm
        · exact le_of_not_gt (fun lt => first _ lt (show B.head i ≤ B.pivot j by rwa [label]))
        · exact le_of_not_gt (fun lt => early _ lt (show B.head (B.first j) ≤ (T : Mono r) by
            rwa [← label]))
      exact Or.inl ⟨j,by rw [← half,col,eq]⟩
  · rintro (⟨j,rfl⟩ | hextra)
    · right
      have hp := ((pivotSet B.columns B.head).equivFin.symm j).property
      have present := (same (B.pivot j)).mpr (mem_pivotSet.mp hp).1
      obtain ⟨dvd,early⟩ := firstAt_spec B.columns B.head j
      exact ⟨exponentColumns B.pivot j,present,B.first j,dvd,early,half j⟩
    · exact Or.inl (extras hextra)

/-- Instantiate the matrix equality with one retained pair per variable and
active row. Each occurrence can have a different insertion prefix. -/
theorem selected_matrix_rows (B : ReturnTable K r k e)
    (P : Type*) (key : P → Fin r × Fin B.active.length) (all : Function.Surjective key)
    (size : P → ℕ) (embed : ∀ p, Fin (size p) ↪o Fin k)
    (prefixRows : ∀ p i j, j < embed p i → ∃ l, embed p l = j)
    (endpoint : ∀ p, Fin (size p)) (one : ∀ j, B.order.Monic (B.active.get j))
    (pick : ∀ p, retained (B.head ∘ embed p) (B.order.degree (B.active.get (key p).2)) (endpoint p))
    (shape : ∀ p, mlcm (B.head (embed p (endpoint p))) (B.order.degree (B.active.get (key p).2)) =
      timesVar (B.order.degree (B.active.get (key p).2)) (key p).1) :
    let T := fun p => Finsupp.equivFunOnFinite.symm
      (mlcm (B.head (embed p (endpoint p))) (B.order.degree (B.active.get (key p).2)))
    let left := fun p => halfRow B.order (B.stored (embed p (endpoint p))) (T p)
    let right := fun p => halfRow B.order (B.active.get (key p).2) (T p)
    matrixRows B.order B.stored (Set.range left ∪ Set.range right) =
      Set.range B.reducers ∪ Set.range (extraProducts B.active) := by
  intro T left right
  have halves (p) : left p ∈ Set.range B.reducers ∧ right p = extraProducts B.active (key p) := by
    obtain ⟨j,_,_,l,h⟩ := B.selected_halves (embed p) (prefixRows p) (endpoint p) (key p)
      (one _) (pick p) (shape p)
    dsimp only [left,right,T]
    rw [shape p]
    exact ⟨⟨j,l.symm⟩,h⟩
  apply B.matrix_rows
  · rintro _ ⟨j,rfl⟩
    obtain ⟨p,rfl⟩ := all j
    exact Or.inr ⟨p,(halves p).2⟩
  · rintro _ (⟨p,rfl⟩ | ⟨p,rfl⟩)
    · exact Or.inl (halves p).1
    · exact Or.inr ⟨key p,(halves p).2.symm⟩

end ReturnTable
end F4Support.AffineReturns
