import F4Proofs.Affine.ReturnTable

namespace F4Support.AffineReturns
open MvPolynomial Finset DegreeCompletion Pairs
variable {K : Type*} [Field K] {r k e : ℕ}

/-- Equal-lcm tie breaking at insertion chooses the first divisor of the
pair column. Appending later rows preserves that choice. -/
theorem retained_first_divisor {a : ℕ} (embed : Fin a ↪o Fin k)
    (prefixRows : ∀ i j, j < embed i → ∃ l, embed l = j)
    (head : Fin k → Mono r) (v : Mono r) (i : Fin a)
    (pick : retained (head ∘ embed) v i) :
    ∀ j < embed i, ¬ head j ≤ mlcm (head (embed i)) v := by
  intro j lt dvd
  obtain ⟨l,rfl⟩ := prefixRows i j lt
  have bound := mlcm_le dvd (le_mlcm_right (head (embed i)) v)
  have ne := pick.2 l (embed.lt_iff_lt.mp lt)
  exact pick.1 ⟨l,lt_of_le_of_ne bound ne⟩

namespace ReturnTable

/-- For a retained pair at x_l LM(g), the actual two polynomial halves
are the table's first reducer and its extra row x_l g, respectively. -/
theorem selected_halves (B : ReturnTable K r k e) {a : ℕ} (embed : Fin a ↪o Fin k)
    (prefixRows : ∀ i j, j < embed i → ∃ l, embed l = j) (i : Fin a)
    (p : Fin r × Fin B.active.length) (one : B.order.Monic (B.active.get p.2))
    (pick : retained (B.head ∘ embed) (B.order.degree (B.active.get p.2)) i)
    (shape : mlcm (B.head (embed i)) (B.order.degree (B.active.get p.2)) =
      timesVar (B.order.degree (B.active.get p.2)) p.1) :
    let T := Finsupp.equivFunOnFinite.symm (timesVar (B.order.degree (B.active.get p.2)) p.1)
    ∃ j, exponentColumns B.pivot j = T ∧ B.first j = embed i ∧
      halfRow B.order (B.stored (embed i)) T = B.reducers j ∧
      halfRow B.order (B.active.get p.2) T = extraProducts B.active p := by
  classical
  intro T
  let g := B.active.get p.2
  have var : T - B.order.degree g = Finsupp.single p.1 1 := by
    ext l
    change (B.order.degree g l + (if l = p.1 then 1 else 0)) - B.order.degree g l = _
    by_cases eq : l = p.1 <;> simp [eq]
  have half : halfRow B.order g T = extraProducts B.active p := by
    rw [halfRow,var]
    rfl
  have div : B.order.degree g ≤ T := fun l => Nat.le_add_right ..
  have hh := half_head B.order one div
  have nz := B.order.degree_mem_support hh.2.ne_zero
  rw [hh.1,half] at nz
  have inCols := (B.column_spec (T : Mono r)).mpr (.seed ⟨p,T,nz,rfl⟩)
  have atT : (T : Mono r) = mlcm (B.head (embed i)) (B.order.degree g) := shape.symm
  have dvd : B.head (embed i) ≤ (T : Mono r) := atT ▸ le_mlcm_left _ _
  let pivot : ↥(pivotSet B.columns B.head) := ⟨T,mem_pivotSet.mpr ⟨inCols,embed i,dvd⟩⟩
  let j := (pivotSet B.columns B.head).equivFin pivot
  have label : B.pivot j = (T : Mono r) := congrArg Subtype.val
    ((pivotSet B.columns B.head).equivFin.symm_apply_apply pivot)
  obtain ⟨found,early⟩ := firstAt_spec B.columns B.head j
  have first : B.first j = embed i := by
    apply le_antisymm
    · exact le_of_not_gt (fun lt => early _ lt (show B.head (embed i) ≤ B.pivot j by rwa [label]))
    · exact le_of_not_gt (fun lt => retained_first_divisor embed prefixRows B.head _ i pick _ lt
        ((label.trans atT) ▸ found))
  have col : exponentColumns B.pivot j = T := Finsupp.ext (congrFun label)
  refine ⟨j,col,first,?_,half⟩
  unfold reducers reducerProducts quotientMonomial halfRow
  rw [first]
  apply congrArg (fun u : Exp r => monomial u 1 * B.stored (embed i))
  ext l
  exact congrArg (fun u : Mono r => u l - B.head (embed i) l) label.symm

end ReturnTable
end F4Support.AffineReturns
