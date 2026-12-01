import F4Proofs.Affine.ReturnEchelon

namespace F4Support.AffineReturns
open MvPolynomial Finset Pairs DegreeCompletion Mono
open scoped Classical

variable {K : Type*} [Field K] {r : ℕ}

theorem ofFn_append_rows {α : Type*} {n : ℕ} (old : Fin n → α) (rows : List α) :
    List.ofFn (Fin.addCases old rows.get) = List.ofFn old ++ rows := by
  rw [List.ofFn_add]
  have left (i : Fin n) : Fin.addCases old rows.get (i.castLE (Nat.le_add_right n rows.length)) = old i :=
    Fin.addCases_left i
  simp only [left,Fin.addCases_right,List.ofFn_get]

/-- Data shared by all returns after the first homogeneous fall. -/
structure ReturnBoundary (F : Fin (r+1) → Poly K r) where
  order : MonomialOrder.{0,0} (Fin (r+1))
  state : RoundState (r+1) K
  H : Fin (r+1) → Poly K (r+1)
  quadratic : ∀ i, (H i).IsHomogeneous 2
  specialize : ∀ i, setLastOne (H i) = F i
  start : List (Poly K (r+1))
  run : MatrixRun order start state
  one : ∀ p ∈ start, order.Monic p
  distinct : Set.InjOn order.degree {p | p ∈ start}
  inputs : Submodule.span K (Set.range start.get) = Submodule.span K (Set.range H)
  later : ∀ q ∈ state.queue, (r+1)/2 < (mlcm q.1 q.2).deg

variable {F : Fin (r+1) → Poly K r} {J : Set (Mono r)}

/-- Storage immediately after filling degree e. Indices before oldEnd
are ordinary rows. Indices from layerStart onwards are the active layer.
The two degree-coverage bounds refer to these insertion prefixes. -/
structure FilledStorage (C : ReturnBoundary F) (J : Set (Mono r)) (e : ℕ) where
  size : ℕ
  table : ReturnTable K r size e
  graded : ∀ p : Poly K r, (table.order.degree p).degree = p.totalDegree
  oldEnd : ℕ
  layerStart : ℕ
  suffixRows : ∃ prefixRows : List (Poly K r), prefixRows.length = layerStart ∧
    List.ofFn table.stored = prefixRows ++ table.active
  bounds : oldEnd ≤ layerStart ∧ layerStart ≤ size
  cost : Fin size → ℕ
  cert : ∀ i, table.stored i ∈ certificates F (cost i)
  ordinary : ∀ i : Fin size, i.val < oldEnd → cost i ≤ (table.head i).deg
  previous : ∀ i : Fin size, oldEnd ≤ i.val → i.val < layerStart →
    e+1 ≤ (table.head i).deg ∧ cost i ≤ r+1-e+1
  current : ∀ i : Fin size, layerStart ≤ i.val → (table.head i).deg = e ∧ cost i ≤ r+1-e+1
  kept : ∀ g ∈ C.state.rows, ∃ i, table.head i ≤ (dropExp (C.order.degree g) : Mono r)
  minimal : ∀ u, SquareMQ.Minimal J u → ∃ i, table.head i ≤ u
  upper : ∀ u : Mono r, u.deg = e+1 → ∃ i : Fin size, i.val < layerStart ∧ table.head i ≤ u
  filled : ∀ u : Mono r, u.deg = e → ∃ i, table.head i ≤ u
  fit : ∀ p ∈ table.active, p.totalDegree ≤ r+1-e
  kernel : rowClasses F _ table.active fit = LinearMap.ker (nextZ F (r+1-e))

namespace FilledStorage
variable {C : ReturnBoundary F} {b : ℕ}

theorem result_of_output (S : FilledStorage C J (b+1)) (A : ReturnHypotheses F) (low : 2*(b+1) ≤ r+1)
    {rows : List (Poly K r)} (output : S.table.EchelonOutput rows) :
    (∃ fit, rowClasses F (r+1-b) rows fit = LinearMap.ker (nextZ F (r+1-b))) ∧
    rows.length = layer (r+1) b ∧ ∀ p ∈ Submodule.span K (Set.range rows.get), p ≠ 0 →
      p.totalDegree = b ∧ ∀ d, p ∈ certificates F d ↔ r+1-b+1 ≤ d := by
  obtain ⟨out,one,_,unique⟩ := output
  apply S.table.propagate A low C.H C.quadratic C.specialize C.run C.one C.distinct C.inputs
    (fun q hq => lt_of_le_of_lt (by omega) (C.later q hq)) S.kept S.cost S.cert S.ordinary
    _ _ S.upper S.filled S.fit S.kernel out one unique
  · intro i h lo
    obtain ⟨degree,time⟩ := S.previous i h lo
    exact ⟨degree,by omega⟩
  · intro i h
    obtain ⟨degree,time⟩ := S.current i h
    exact ⟨degree,by omega⟩

theorem step_result (S : FilledStorage C J (b+1)) (A : ReturnHypotheses F) (low : 2*(b+1) ≤ r+1) :
    let rows := S.table.extracted
    (∃ fit, rowClasses F (r+1-b) rows fit = LinearMap.ker (nextZ F (r+1-b))) ∧
    rows.length = layer (r+1) b ∧ ∀ p ∈ Submodule.span K (Set.range rows.get), p ≠ 0 →
      p.totalDegree = b ∧ ∀ d, p ∈ certificates F d ↔ r+1-b+1 ≤ d := S.result_of_output A low S.table.extracted_spec

/-- Append every extracted row, in echelon order. Old certificates keep
their witnesses, and new certificates use the one-step kernel result. -/
noncomputable def appendOutput (S : FilledStorage C J (b+1)) (A : ReturnHypotheses F)
    (low : 2*(b+1) ≤ r+1) (hilbert : (SquareMQ.standardSlice J b).card = layer (r+1) b)
    (rows : List (Poly K r)) (output : S.table.EchelonOutput rows) : FilledStorage C J b := by
  let B := S.table
  have res := S.result_of_output A low output
  have out := output.1
  have one := output.2.1
  have unique := output.2.2.2
  have props (i : Fin rows.length) := res.2.2 (rows.get i)
    (Submodule.subset_span (Set.mem_range_self i)) (one i).ne_zero
  have hdeg (i : Fin rows.length) : Mono.deg (B.order.degree (rows.get i)) = b :=
    (exp_degree _).trans ((S.graded _).trans (props i).1)
  let next : ReturnTable K r (S.size + rows.length) b := {
    order := B.order
    stored := Fin.addCases B.stored rows.get
    active := rows
    monic := Fin.addCases (by simpa using B.monic) (by simpa using one)
    graded := fun i => (S.graded _).ge
    activeFit := fun p hp => by obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp; exact (props i).1.le }
  have past (i : Fin S.size) : next.head (i.castAdd rows.length) = B.head i := by
    simp [next,ReturnTable.head]
  have added (j : Fin rows.length) : next.head (j.natAdd S.size) = (B.order.degree (rows.get j) : Mono r) := by
    simp [next,ReturnTable.head]
  let cost : Fin (S.size+rows.length) → ℕ := Fin.addCases S.cost (fun _ => r+1-b+1)
  refine {
    size := S.size + rows.length, table := next, graded := S.graded, oldEnd := S.oldEnd,
    layerStart := S.size, suffixRows := ⟨List.ofFn B.stored,by simp,ofFn_append_rows B.stored rows⟩, bounds := ⟨S.bounds.1.trans S.bounds.2,Nat.le_add_right ..⟩,
    cost := cost, cert := ?_, ordinary := ?_, previous := ?_, current := ?_, kept := ?_,
    minimal := ?_, upper := ?_, filled := ?_, fit := res.1.choose, kernel := res.1.choose_spec }
  · apply Fin.addCases
    · simpa [next,cost] using S.cert
    · simpa [next,cost] using (fun i : Fin rows.length => ((props i).2 _).mpr le_rfl)
  · apply Fin.addCases
    · intro i h
      simpa [cost,past] using S.ordinary i h
    · intro j h
      have := S.bounds
      simp at h
      omega
  · apply Fin.addCases
    · intro i h _
      by_cases early : i.val < S.layerStart
      · obtain ⟨d,t⟩ := S.previous i h early
        rw [past]
        simp only [cost,Fin.addCases_left]
        exact ⟨(Nat.le_succ _).trans d,by omega⟩
      · obtain ⟨d,t⟩ := S.current i (by omega)
        rw [past,d]
        exact ⟨le_rfl,by simpa [cost] using (show S.cost i ≤ r+1-b+1 by omega)⟩
    · intro j _ h
      simp at h
  · apply Fin.addCases
    · intro i h
      exact False.elim (i.isLt.not_ge h)
    · intro j _
      rw [added,hdeg]
      simp [cost]
  · intro g hg
    obtain ⟨i,h⟩ := S.kept g hg
    exact ⟨_,(past i).symm ▸ h⟩
  · intro g hg
    obtain ⟨i,h⟩ := S.minimal g hg
    exact ⟨_,(past i).symm ▸ h⟩
  · intro u hu
    obtain ⟨i,h⟩ := S.filled u hu
    exact ⟨i.castAdd _,i.isLt,(past i).symm ▸ h⟩
  · intro u hu
    by_cases hj : u ∈ J
    · obtain ⟨g,hg,div⟩ := SquareMQ.exists_minimal_divisor hj
      obtain ⟨i,h⟩ := S.minimal g hg
      exact ⟨i.castAdd _,(past i).symm ▸ h.trans div⟩
    · have all := B.fills_standard_layer J out S.minimal hilbert res.2.1
        (fun p hp nz => (res.2.2 p hp nz).1) (fun _ => S.graded _) one unique
      have mem : u ∈ SquareMQ.standardSlice J b := mem_filter.mpr ⟨mem_degSlice.mpr hu,hj⟩
      rw [← all] at mem
      obtain ⟨i,_,hi⟩ := mem_image.mp mem
      exact ⟨i.natAdd _,((added i).trans hi).le⟩

noncomputable abbrev advance (S : FilledStorage C J (b+1)) (A : ReturnHypotheses F)
    (low : 2*(b+1) ≤ r+1) (hilbert : (SquareMQ.standardSlice J b).card = layer (r+1) b) :=
  S.appendOutput A low hilbert S.table.extracted S.table.extracted_spec

end FilledStorage
end F4Support.AffineReturns
