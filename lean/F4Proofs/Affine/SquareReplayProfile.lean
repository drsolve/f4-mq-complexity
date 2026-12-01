import F4Proofs.Affine.SquareReplayTrace

namespace F4Support.AffineReturns.SquareReplay

open MvPolynomial DegreeCompletion ResidualEchelon Finset
open scoped Classical

variable {K : Type*} [Field K] {r d : ℕ} {m : MonomialOrder (Fin r)}

/-- Inserting an original row either leaves the echelon unchanged or creates
exactly one pivot. Test the actual insertion, including exact zero residuals. -/
private theorem insert_size (qs : List (Poly K r)) (p : Poly K r) :
    insertRow m qs p = qs ∨ (insertRow m qs p).length = qs.length+1 := by
  classical
  induction qs generalizing p with
  | nil => by_cases hp : p = 0 <;> simp [insertRow, hp]
  | cons q qs ih =>
    rw [insertRow]
    split
    · exact Or.inl rfl
    · split
      · exact Or.inr rfl
      · rcases ih _ with eq | size
        · exact Or.inl (congrArg (q :: ·) eq)
        · exact Or.inr (congrArg Nat.succ size)

/-- Record the original target when it contributes a new pivot, in the
same processing order as extract. The second component is the cached echelon. -/
noncomputable def profile {α : Type*} (m : MonomialOrder (Fin r)) (row : α → Poly K r) :
    List α → List α × List (Poly K r)
  | [] => ([], [])
  | x :: xs => by
      classical
      let (ids, old) := profile m row xs
      let next := insertRow m old (row x)
      exact (if next = old then ids else x :: ids, next)

theorem profile_spec {α : Type*} (row : α → Poly K r) (xs : List α) :
    let (keep, out) := profile m row xs
    keep.Sublist xs ∧ keep.length = out.length ∧ extract m (keep.map row) = out ∧
      out = extract m (xs.map row) := by
  classical
  induction xs with
  | nil => exact ⟨.slnil, rfl, rfl, rfl⟩
  | cons x xs ih =>
    generalize h : profile m row xs = result
    obtain ⟨ids, old⟩ := result
    rw [h] at ih
    obtain ⟨sub, size, used, full⟩ := ih
    rw [profile, h]
    by_cases eq : insertRow m old (row x) = old
    · simp only [if_pos eq]
      exact ⟨sub.cons _, size.trans (congrArg List.length eq.symm), used.trans eq.symm,
        by rw [full]; rfl⟩
    · simp only [if_neg eq]
      obtain same | grow := insert_size old (row x) (m := m)
      · exact (eq same).elim
      exact ⟨sub.cons_cons _, (congrArg Nat.succ size).trans grow.symm, by simp [extract, used],
        by rw [full]; rfl⟩

private theorem echelon_span (xs : List (Poly K r)) :
    Submodule.span K (Set.range (extract m xs).get) = Submodule.span K (Set.range xs.get) := by
  have mem := (extract_spec m xs).2.2
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨i, rfl⟩
    exact (mem _).mpr (fun _ h => Submodule.subset_span (List.mem_iff_get.mp h)) _ (List.get_mem ..)
  · rintro _ ⟨i, rfl⟩
    exact (mem _).mp (fun _ h => Submodule.subset_span (List.mem_iff_get.mp h)) _ (List.get_mem ..)

/-- The recorded original rows are linearly independent and span all
candidate residuals, including when the input family has repeated rows. -/
theorem profile_basis {α : Type*} (row : α → Poly K r) (xs : List α) :
    let kept := (profile m row xs).1.map row
    LinearIndependent K kept.get ∧
      Submodule.span K (Set.range kept.get) = Submodule.span K (Set.range (xs.map row).get) := by
  intro kept
  obtain ⟨sub, size, used, full⟩ := profile_spec (m := m) row xs
  let out := extract m (xs.map row)
  have eq : extract m kept = out := used.trans full
  have span := echelon_span (m := m) kept
  rw [eq] at span
  have monic := (extract_spec m (xs.map row)).1
  have sorted := (extract_spec m (xs.map row)).2.1
  have li : LinearIndependent K out.get := by
    apply independent_of_distinct_monic_heads _ (fun i => monic _ (List.get_mem ..))
    intro i j same
    rcases lt_trichotomy i j with lt | equal | gt
    · exact ((sorted.rel_get_of_lt lt).ne (congrArg m.toSyn same.symm)).elim
    · exact equal
    · exact ((sorted.rel_get_of_lt gt).ne (congrArg m.toSyn same)).elim
  refine ⟨linearIndependent_iff_card_eq_finrank_span.mpr ?_, span.symm.trans (echelon_span _)⟩
  rw [Set.finrank, ← span, finrank_span_eq_card li, Fintype.card_fin, Fintype.card_fin, List.length_map]
  exact size.trans (congrArg List.length full)

/-- Produce a learned round from the original homogeneous Schur targets
and the ordinary homogeneous matrix output, computing the retained indices. -/
noncomputable def Learned.ofCandidates {h : RoundState r K} (B : MatrixRound m h d)
    (S : SymbolicBatch m h.rows.get (Ideal.ofList h.rows) (pairSeeds m (selectedRows m h d)) d)
    (all : List Target) (valid : ∀ t ∈ all, t.Valid m h d)
    (out : extract m (all.map (fun t => sweep S.reducers (t.row m h.rows))) = B.newRows) : Learned m h d := by
  let row := fun t : Target => sweep S.reducers (t.row m h.rows)
  generalize eq : profile m row all = result
  obtain ⟨keep, ys⟩ := result
  have spec := profile_spec (m := m) row all
  rw [eq] at spec
  obtain ⟨sub, size, selected, full⟩ := spec
  exact ⟨B, S, keep, size.trans (congrArg List.length (full.trans out)), fun t ht => valid t (sub.subset ht),
    selected.trans (full.trans out)⟩

/-- In a degree-ordered opening the replay row count equals the number of
new minimal generators in the selected degree. Heads already in storage
are excluded explicitly so the formula also applies at other openings. -/
theorem Learned.count_minimal {h : RoundState r K} {L : List (Poly K r)} (R : Learned m h d)
    (run : MatrixRun m L h) (distinct : Set.InjOn m.degree {f | f ∈ L})
    (one : ∀ f ∈ L, m.Monic f) (hom : ∀ f ∈ L, f.IsHomogeneous (m.degree f).degree)
    (batch : (selectedEdges h d).Nonempty)
    (minimum : ∀ e ∈ h.queue, d ≤ (Pairs.mlcm e.1 e.2).deg) :
    R.targets.length = ((degSlice r d).filter (fun u =>
      SquareMQ.Minimal (homogeneousHeads m (Ideal.span (Set.range L.get))) u ∧ u ∉ headsOf m h.rows)).card := by
  classical
  let B := R.matrix
  have nd : (headsOf m B.newRows).Nodup := B.output_heads_nodup.sublist ((List.filter_sublist ..).map _)
  let fresh := (degSlice r d).filter (fun u => SquareMQ.Minimal (homogeneousHeads m (Ideal.span (Set.range L.get))) u ∧ u ∉ headsOf m h.rows)
  change R.targets.length = fresh.card
  have eq : (headsOf m B.newRows).toFinset = fresh := by
    ext u
    change u ∈ (headsOf m B.newRows).toFinset ↔ u ∈ Finset.filter _ (degSlice r d)
    rw [List.mem_toFinset, mem_filter, mem_degSlice]
    constructor
    · intro hu
      obtain ⟨g, hg, same⟩ := List.mem_map.mp hu
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_filter.mp hg).1
      have deg : u.deg = d := same ▸ (exp_degree _).trans (B.degree i)
      exact ⟨deg, (run.new_minimal B distinct one hom batch minimum deg).mp hu⟩
    · rintro ⟨deg, fresh⟩
      exact (run.new_minimal B distinct one hom batch minimum deg).mpr fresh
  rw [← eq, List.toFinset_card_of_nodup nd, R.rankSize, headsOf, List.length_map]

private theorem earlier_heads {h : RoundState r K} {L : List (Poly K r)}
    (run : MatrixRun m L h) (active : (selectedEdges h d).Nonempty) :
    ∀ p ∈ h.rows, p ∈ L ∨ (m.degree p).degree < d := by
  induction run generalizing d with
  | start => exact fun _ hp => Or.inl hp
  | @step s e prev B minimum wasActive ih =>
    obtain ⟨edge, he⟩ := active
    obtain ⟨pending, atDegree⟩ := mem_filter.mp he
    have before : e < d := atDegree ▸ B.queue_above minimum edge pending
    intro p hp
    rcases List.mem_append.mp hp with old | fresh
    · exact (ih wasActive p old).imp_right (fun lt => lt.trans before)
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_filter.mp fresh).1
      exact Or.inr ((B.degree i).trans_lt before)

/-- Once the selected degree exceeds the input degree, no head of that degree
can already be in storage. The retained count is the entire generator slice. -/
theorem Learned.count_generators {h : RoundState r K} {L : List (Poly K r)} (R : Learned m h d)
    (run : MatrixRun m L h) (distinct : Set.InjOn m.degree {f | f ∈ L})
    (one : ∀ f ∈ L, m.Monic f) (hom : ∀ f ∈ L, f.IsHomogeneous (m.degree f).degree)
    (batch : (selectedEdges h d).Nonempty)
    (minimum : ∀ e ∈ h.queue, d ≤ (Pairs.mlcm e.1 e.2).deg)
    (aboveInput : ∀ f ∈ L, (m.degree f).degree < d) :
    R.targets.length = ((degSlice r d).filter
      (SquareMQ.Minimal (homogeneousHeads m (Ideal.span (Set.range L.get))))).card := by
  rw [R.count_minimal run distinct one hom batch minimum]
  apply congrArg Finset.card
  apply filter_congr
  intro u hu
  have degree := mem_degSlice.mp hu
  have missing : u ∉ headsOf m h.rows := by
    rintro hp
    obtain ⟨p, mem, rfl⟩ := List.mem_map.mp hp
    have low := (earlier_heads run batch p mem).elim (aboveInput p) id
    exact low.ne ((exp_degree _).symm.trans degree)
  simp [missing]

end F4Support.AffineReturns.SquareReplay
