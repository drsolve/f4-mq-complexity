import F4Proofs.Affine.OpeningPending
import F4Proofs.Affine.EdgeResidual

namespace F4Support.AffineReturns
open Finset DegreeCompletion Pairs
open scoped Classical
variable {K : Type*} [Field K] {r : ℕ} {F : Fin (r+1) → Poly K r}
variable {C : ReturnBoundary F} {J : Set (Mono r)}

noncomputable def minimumPairs (Q : Finset (Edge r)) :=
  Q.filter fun p => ∀ q ∈ Q, (mlcm p.1 p.2).deg ≤ (mlcm q.1 q.2).deg

private theorem minimumPairs_eq {Q : Finset (Edge r)} {d : ℕ}
    (floor : ∀ p ∈ Q, d ≤ (mlcm p.1 p.2).deg)
    (attained : (Q.filter fun p => (mlcm p.1 p.2).deg = d).Nonempty) :
    minimumPairs Q = Q.filter fun p => (mlcm p.1 p.2).deg = d := by
  obtain ⟨q,hq⟩ := attained
  obtain ⟨mem,deg⟩ := mem_filter.mp hq
  ext p
  simp only [minimumPairs,mem_filter]
  exact ⟨fun ⟨hp,best⟩ => ⟨hp,le_antisymm ((best q mem).trans_eq deg) (floor p hp)⟩,
    fun ⟨hp,h⟩ => ⟨hp,fun l hl => h.trans_le (floor l hl)⟩⟩

theorem layer_pos_of_le_half {e n : ℕ} (low : 2*e ≤ n) : 0 < layer n e := by
  cases e with
  | zero => simp [layer]
  | succ b =>
    apply Nat.sub_pos_of_lt
    have pos := Nat.choose_pos (show b ≤ n by omega)
    have h := Nat.choose_succ_right_eq n b
    by_contra! le
    exact (Nat.mul_lt_mul_of_pos_left (by omega : b+1 < n-b) pos).not_ge
      (h ▸ Nat.mul_le_mul_right (b+1) le)

structure ScheduledBatch (K : Type*) [Field K] (r : ℕ) where
  degreeLayer : ℕ
  size : ℕ
  table : ReturnTable K r size degreeLayer
  queue : Finset (Edge r)

namespace ScheduledBatch
variable (M : ScheduledBatch K r)

noncomputable abbrev selected := minimumPairs M.queue

/-- Any enumeration of a batch's selected pairs may be used for elimination. -/
abbrev Enumeration (K : Type*) [Field K] (r : ℕ) :=
  (M : ScheduledBatch K r) → Fin M.selected.card ≃ ↥M.selected

noncomputable def output (enum : Enumeration K r) := M.table.edgeOutput M.selected (enum M)

noncomputable def nextQueue (enum : Enumeration K r) := insertLayer (List.ofFn M.table.head)
  (M.queue \ M.selected) (headsOf M.table.order (M.output enum))

/-- Consecutive batches read the updated queue and the appended polynomial
rows from the preceding batch. The order of the stored rows is preserved. -/
def RunsFrom (enum : Enumeration K r) (order : MonomialOrder (Fin r)) :
    List (Poly K r) → List (Poly K r) → Finset (Edge r) → List (ScheduledBatch K r) → Prop
  | _, _, _, [] => True
  | stored, active, Q, M :: rest =>
    M.table.order = order ∧ List.ofFn M.table.stored = stored ∧ M.table.active = active ∧ M.queue = Q ∧
    (∃ p ∈ active, p.totalDegree = M.degreeLayer) ∧
    RunsFrom enum order (stored ++ M.output enum) (M.output enum) (M.nextQueue enum) rest

structure Matches (F : Fin (r+1) → Poly K r) (J : Set (Mono r)) (enum : Enumeration K r)
    (b : ℕ) (M : ScheduledBatch K r) : Prop where
  degreeLayer : M.degreeLayer = b+1
  nonempty : M.selected.Nonempty
  lcmDegree : ∀ p ∈ M.selected, (mlcm p.1 p.2).deg = b+2
  pairCount : M.selected.card = r * layer (r+1) (b+1)
  preprocessing : ∀ history : Set (PolyPair r K),
    let state : RoundState r K := ⟨List.ofFn M.table.stored,M.queue,history⟩
    let seeds := pairSeeds M.table.order (selectedRows M.table.order state (b+2))
    matrixRows M.table.order M.table.stored seeds =
      Set.range M.table.reducers ∪ Set.range (extraProducts M.table.active) ∧
    ∀ u, PreColumn M.table.head M.table.tails {v | ∃ f ∈ seeds, ∃ a ∈ f.support, (a : Mono r) = v} u ↔
      u ∈ M.table.columns
  schurRank : (M.table.edgeResidual M.selected).rank = layer (r+1) b
  rowCount : (M.output enum).length = layer (r+1) b
  standardHeads : univ.image (fun i => (M.table.order.degree ((M.output enum).get i) : Mono r)) =
    SquareMQ.standardSlice J b
  finalRows : b = 0 → M.output enum = [1]
  unitOnlyAtZero : ∀ p ∈ M.output enum, p = 1 → b = 0
  certificates : ∀ p ∈ Submodule.span K (Set.range (M.output enum).get), p ≠ 0 →
    p.totalDegree = b ∧ ∀ d, p ∈ AffineReturns.certificates F d ↔ r+1-b+1 ≤ d

end ScheduledBatch

namespace FilledStorage

private theorem next_insertion {b : ℕ} (S : FilledStorage C J (b+1)) (A : ReturnHypotheses F)
    (low : 2*(b+1) ≤ r+1) (h : (SquareMQ.standardSlice J b).card = layer (r+1) b)
    (rows : List (Poly K r)) (output : S.table.EchelonOutput rows) :
    LayerInsertion (S.appendOutput A low h rows output).table (List.ofFn S.table.stored) := by
  have spec := S.output_layer A low output
  constructor
  · change CompleteLayer b (headsOf S.table.order (List.ofFn S.table.stored)) (headsOf S.table.order rows)
    rw [headsOf,List.map_ofFn,headsOf,← List.ofFn_getElem_eq_map]
    exact spec
  · exact ofFn_append_rows _ _
  · exact output.2.1

theorem scheduled_spec (enum : ScheduledBatch.Enumeration K r) (A : ReturnHypotheses F)
    (e : ℕ) (S : FilledStorage C J e) (low : 2*e ≤ r+1)
    (hilbert : ∀ d < e, (SquareMQ.standardSlice J d).card = layer (r+1) d)
    (old : List (Poly K r)) (I : LayerInsertion S.table old) (prior : HeadDeterminesRow S.table.order old)
    (activeCount : S.table.active.length = layer (r+1) e)
    (pending : Finset (Edge r)) (above : ∀ p ∈ pending, e+1 < (mlcm p.1 p.2).deg)
    (hr : 0 < r) :
    let Q := insertLayer (headsOf S.table.order old) pending (headsOf S.table.order S.table.active)
    ∃ batches, ScheduledBatch.RunsFrom enum S.table.order (List.ofFn S.table.stored) S.table.active Q batches ∧
      List.Forall₂ (ScheduledBatch.Matches F J enum) (List.range e).reverse batches := by
  induction e generalizing old pending with
  | zero => exact ⟨[],True.intro,.nil⟩
  | succ b ih =>
    intro Q
    let M : ScheduledBatch K r := ⟨b+1,S.size,S.table,Q⟩
    obtain ⟨floor,count⟩ := complete_layer_batch _ _ pending (b+1) above I.unique I.degree I.fresh I.covered
    change (Q.filter fun p => (mlcm p.1 p.2).deg = b+2).card = _ at count
    rw [headsOf,List.length_map,activeCount] at count
    have live := card_pos.mp (count.symm ▸ Nat.mul_pos hr (layer_pos_of_le_half low))
    have sel : M.selected = Q.filter (fun p => (mlcm p.1 p.2).deg = b+2) := minimumPairs_eq floor live
    have out : S.table.EchelonOutput (M.output enum) := by
      have spec := I.edge_output_spec pending above
      change ∀ idx, S.table.EchelonOutput (S.table.edgeOutput (Q.filter (fun p => (mlcm p.1 p.2).deg = b+2)) idx) at spec
      rw [← sel] at spec
      exact spec (enum M)
    have result := S.result_of_output A low out
    have batchSpec : ScheduledBatch.Matches F J enum b M := by
      refine ⟨rfl,sel.symm ▸ live,fun p hp => (mem_filter.mp
        (show p ∈ Q.filter (fun q => (mlcm q.1 q.2).deg = b+2) from sel ▸ hp)).2,
        (congrArg card sel).trans count,?_,(S.table.edge_rank _ (enum M) out).trans result.2.1,
        result.2.1,?_,?_,?_,result.2.2⟩
      · intro history state seeds
        dsimp only [seeds]
        rw [I.selection_eq prior pending above history]
        obtain ⟨extras,halves⟩ := I.scheduled_seeds pending above
        exact ⟨I.scheduled_matrix pending above,S.table.matrix_columns _ extras halves⟩
      · exact S.table.fills_standard_layer J out.1 S.minimal (hilbert b (by omega)) result.2.1
          (fun p hp nz => (result.2.2 p hp nz).1) (fun _ => S.graded _) out.2.1 out.2.2.2
      · rintro rfl; exact S.final_output A low out
      · rintro _ hp rfl
        simpa using (result.2.2 _ (Submodule.subset_span (List.mem_iff_get.mp hp)) one_ne_zero).1.symm
    let next := S.appendOutput A low (hilbert b (by omega)) (M.output enum) out
    have ins : LayerInsertion next.table (List.ofFn S.table.stored) := S.next_insertion A low _ _ out
    have later : ∀ p ∈ Q \ M.selected, b+1 < (mlcm p.1 p.2).deg := fun p hp =>
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (floor p (mem_sdiff.mp hp).1)
    obtain ⟨rest,run,spec⟩ := ih next (by omega) (fun d hd => hilbert d (by omega))
      (List.ofFn S.table.stored) ins (I.preserves_heads prior) result.2.1 (Q \ M.selected) later
    have active : 0 < S.table.active.length := activeCount.symm ▸ layer_pos_of_le_half low
    let j : Fin S.table.active.length := ⟨0,active⟩
    have deg := I.degree _ (List.mem_map.mpr ⟨_,List.get_mem _ j,rfl⟩)
    have attained : (S.table.active.get j).totalDegree = M.degreeLayer :=
      (S.graded _).symm.trans ((exp_degree _).symm.trans deg)
    refine ⟨M :: rest,⟨rfl,rfl,rfl,rfl,⟨_,List.get_mem _ j,attained⟩,?_⟩,?_⟩
    · have heads : headsOf S.table.order (List.ofFn S.table.stored) = List.ofFn S.table.head := by
        rw [headsOf,List.map_ofFn]; rfl
      change ScheduledBatch.RunsFrom enum S.table.order (List.ofFn next.table.stored) (M.output enum)
        (insertLayer (headsOf S.table.order (List.ofFn S.table.stored)) (Q \ M.selected)
          (headsOf S.table.order (M.output enum))) rest at run
      rw [heads,ins.stored] at run
      exact run
    · rw [List.range_succ,List.reverse_append]
      exact .cons batchSpec spec

end FilledStorage

namespace OpeningMatrix
variable (O : OpeningMatrix C)

noncomputable def firstQueue := insertLayer (headsOf O.affine O.ordinary) O.pendingBeforeDrops (headsOf O.affine O.active)

/-- From the first-fall boundary, every actual minimum-degree queue selection
and its preprocessed polynomial matrix obey the return count, rank, and
certificate formulas, through the first unit. -/
theorem scheduled_returns (A : ReturnHypotheses F)
    (enum : ScheduledBatch.Enumeration K r := fun M => M.selected.equivFin.symm) :
    let D := (r+1)/2
    ∃ batches, ScheduledBatch.RunsFrom enum O.affine (O.ordinary ++ O.active) O.active O.firstQueue batches ∧
      List.Forall₂ (ScheduledBatch.Matches F C.sectionIdeal enum) (List.range D).reverse batches := by
  have ins : LayerInsertion (O.initialStorage A).table O.ordinary :=
    ⟨O.opening_layer A,by
      change List.ofFn (Fin.addCases O.ordinary.get O.active.get) = O.ordinary ++ O.active
      simpa only [List.ofFn_get] using ofFn_append_rows O.ordinary.get O.active,
      fun i => (C.opening_drop_degree O.affine O.compat O.graded O.enoughVars O.square O.batch
        O.selected O.minimum (List.get_mem O.active i)).1⟩
  have result := FilledStorage.scheduled_spec enum A _ _ (by omega) (fun d _ => O.section_hilbert d) _ ins (O.ordinary_head_unique A)
    (O.active_count A) O.pendingBeforeDrops (O.pending_above A)
    (by have := O.enoughVars; omega)
  rw [ins.stored] at result
  exact result

/-- Counting from the first return, round D is the first round with a unit.
This includes exclusion of the unit from storage at the opening. -/
theorem first_unit_round (A : ReturnHypotheses F)
    (enum : ScheduledBatch.Enumeration K r := fun M => M.selected.equivFin.symm) :
    let D := (r+1)/2
    (1 : Poly K r) ∉ O.ordinary ++ O.active ∧
    ∃ batches, ScheduledBatch.RunsFrom enum O.affine (O.ordinary ++ O.active) O.active O.firstQueue batches ∧
      List.Forall₂ (ScheduledBatch.Matches F C.sectionIdeal enum) (List.range D).reverse batches ∧
      batches.length = D ∧ ∀ i : Fin batches.length,
        (1 : Poly K r) ∈ (batches.get i).output enum ↔ i.val + 1 = D := by
  intro D
  have hr := O.enoughVars
  constructor
  · intro mem
    rcases List.mem_append.mp mem with ordinary | active
    · have h := (O.ordinary_spec A _ ordinary).2
      rw [O.graded,MvPolynomial.totalDegree_one] at h
      have := (final_constant_degree A 0).mp h
      omega
    · have h := (C.opening_drop_degree O.affine O.compat O.graded hr O.square O.batch O.selected O.minimum active).2.1
      rw [MvPolynomial.totalDegree_one] at h
      omega
  · obtain ⟨batches,run,all⟩ := O.scheduled_returns A enum
    have length : batches.length = D := by simpa [D] using all.length_eq.symm
    refine ⟨batches,run,all,length,?_⟩
    intro i
    have left : i.val < (List.range D).reverse.length := by simp [← length]
    have atRound := all.get left i.isLt
    have idx : (List.range D).reverse.get ⟨i.val,left⟩ = D-1-i.val := by
      simp only [List.get_eq_getElem,List.getElem_reverse,List.length_range,List.getElem_range]
    rw [idx] at atRound
    have hi := i.isLt
    constructor
    · intro unit
      have := atRound.unitOnlyAtZero 1 unit rfl
      omega
    · intro pos
      rw [atRound.finalRows (by omega)]
      exact List.mem_cons_self

end OpeningMatrix
end F4Support.AffineReturns
