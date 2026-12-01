import F4Proofs.Affine.OpeningOrder
import F4Proofs.Affine.SquarePiece
import F4Proofs.Affine.KernelGeneration

namespace F4Support.AffineReturns
open Finset MvPolynomial DegreeCompletion Pairs SquareMQ
open scoped Classical
variable {K : Type*} [Field K] {r : ℕ} {F : Fin (r+1) → Poly K r} {C : ReturnBoundary F}

/-- The initial affine echelon represents the span of the supplied inputs. -/
theorem ReturnBoundary.specialized_inputs (C : ReturnBoundary F) :
    Submodule.span K (Set.range (C.start.map setLastOne).get) = Submodule.span K (Set.range F) := by
  have rows : Set.range (C.start.map setLastOne).get = setLastOne '' Set.range C.start.get := by
    ext p
    simp only [Set.mem_range,Set.mem_image,← List.mem_iff_get,List.mem_map]
  have rhs : setLastOne '' Set.range C.H = Set.range F := by
    rw [← Set.range_comp]
    congr 1
    exact funext C.specialize
  rw [rows,← rhs]
  have h := congrArg (Submodule.map (setLastOne (K := K) (r := r)).toLinearMap) C.inputs
  simpa only [Submodule.map_span,AlgHom.coe_toLinearMap] using h

namespace OpeningMatrix
variable (O : OpeningMatrix C)

private theorem free_generators (u : Mono r) :
    u ∈ headsOf O.affine (O.freeRows.map setLastOne) ↔
      u.deg = (r+1)-(r+1)/2+1 ∧ SquareMQ.Minimal C.sectionIdeal u := by
  let f := (r+1)-(r+1)/2+1
  let v := Over.extend (Nat.le_succ r) u
  have deg : v.deg = u.deg := Over.extend_deg ..
  have zero : v (Fin.last r) = 0 := Over.extend_level (Nat.le_succ r) u (Fin.last r) le_rfl
  have proj : project v = u := funext fun i => by simp [v,project,Over.extend,i.isLt]
  have equal {w : Mono (r+1)} (free : w (Fin.last r) = 0) (eq : project w = u) : w = v :=
    (lift_project free).symm.trans ((congrArg freeHead (eq.trans proj.symm)).trans (lift_project zero))
  obtain ⟨hom,inputDeg⟩ := quadratic_input_echelon C.H C.quadratic C.start C.one C.inputs
  have spec (hd : u.deg = f) := C.run.new_minimal O.batch C.distinct C.one
    (fun g hg => inputDeg g hg ▸ hom g hg) O.selected O.minimum (deg.trans hd)
  rw [O.free_heads]
  constructor
  · intro hit
    obtain ⟨_,h,eq⟩ := List.mem_map.mp hit
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
    have newRow := (List.mem_filter.mp hg).1
    have head := equal (of_decide_eq_true (List.mem_filter.mp hg).2) eq
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_filter.mp newRow).1
    have hdeg : u.deg = f := deg.symm.trans ((congrArg Mono.deg head).symm.trans
      ((exp_degree _).trans (hi ▸ O.batch.degree i)))
    have min := ((spec hdeg).mp (List.mem_map.mpr ⟨g,newRow,head⟩)).1
    exact ⟨hdeg,(Over.restrict_minimal _).mpr min⟩
  · rintro ⟨hd,min⟩
    have fresh : v ∉ headsOf C.order C.state.rows := by
      rintro hit
      obtain ⟨g,hg,head⟩ := List.mem_map.mp hit
      have df := (exp_degree (C.order.degree g)).symm.trans ((congrArg Mono.deg head).trans (deg.trans hd))
      rcases C.run.older_degrees g hg with input | old
      · have := inputDeg g input; have := O.enoughVars; omega
      · obtain ⟨p,hp⟩ := O.selected
        obtain ⟨mem,h⟩ := mem_filter.mp hp
        exact (old p mem).ne (df.trans h.symm)
    obtain ⟨g,hg,head⟩ := List.mem_map.mp ((spec hd).mpr ⟨(Over.restrict_minimal _).mp min,fresh⟩)
    exact List.mem_map.mpr ⟨v,List.mem_map.mpr ⟨g,List.mem_filter.mpr
      ⟨hg,decide_eq_true ((congrFun head (Fin.last r)).trans zero)⟩,head⟩,proj⟩

/-- The opening, every subsequent selected batch, and uniqueness through the first unit. -/
def ReturnsThroughUnit (enum : ScheduledBatch.Enumeration K r) : Prop :=
    let D := (r+1)/2
    let f := (r+1)-D+1
    let s := projectState C.state
    AffinePrefix O.affine (C.start.map setLastOne) s ∧
      ∃ E : AffineEchelon O.affine s f,
        let drops := E.newRows.filter fun p => decide (p.totalDegree ≤ f-1)
        E.out.Pairwise (fun p q => O.affine.toSyn (O.affine.degree q) ≤ O.affine.toSyn (O.affine.degree p)) ∧
        (∀ u, u ∈ headsOf O.affine E.newRows ↔
          (u.deg = f ∧ SquareMQ.Minimal C.sectionIdeal u) ∨ u ∈ standardSlice C.sectionIdeal D) ∧
        0 < drops.length ∧ drops.length = layer (r+1) D ∧ (1 : Poly K r) ∉ E.next.rows ∧
        ∃ batches, ScheduledBatch.RunsFrom enum O.affine E.next.rows drops E.next.queue batches ∧
          List.Forall₂ (ScheduledBatch.Matches F C.sectionIdeal enum) (List.range D).reverse batches ∧
          batches.length = D ∧
          (∀ i : Fin batches.length, (1 : Poly K r) ∈ (batches.get i).output enum ↔ i.val+1 = D) ∧
          ∀ other, ScheduledBatch.RunsFrom enum O.affine E.next.rows drops E.next.queue other →
            ScheduledBatch.StopsAtUnit enum other → other = batches

/-- In the affine model started at the specialized input echelon, the prefix
has no retained degree drop. The first fall supplies the minimal generators
in its own degree and the full central standard layer. Its actual updated
queue and rows start the D returns, including the first unit. -/
theorem returns_from_input_echelon (A : ReturnHypotheses F)
    (enum : ScheduledBatch.Enumeration K r := fun M => M.selected.equivFin.symm) :
    O.ReturnsThroughUnit enum := by
  let S := O.inPivotOrder
  let E := S.affineOpening A
  obtain ⟨rows,queue,active⟩ := S.opening_update A O.pivot_sorted
  change E.next.rows = S.ordinary ++ S.active at rows
  change E.next.queue = S.firstQueue at queue
  change E.newRows.filter (fun p => decide (p.totalDegree ≤ (r+1)-(r+1)/2)) = S.active at active
  have split : E.newRows = S.freeRows.map setLastOne ++ S.active := by
    apply List.append_cancel_left (as := (projectState C.state).rows)
    rw [← List.append_assoc]
    exact rows
  have sorted : E.out.Pairwise (fun p q => O.affine.toSyn (O.affine.degree q) ≤ O.affine.toSyn (O.affine.degree p)) := by
    change (S.batch.out.map setLastOne).Pairwise _
    exact List.pairwise_map.mpr O.pivot_sorted
  have count := S.active_count A
  have pos : 0 < S.active.length := count.symm ▸ layer_pos_of_le_half (by omega)
  obtain ⟨noUnit,batches,run,all,length,unit⟩ := S.first_unit_round A enum
  refine ⟨O.affine_prefix A,E,sorted,?_,?_,?_,rows.symm ▸ noUnit,batches,?_,all,length,unit,?_⟩
  · intro u
    change u ∈ headsOf S.affine E.newRows ↔ _
    rw [split,headsOf,List.map_append,List.mem_append]
    change u ∈ headsOf S.affine (S.freeRows.map setLastOne) ∨ u ∈ headsOf S.affine S.active ↔ _
    rw [S.free_generators,← S.opening_standard_heads A,List.mem_toFinset]
  · exact active.symm ▸ pos
  · exact active.symm ▸ count
  · change ScheduledBatch.RunsFrom enum S.affine E.next.rows
        (E.newRows.filter (fun p => decide (p.totalDegree ≤ (r+1)-(r+1)/2))) E.next.queue batches
    rw [rows,queue,active]; exact run
  · intro other valid stop
    change ScheduledBatch.RunsFrom enum S.affine E.next.rows
      (E.newRows.filter (fun p => decide (p.totalDegree ≤ (r+1)-(r+1)/2))) E.next.queue other at valid
    rw [rows,queue,active] at valid
    have hr := O.enoughVars
    have last := ScheduledBatch.StopsAtUnit.of_indices batches (by omega)
      (fun i => (unit i).trans ⟨fun h => h.trans length.symm,fun h => h.trans length⟩)
    exact ScheduledBatch.stopped_unique stop last valid run

include O in
/-- With the square staircase, only the even-dimensional central kernel
can require an additional rank hypothesis. -/
theorem returnHypotheses_of_square
    (central : Even (r+1) → KernelGenerated F ((r+1)/2)) : ReturnHypotheses F := by
  refine ⟨O.piece_hilbert,O.piece_symmetric,?_⟩
  intro a lower upper
  by_cases middle : r+1 = 2*a
  · have even : Even (r+1) := ⟨a,by omega⟩
    have half : (r+1)/2 = a := by omega
    simpa only [half] using central even
  obtain ⟨b,rfl⟩ : ∃ b, a = b+1 := ⟨a-1,by have := O.enoughVars; omega⟩
  have onto (c : ℕ) (high : r+1 ≤ 2*c+1) (inside : c < r+1) :=
    liftDegree_onto_upper F (r+1) c high inside (fun j low => (O.piece_symmetric j low).2)
  apply kernelGenerated_of_surjective F _ b (onto b (by omega) (by omega))
    (onto (b+1) (by omega) upper)
  intro i
  rw [← C.specialize i]
  exact specialized_degree_le (C.quadratic i)

/-- Return sequence for a square homogenized staircase. Odd dimension needs
no kernel hypothesis. In even dimension only the central rank is supplied. -/
theorem returns_of_square (central : Even (r+1) → KernelGenerated F ((r+1)/2))
    (enum : ScheduledBatch.Enumeration K r := fun M => M.selected.equivFin.symm) :
    O.ReturnsThroughUnit enum :=
  O.returns_from_input_echelon (O.returnHypotheses_of_square central) enum

theorem returns_of_square_odd (odd : Odd (r+1))
    (enum : ScheduledBatch.Enumeration K r := fun M => M.selected.equivFin.symm) :
    O.ReturnsThroughUnit enum :=
  O.returns_of_square (by rintro ⟨e,he⟩; obtain ⟨o,ho⟩ := odd; omega) enum

end OpeningMatrix
end F4Support.AffineReturns
