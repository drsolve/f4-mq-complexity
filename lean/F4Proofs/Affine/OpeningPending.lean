import F4Proofs.Affine.OpeningInitialization
import F4Proofs.Affine.ScheduledRows

namespace F4Support.AffineReturns
open Finset DegreeCompletion Pairs
open scoped Classical
variable {K : Type*} [Field K] {r : ℕ} {F : Fin (r+1) → Poly K r} {C : ReturnBoundary F}

namespace OpeningMatrix
variable (O : OpeningMatrix C)

def project (u : Mono (r+1)) : Mono r := fun i => u i.castSucc

theorem lift_project {u : Mono (r+1)} (free : u (Fin.last r) = 0) :
    freeHead (project u) = u := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [freeHead,free]
  | cast i => simp [freeHead,project]

include O in
theorem old_free (A : ReturnHypotheses F) (u) (hu : u ∈ headsOf C.order C.state.rows) :
    u (Fin.last r) = 0 := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hu
  apply prefall_free_heads A O.enoughVars C.H C.quadratic C.specialize C.run C.one C.distinct
    C.inputs O.lastOrder g hg
  rcases C.run.older_degrees g hg with input | earlier
  · obtain ⟨_,hd⟩ := quadratic_input_echelon C.H C.quadratic C.start C.one C.inputs
    rw [hd _ input]; have := O.enoughVars; omega
  · obtain ⟨q,hq⟩ := O.selected
    obtain ⟨mem,deg⟩ := mem_filter.mp hq
    have := earlier q mem
    omega

noncomputable def freeRows := O.batch.newRows.filter fun g => decide (C.order.degree g (Fin.last r) = 0)

/-- Remove the opening selection and project the remaining old pairs at z=1.
Insert the new free pivots before inserting the degree-drop rows. -/
noncomputable def pendingBeforeDrops : Finset (Edge r) :=
  let d := (r+1)-(r+1)/2+1
  let pending := (C.state.queue \ selectedEdges C.state d).image
    (fun p => (project p.1,project p.2))
  insertLayer ((headsOf C.order C.state.rows).map project) pending ((headsOf C.order O.freeRows).map project)

theorem ordinary_projected (A : ReturnHypotheses F) :
    headsOf O.affine O.ordinary = ((headsOf C.order C.state.rows).map project) ++
      ((headsOf C.order O.freeRows).map project) := by
  simp only [headsOf,ordinary,List.map_append,List.map_map]
  congr 1
  · apply List.map_congr_left
    intro g hg
    exact congrArg (fun u : Exp r => (u : Mono r))
      (C.ordinary_prefix A O.enoughVars O.affine O.compat O.lastOrder O.selected g hg).2.1
  · apply List.map_congr_left
    intro g hg
    exact congrArg (fun u : Exp r => (u : Mono r)) (C.opening_row O.affine O.compat O.graded
      O.batch (List.mem_filter.mp hg).1).2.1

/-- Projection on free heads is injective. Thus the actual list used to
resolve the old endpoints determines their polynomials uniquely. -/
theorem ordinary_head_unique (A : ReturnHypotheses F) : HeadDeterminesRow O.affine O.ordinary := by
  have source (p) (hp : p ∈ O.ordinary) : ∃ g ∈ O.batch.next.rows,
      setLastOne g = p ∧ freeHead (O.affine.degree p) = (C.order.degree g : Mono (r+1)) := by
    rcases List.mem_append.mp hp with before | after
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp before
      have eq := (C.ordinary_prefix A O.enoughVars O.affine O.compat O.lastOrder O.selected g hg).2.1
      have free := O.old_free A _ (List.mem_map.mpr ⟨g,hg,rfl⟩)
      exact ⟨g,List.mem_append_left _ hg,rfl,eq.symm ▸ lift_project free⟩
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp after
      obtain ⟨newRow,free⟩ := List.mem_filter.mp hg
      have eq := (C.opening_row O.affine O.compat O.graded O.batch newRow).2.1
      exact ⟨g,List.mem_append_right _ newRow,rfl,eq.symm ▸ lift_project (of_decide_eq_true free)⟩
  obtain ⟨hh,hd⟩ := quadratic_input_echelon C.H C.quadratic C.start C.one C.inputs
  have inv := (C.run.step O.batch O.minimum O.selected).invariant C.distinct C.one (fun p hp => hd p hp ▸ hh p hp)
  intro f hf g hg eq
  obtain ⟨u,hu,rfl,uh⟩ := source f hf
  obtain ⟨v,hv,rfl,vh⟩ := source g hg
  exact congrArg setLastOne (inv.unique hu hv (Finsupp.ext (congrFun
    (uh.symm.trans ((congrArg freeHead eq).trans vh)))))

theorem pending_above (A : ReturnHypotheses F) :
    ∀ p ∈ O.pendingBeforeDrops, (r+1)/2+1 < (mlcm p.1 p.2).deg := by
  let d := (r+1)-(r+1)/2+1
  have oldFree := O.old_free A
  have newFree {v} (hv : v ∈ headsOf C.order O.freeRows) : v (Fin.last r) = 0 := by
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hv
    exact of_decide_eq_true (List.mem_filter.mp hg).2
  have homNd : (headsOf C.order O.freeRows).Nodup :=
    O.batch.output_heads_nodup.sublist (((List.filter_sublist ..).trans (List.filter_sublist ..)).map _)
  obtain ⟨hh,hd⟩ := quadratic_input_echelon C.H C.quadratic C.start C.one C.inputs
  have inv := C.run.invariant C.distinct C.one (fun g hg => hd g hg ▸ hh g hg)
  intro p hp
  apply lt_of_le_of_lt (by dsimp [d]; omega : (r+1)/2+1 ≤ d)
  apply sweep_high _ _ _ d _ _ _ _ p hp
  · rintro _ he
    obtain ⟨q,hq,rfl⟩ := mem_image.mp he
    obtain ⟨mem,nsel⟩ := mem_sdiff.mp hq
    have higher := lt_of_le_of_ne (O.minimum q mem) (fun eq => nsel (mem_filter.mpr ⟨mem,eq.symm⟩))
    obtain ⟨l,h⟩ := inv.queue.1 q mem
    rw [← lift_project (oldFree _ l),← lift_project (oldFree _ h),freeHead_lcm,freeHead_deg] at higher
    exact higher
  · exact List.Nodup.map_on (fun u hu v hv eq =>
      (lift_project (newFree hu)).symm.trans ((congrArg freeHead eq).trans (lift_project (newFree hv)))) homNd
  · rintro _ hv
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp hv
    rw [← freeHead_deg,lift_project (newFree mem)]
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_filter.mp (List.mem_filter.mp hg).1).1
    exact (exp_degree _).trans (O.batch.degree i)
  · rintro _ hv _ hu le
    obtain ⟨v,vm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨u,um,rfl⟩ := List.mem_map.mp hu
    have dv : u ≤ v := by simpa only [lift_project (newFree vm),lift_project (oldFree _ um)] using freeHead_le.mpr le
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp vm
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp um
    exact (of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hg).1).2) ⟨a,ha,dv⟩

end OpeningMatrix
end F4Support.AffineReturns
