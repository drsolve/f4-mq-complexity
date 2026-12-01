import F4Proofs.Affine.ScheduledReturns

namespace F4Support.AffineReturns
open DegreeCompletion Pairs
open scoped Classical
variable {K : Type*} [Field K] {r : ℕ}
namespace ScheduledBatch
variable {enum : Enumeration K r}

/-- A finite execution stopped as soon as an extracted row was the unit. -/
inductive StopsAtUnit (enum : Enumeration K r) : List (ScheduledBatch K r) → Prop where
  | here {M} (unit : (1 : Poly K r) ∈ M.output enum) : StopsAtUnit enum [M]
  | later {M rest} (absent : (1 : Poly K r) ∉ M.output enum) (tail : StopsAtUnit enum rest) :
      StopsAtUnit enum (M :: rest)

private theorem eq_of_data {M N : ScheduledBatch K r} (degree : M.degreeLayer = N.degreeLayer)
    (order : M.table.order = N.table.order) (stored : List.ofFn M.table.stored = List.ofFn N.table.stored)
    (active : M.table.active = N.table.active) (queue : M.queue = N.queue) : M = N := by
  have size : M.size = N.size := by simpa using congrArg List.length stored
  rcases M with ⟨e,k,⟨m,f,g,_,_,_⟩,Q⟩
  rcases N with ⟨e',k',⟨m',f',g',_,_,_⟩,Q'⟩
  dsimp only at degree order stored active queue size
  subst e' k' m' g' Q'
  obtain rfl := List.ofFn_inj.mp stored
  rfl

private theorem same_batch {stored active : List (Poly K r)} {order : MonomialOrder (Fin r)} {Q : Finset (Edge r)}
    {M N : ScheduledBatch K r} {xs ys : List (ScheduledBatch K r)}
    (left : RunsFrom enum order stored active Q (M :: xs))
    (right : RunsFrom enum order stored active Q (N :: ys)) : M = N := by
  obtain ⟨lm,lf,lg,lq,⟨p,hp,hdeg⟩,_⟩ := left
  obtain ⟨rm,rf,rg,rq,⟨q,hq,qdeg⟩,_⟩ := right
  have le := N.table.activeFit p (rg ▸ hp)
  have ge := M.table.activeFit q (lg ▸ hq)
  exact eq_of_data (le_antisymm (hdeg ▸ le) (qdeg ▸ ge)) (lm.trans rm.symm)
    (lf.trans rf.symm) (lg.trans rg.symm) (lq.trans rq.symm)

/-- With the same pair enumeration, independently supplied runs agree up to
their stopping point. Here both stop at the first unit. -/
theorem stopped_unique {xs ys : List (ScheduledBatch K r)} (stop : StopsAtUnit enum xs)
    (other : StopsAtUnit enum ys) {order : MonomialOrder (Fin r)} {stored active Q}
    (left : RunsFrom enum order stored active Q xs) (right : RunsFrom enum order stored active Q ys) : xs = ys := by
  induction stop generalizing ys stored active Q with
  | here unit =>
    cases other with
    | here _ => rw [same_batch left right]
    | later absent _ => exact (absent (same_batch left right ▸ unit)).elim
  | later absent tail ih =>
    cases other with
    | here unit => exact (absent ((same_batch left right).symm ▸ unit)).elim
    | later _ _ =>
      obtain rfl := same_batch left right
      exact congrArg _ (ih ‹StopsAtUnit _ _› left.2.2.2.2.2 right.2.2.2.2.2)

theorem StopsAtUnit.of_indices (batches : List (ScheduledBatch K r)) (pos : 0 < batches.length)
    (unit : ∀ i : Fin batches.length, (1 : Poly K r) ∈ (batches.get i).output enum ↔ i.val+1 = batches.length) :
    StopsAtUnit enum batches := by
  induction batches with
  | nil => simp at pos
  | cons M rest ih =>
    cases rest with
    | nil => exact .here ((unit ⟨0,by simp⟩).mpr rfl)
    | cons N ns =>
      apply StopsAtUnit.later
      · intro mem
        have eq := (unit ⟨0,by simp⟩).mp mem
        simp at eq
      · apply ih (by simp)
        intro i
        have h := unit i.succ
        change ((1 : Poly K r) ∈ ((N :: ns).get i).output enum ↔ i.val+1+1 = (N :: ns).length+1) at h
        simpa only [Nat.add_right_cancel_iff] using h

end ScheduledBatch
namespace OpeningMatrix
variable {F : Fin (r+1) → Poly K r} {C : ReturnBoundary F} (O : OpeningMatrix C)

/-- Every affine queue run from the projected opening which stops at its
first constant has the same degrees, pair counts, matrix ranks and heads. -/
theorem any_stopped_returns (A : ReturnHypotheses F) {enum : ScheduledBatch.Enumeration K r}
    {batches : List (ScheduledBatch K r)}
    (run : ScheduledBatch.RunsFrom enum O.affine (O.ordinary ++ O.active) O.active O.firstQueue batches)
    (stop : ScheduledBatch.StopsAtUnit enum batches) :
    batches.length = (r+1)/2 ∧
    List.Forall₂ (ScheduledBatch.Matches F C.sectionIdeal enum) (List.range ((r+1)/2)).reverse batches := by
  obtain ⟨_,witness,actual,spec,length,units⟩ := O.first_unit_round A enum
  have hr := O.enoughVars
  have last := ScheduledBatch.StopsAtUnit.of_indices witness (by omega)
    (fun i => (units i).trans ⟨fun h => h.trans length.symm,fun h => h.trans length⟩)
  obtain rfl := ScheduledBatch.stopped_unique stop last run actual
  exact ⟨length,spec⟩

end OpeningMatrix
end F4Support.AffineReturns
