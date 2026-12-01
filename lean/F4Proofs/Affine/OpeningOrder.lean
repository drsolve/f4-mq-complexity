import F4Proofs.Affine.OpeningPrefix
import F4Proofs.Affine.ReturnRun

namespace F4Support.AffineReturns
open Finset MvPolynomial DegreeCompletion Pairs
open scoped Classical
variable {K : Type*} [Field K] {r : ℕ}

private noncomputable def permuteOutput {n d} {m : MonomialOrder (Fin n)} {s : RoundState n K}
    (B : MatrixRound m s d) (rows : List (Poly K n)) (perm : rows.Perm B.out) : MatrixRound m s d := by
  have existsIndex (i : Fin rows.length) := List.mem_iff_get.mp (perm.mem_iff.mp (List.get_mem rows i))
  choose ix eq using existsIndex
  have heads : rows.Nodup := perm.nodup_iff.mpr (List.Nodup.of_map _ B.output_heads_nodup)
  refine {
    columns := B.columns, out := rows, bound := B.bound,
    monic := fun i => eq i ▸ B.monic (ix i), degree := fun i => eq i ▸ B.degree (ix i),
    distinct := ?_, fits := fun i => eq i ▸ B.fits (ix i), spanRows := ?_}
  · intro i j same
    dsimp only at same
    rw [← eq i,← eq j] at same
    have h := B.distinct same
    exact (List.nodup_iff_injective_get.mp heads) ((eq i).symm.trans ((congrArg B.out.get h).trans (eq j)))
  · rw [← B.spanRows]
    unfold below
    congr 1
    ext p
    constructor
    · rintro ⟨i,h,rfl⟩
      exact ⟨ix i,B.fits (ix i),eq i⟩
    · rintro ⟨j,h,rfl⟩
      obtain ⟨i,he⟩ := List.mem_iff_get.mp (perm.mem_iff.mpr (List.get_mem B.out j))
      exact ⟨i,by dsimp only; rw [he]; exact B.fits j,he⟩

private theorem split_at_degree {α : Type*} (low : α → Bool) (L : List α)
    (sorted : L.Pairwise (fun p q => low p = true → low q = true)) :
    L.filter (fun g => !(low g)) ++ L.filter low = L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨below,tail⟩ := List.pairwise_cons.mp sorted
    by_cases hp : low p
    · have small : L.filter low = L := List.filter_eq_self.mpr (fun g hg => below g hg hp)
      have high : L.filter (fun g => !(low g)) = [] :=
        List.filter_eq_nil_iff.mpr (fun g hg => by simp [below g hg hp])
      simp [hp,small,high]
    · simpa [hp] using congrArg (p :: ·) (ih tail)

private theorem layer_append (old left right : List (Mono r)) (Q : Finset (Edge r)) :
    insertLayer old Q (left ++ right) = insertLayer (old ++ left) (insertLayer old Q left) right := by
  induction left generalizing old Q with
  | nil => simp [insertLayer]
  | cons v left ih =>
    simp only [List.cons_append,insertLayer]
    simpa only [List.append_assoc,List.singleton_append] using ih (old ++ [v]) (insertQueue old.get v Q)

namespace OpeningMatrix
variable {F : Fin (r+1) → Poly K r} {C : ReturnBoundary F} (O : OpeningMatrix C)

noncomputable abbrev pivotKey (p : Poly K (r+1)) := O.affine.toSyn (O.affine.degree (setLastOne p))

/-- Read the opening echelon output in descending projected pivot order.
Sorting permutes its entries and preserves all matrix-round witnesses. -/
noncomputable def inPivotOrder : OpeningMatrix C :=
  let cmp := fun f g => decide (O.pivotKey g ≤ O.pivotKey f)
  {O with batch := permuteOutput O.batch (O.batch.out.mergeSort cmp) (List.mergeSort_perm _ _)}

theorem pivot_sorted :
    O.inPivotOrder.batch.out.Pairwise (fun f g => O.pivotKey g ≤ O.pivotKey f) := by
  let cmp := fun f g => decide (O.pivotKey g ≤ O.pivotKey f)
  change (O.batch.out.mergeSort cmp).Pairwise _
  simpa only [cmp,decide_eq_true_eq] using List.pairwise_mergeSort (le := cmp)
    (fun f g h x y => decide_eq_true ((of_decide_eq_true y).trans (of_decide_eq_true x)))
    (fun f g => by simpa [cmp] using le_total (O.pivotKey g) (O.pivotKey f)) O.batch.out

noncomputable abbrev affineOpening (A : ReturnHypotheses F) :=
  (O.projection A).echelon O.batch O.compat O.minimum O.selected

private theorem projected_prefix_heads (A : ReturnHypotheses F) :
    headsOf O.affine (projectState C.state).rows = (headsOf C.order C.state.rows).map project := by
  simp only [headsOf,projectState,List.map_map]
  apply List.map_congr_left
  intro g hg
  exact congrArg (fun u : Exp r => (u : Mono r)) ((O.projection A).head g hg)

theorem free_heads :
    headsOf O.affine (O.freeRows.map setLastOne) = (headsOf C.order O.freeRows).map project := by
  simp only [headsOf,List.map_map]
  apply List.map_congr_left
  intro g hg
  exact congrArg (fun u : Exp r => (u : Mono r))
    (C.opening_row O.affine O.compat O.graded O.batch (List.mem_filter.mp hg).1).2.1

/-- The affine degree cutoff partitions the retained pivots at precisely
the boundary between free heads and degree drops in the sorted output. -/
theorem opening_update (A : ReturnHypotheses F)
    (ordered : O.batch.out.Pairwise (fun f g => O.pivotKey g ≤ O.pivotKey f)) :
    let E := O.affineOpening A
    E.next.rows = O.ordinary ++ O.active ∧ E.next.queue = O.firstQueue ∧
      E.newRows.filter (fun p => decide (p.totalDegree ≤ (r+1)-(r+1)/2)) = O.active := by
  intro E
  let t := (r+1)-(r+1)/2
  let low := fun g : Poly K (r+1) => decide ((setLastOne g).totalDegree ≤ t)
  have sorted := ordered.sublist (List.filter_sublist .. : O.batch.newRows.Sublist O.batch.out)
  have mono : O.batch.newRows.Pairwise (fun f g => low f = true → low g = true) := by
    apply sorted.imp
    intro f g le small
    apply decide_eq_true
    have fits := of_decide_eq_true small
    have deg : (setLastOne g).totalDegree ≤ (setLastOne f).totalDegree := by
      by_contra! lt
      apply le.not_gt
      apply (O.affOrder _ _).mpr
      left; simpa only [exp_degree,O.graded] using lt
    exact deg.trans fits
  have high : O.batch.newRows.filter (fun g => !(low g)) = O.freeRows := by
    apply List.filter_congr
    intro g hg
    have deg := (C.opening_row O.affine O.compat O.graded O.batch hg).2.2.1
    by_cases z : C.order.degree g (Fin.last r) = 0
    · have large : ¬ (setLastOne g).totalDegree ≤ t := by dsimp [t]; omega
      simp [low,large,z]
    · have small : (setLastOne g).totalDegree ≤ t := by dsimp [t]; omega
      simp [low,small,z]
  have active : (O.batch.newRows.filter low).map setLastOne = O.active := by
    change _ = (O.batch.newRows.map setLastOne).filter _
    rw [List.filter_map]; rfl
  have raw : E.newRows = O.batch.newRows.map setLastOne := (O.projection A).retained ..
  have split : E.newRows = O.freeRows.map setLastOne ++ O.active := by
    rw [← active,← high,← List.map_append,split_at_degree low _ mono,raw]
  refine ⟨?_,?_,by rw [raw]; rfl⟩
  · change (projectState C.state).rows ++ E.newRows = O.ordinary ++ O.active
    rw [split,← List.append_assoc]; rfl
  · change insertLayer (headsOf O.affine (projectState C.state).rows)
        ((projectState C.state).queue \ selectedEdges (projectState C.state) (t+1))
        (headsOf O.affine E.newRows) = O.firstQueue
    rw [split,show headsOf O.affine (O.freeRows.map setLastOne ++ O.active) =
      headsOf O.affine (O.freeRows.map setLastOne) ++ headsOf O.affine O.active from List.map_append]
    rw [layer_append,← (O.projection A).pending,O.projected_prefix_heads A,O.free_heads]
    unfold firstQueue
    rw [O.ordinary_projected A]; rfl

end OpeningMatrix
end F4Support.AffineReturns
