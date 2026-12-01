import F4Proofs.Affine.ReturnStorage
import F4Proofs.Affine.ScheduledMatrix

namespace F4Support.AffineReturns
open MvPolynomial Finset DegreeCompletion Pairs
open scoped Classical
variable {K : Type*} [Field K] {r : ℕ} {F : Fin (r+1) → Poly K r}
variable {C : ReturnBoundary F} {J : Set (Mono r)}

namespace FilledStorage

/-- The batch from the linear layer produces just the normalized constant. -/
theorem final_output (S : FilledStorage C J 1) (A : ReturnHypotheses F) (low : 2 ≤ r+1)
    {rows : List (Poly K r)} (output : S.table.EchelonOutput rows) : rows = [1] := by
  have h := S.result_of_output A low output
  obtain ⟨p,eq⟩ := List.length_eq_one_iff.mp (show rows.length = 1 from h.2.1)
  have mem : p ∈ rows := eq ▸ List.mem_cons_self
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp mem
  have one := output.2.1 j
  rw [hj] at one
  have td := (h.2.2 p (Submodule.subset_span ⟨j,hj⟩) one.ne_zero).1
  have top := S.table.order.degree_eq_zero_iff_totalDegree_eq_zero.mpr td
  have constant := S.table.order.eq_C_of_degree_eq_zero top
  rw [one.leadingCoeff_eq_one,map_one] at constant
  simpa [constant] using eq

theorem final_extraction (S : FilledStorage C J 1) (A : ReturnHypotheses F) (low : 2 ≤ r+1) :
    S.table.extracted = [1] := S.final_output A low S.table.extracted_spec

/-- Starting at a filled layer, take successive polynomial Schur batches
down to degree zero, carrying the storage constructed at each step. -/
noncomputable def descend (A : ReturnHypotheses F) :
    (e : ℕ) → FilledStorage C J e → 2*e ≤ r+1 →
      (∀ d < e, (SquareMQ.standardSlice J d).card = layer (r+1) d) → List (List (Poly K r))
  | 0, _, _, _ => []
  | b+1, S, low, hilbert =>
    S.table.extracted :: descend A b (S.advance A low (hilbert b (by omega))) (by omega)
      (fun d hd => hilbert d (by omega))

/-- All ranks and minimum certificate degrees in the descending sequence.
The list on the left fixes both the number of batches and their order. -/
theorem descend_spec (A : ReturnHypotheses F) (e : ℕ) (S : FilledStorage C J e)
    (low : 2*e ≤ r+1) (hilbert : ∀ d < e, (SquareMQ.standardSlice J d).card = layer (r+1) d) :
    List.Forall₂ (fun b (rows : List (Poly K r)) =>
      rows.length = layer (r+1) b ∧ (b = 0 → rows = [1]) ∧
      ∀ p ∈ Submodule.span K (Set.range rows.get), p ≠ 0 →
        p.totalDegree = b ∧ ∀ d, p ∈ certificates F d ↔ r+1-b+1 ≤ d)
      (List.range e).reverse (descend A e S low hilbert) := by
  induction e with
  | zero => exact .nil
  | succ b ih =>
    rw [List.range_succ,List.reverse_append]
    have result := S.step_result A low
    exact .cons ⟨result.2.1,fun eq => by subst b; exact S.final_extraction A low,result.2.2⟩
      (ih _ _ _)

private theorem output_fresh {k e : ℕ} (B : ReturnTable K r k e)
    {rows : List (Poly K r)} (output : B.EchelonOutput rows) (j : Fin rows.length) (i : Fin k) :
    ¬ B.head i ≤ (B.order.degree (rows.get j) : Mono r) := by
  let T := B.order.degree (rows.get j)
  intro dvd
  have hz := B.output_space output.1 (LinearMap.ker (lcoeff K T)) (by
    intro a
    have ne : B.tail a ≠ T := fun eq => B.tail_irreducible a i (eq.symm ▸ dvd)
    change coeff T (monomial (B.tail a) (1 : K)) = 0
    simp [coeff_monomial,ne])
  exact (B.order.coeff_degree_ne_zero_iff.mpr (output.2.1 j).ne_zero)
    (hz (Submodule.subset_span (Set.mem_range_self j)))

theorem output_layer {b : ℕ} (S : FilledStorage C J (b+1))
    (A : ReturnHypotheses F) (low : 2*(b+1) ≤ r+1)
    {rows : List (Poly K r)} (output : S.table.EchelonOutput rows) :
    CompleteLayer b (List.ofFn S.table.head)
      (List.ofFn (fun i => (S.table.order.degree (rows.get i) : Mono r))) := by
  let old := List.ofFn S.table.head
  let heads := List.ofFn (fun i => (S.table.order.degree (rows.get i) : Mono r))
  have result := S.result_of_output A low output
  have one := output.2.1
  have unique := output.2.2.2
  have nd : heads.Nodup := List.nodup_ofFn_ofInjective (fun i j eq => unique (Finsupp.ext (congrFun eq)))
  have degree (v) (hv : v ∈ heads) : Mono.deg v = b := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact (exp_degree _).trans ((S.graded _).trans ((result.2.2 _
      (Submodule.subset_span (Set.mem_range_self i)) (one i).ne_zero).1))
  have fresh (v) (hv : v ∈ heads) (u) (hu : u ∈ old) : ¬ u ≤ v := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hu
    exact output_fresh _ output i j
  have cover (v) (hv : v ∈ heads) (i) : ∃ u ∈ old, u ≤ timesVar v i := by
    obtain ⟨j,h⟩ := S.filled (timesVar v i) ((deg_add_single v i 1).trans (by rw [degree v hv]))
    exact ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,h⟩
  exact ⟨nd,degree,fresh,cover⟩

theorem extracted_layer {b : ℕ} (S : FilledStorage C J (b+1))
    (A : ReturnHypotheses F) (low : 2*(b+1) ≤ r+1) :
    CompleteLayer b (List.ofFn S.table.head)
      (List.ofFn (fun i => (S.table.order.degree (S.table.extracted.get i) : Mono r))) :=
  S.output_layer A low S.table.extracted_spec

/-- Inserting these extracted heads into a higher pending queue creates
the next batch. The prefix for insertion is exactly the preceding table. -/
theorem extracted_queue {b : ℕ} (S : FilledStorage C J (b+1))
    (A : ReturnHypotheses F) (low : 2*(b+1) ≤ r+1)
    (pending : Finset (Mono r × Mono r)) (above : ∀ p ∈ pending, b+1 < (mlcm p.1 p.2).deg) :
    let old := List.ofFn S.table.head
    let heads := List.ofFn (fun i => (S.table.order.degree (S.table.extracted.get i) : Mono r))
    let Q := insertLayer old pending heads
    let selected := Q.filter fun p => (mlcm p.1 p.2).deg = b+1
    (∀ p ∈ Q, b+1 ≤ (mlcm p.1 p.2).deg) ∧ selected = createdPairs old heads ∧
      selected.card = r * layer (r+1) b := by
  intro old heads Q selected
  have shape := S.extracted_layer A low
  have result := S.step_result A low
  obtain ⟨floor,count⟩ := complete_layer_batch old heads pending b above shape.unique shape.degree shape.fresh shape.covered
  exact ⟨floor,selected_pairs_eq_created old heads pending b above shape.unique shape.degree shape.fresh shape.covered,
    count.trans (by simp [heads,result.2.1])⟩

end FilledStorage
end F4Support.AffineReturns
