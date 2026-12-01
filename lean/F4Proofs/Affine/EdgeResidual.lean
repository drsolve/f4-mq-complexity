import Mathlib.LinearAlgebra.Matrix.Rank
import F4Proofs.Affine.ScheduledRows
import F4Proofs.Affine.ReturnEchelon

namespace F4Support.AffineReturns
open Finset DegreeCompletion Pairs
open scoped Classical
variable {K : Type*} [Field K] {r k e : ℕ}

namespace ReturnTable
variable (B : ReturnTable K r k e)

/-- The right half of a selected pair, with endpoints read from storage. -/
noncomputable def pairExtra (p : Edge r) :=
  halfRow B.order (B.endpoint p.2) (pairLcm B.order (B.paired p))

/-- Schur elimination on the extra polynomial rows indexed by selected edges. -/
noncomputable def edgeResidual (edges : Finset (Edge r)) :
    Matrix ↥edges ↥(B.columns \ pivotSet B.columns B.head) K :=
  let U := coeffBlock B.reducers (exponentColumns B.pivot)
  let V := coeffBlock B.reducers B.tail
  let extra := fun p : ↥edges => B.pairExtra p.val
  coeffBlock extra B.tail - coeffBlock extra (exponentColumns B.pivot) * U⁻¹ * V

noncomputable def edgeOutput (edges : Finset (Edge r)) (enum : Fin edges.card ≃ ↥edges) :=
  ResidualEchelon.extract B.order
    (List.ofFn fun i => decodeColumns B.tail (B.edgeResidual edges (enum i)))

private theorem decode_tail_injective : Function.Injective (decodeColumns (K := K) B.tail) := by
  have unique : Function.Injective B.tail := fun x y eq =>
    Sum.inr.inj ((column_partition B.columns B.head).1 (a₁ := Sum.inr x) (a₂ := Sum.inr y) eq)
  have read (v) (i) : MvPolynomial.coeff (B.tail i) (decodeColumns B.tail v : Poly K r) = v i := by
    simp [decodeColumns,LinearMap.sum_apply,
      MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,unique.eq_iff]
  intro x y eq
  funext i
  rw [← read x i,eq,read]

/-- The rank is that of the coefficient matrix on selected edges, including
any dependent or zero rows discarded during echelonization. -/
theorem edge_rank (edges : Finset (Edge r)) (enum : Fin edges.card ≃ ↥edges)
    (out : B.EchelonOutput (B.edgeOutput edges enum)) :
    (B.edgeResidual edges).rank = (B.edgeOutput edges enum).length := by
  let R := B.edgeResidual edges
  let dec := decodeColumns (K := K) B.tail
  let input := List.ofFn (fun i => dec (R (enum i)))
  let rows := B.edgeOutput edges enum
  have span := (ResidualEchelon.extract_spec B.order input).2.2
  have same (S : Submodule K (Poly K r)) : (∀ p ∈ rows, p ∈ S) ↔ ∀ i, dec (R i) ∈ S := by
    rw [show rows = ResidualEchelon.extract B.order input from rfl,span]
    simp only [input,List.mem_ofFn]
    exact ⟨fun h i => h _ ⟨enum.symm i,by rw [enum.apply_symm_apply]⟩,
      fun h _ ⟨i,eq⟩ => eq ▸ h (enum i)⟩
  have spaces : Submodule.span K (Set.range (dec ∘ R.row)) = Submodule.span K (Set.range rows.get) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (same _).mp (fun _ hp => Submodule.subset_span (List.mem_iff_get.mp hp)) i
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (same _).mpr (fun j => Submodule.subset_span (Set.mem_range_self j)) _ (List.get_mem _ i)
  calc
    R.rank = Module.finrank K (Submodule.span K (Set.range R.row)) := R.rank_eq_finrank_span_row
    _ = Module.finrank K ((Submodule.span K (Set.range R.row)).map dec) :=
      (Submodule.equivMapOfInjective dec B.decode_tail_injective _).finrank_eq
    _ = Module.finrank K (Submodule.span K (Set.range rows.get)) := by
      rw [Submodule.map_span,← Set.range_comp,spaces]
    _ = rows.length := by
      simpa only [Fintype.card_fin] using finrank_span_eq_card
        (independent_of_distinct_monic_heads rows.get out.2.1 out.2.2.2)

end ReturnTable

namespace LayerInsertion
variable {B : ReturnTable K r k e} {old : List (Poly K r)} (I : LayerInsertion B old)
include I

/-- Every selected edge occurs once in the variable-by-active-row indexing.
The bijection preserves polynomial coefficients in every residual column. -/
theorem residual_reindex (pending : Finset (Edge r))
    (above : ∀ p ∈ pending, e+1 < (mlcm p.1 p.2).deg) :
    let Q := insertLayer (headsOf B.order old) pending (headsOf B.order B.active)
    let edges := Q.filter fun p => (mlcm p.1 p.2).deg = e+1
    ∃ perm : (Fin r × Fin B.active.length) ≃ ↥edges, ∀ j,
      B.pairExtra (perm j).val = extraProducts B.active j ∧
      B.edgeResidual edges (perm j) = B.residual j := by
  intro Q edges
  let head := fun j : Fin B.active.length => (B.order.degree (B.active.get j) : Mono r)
  have created : edges = createdPairs (headsOf B.order old) (headsOf B.order B.active) :=
    selected_pairs_eq_created _ _ _ e above I.unique I.degree I.fresh I.covered
  have occurs (j : Fin r × Fin B.active.length) :
      ∃ p : ↥edges, p.val.2 = head j.2 ∧ mlcm p.val.1 p.val.2 = timesVar (head j.2) j.1 := by
    obtain ⟨p,hp,h,t⟩ := created_covers_variables _ _ e I.unique I.degree I.fresh I.covered
      (head j.2) (List.mem_map.mpr ⟨_,List.get_mem _ j.2,rfl⟩) j.1
    exact ⟨⟨p,created.symm ▸ hp⟩,h,t⟩
  choose pick shape using occurs
  have unique : Function.Injective head := by
    apply List.nodup_ofFn.mp
    change (List.ofFn (fun j : Fin B.active.length => (B.order.degree B.active[j.val] : Mono r))).Nodup
    rw [List.ofFn_getElem_eq_map B.active (fun f => (B.order.degree f : Mono r))]; exact I.unique
  have inj : Function.Injective pick := by
    intro x y eq
    have same : (pick x).val = (pick y).val := congrArg Subtype.val eq
    have right := (shape x).1.symm.trans ((congrArg Prod.snd same).trans (shape y).1)
    have top := (shape x).2.symm.trans ((congrArg (fun p : Edge r => mlcm p.1 p.2) same).trans (shape y).2)
    rw [right] at top
    exact Prod.ext (var_injective _ top) (unique right)
  have card := (complete_layer_batch _ _ _ e above I.unique I.degree I.fresh I.covered).2
  have bij := (Fintype.bijective_iff_injective_and_card pick).mpr ⟨inj,by
    simpa [edges,Q,headsOf] using card.symm⟩
  refine ⟨Equiv.ofBijective pick bij,fun j => ?_⟩
  rcases j with ⟨i,j⟩
  let p := pick (i,j)
  have rhs := (shape (i,j)).1
  have form := (shape (i,j)).2.trans (congrArg (fun v => timesVar v i) rhs.symm)
  have extra : B.pairExtra p.val = extraProducts B.active (i,j) :=
    (I.prefix_halves (created ▸ p.property) j rhs.symm i form).2
  refine ⟨extra,?_⟩
  change B.edgeResidual edges p = B.residual (i,j)
  funext col
  simp only [ReturnTable.edgeResidual,ReturnTable.residual,Matrix.sub_apply,Matrix.mul_apply,coeffBlock,extra]

theorem edge_output_spec (pending : Finset (Edge r))
    (above : ∀ p ∈ pending, e+1 < (mlcm p.1 p.2).deg) :
    let Q := insertLayer (headsOf B.order old) pending (headsOf B.order B.active)
    let edges := Q.filter fun p => (mlcm p.1 p.2).deg = e+1
    ∀ enum : Fin edges.card ≃ ↥edges, B.EchelonOutput (B.edgeOutput edges enum) := by
  intro Q edges enum
  obtain ⟨perm,same⟩ := I.residual_reindex pending above
  apply B.extract_from_residual_rows
  intro p
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨perm.symm (enum i),by rw [← (same _).2,perm.apply_symm_apply]⟩
  · rintro ⟨j,rfl⟩
    exact ⟨enum.symm (perm j),by rw [enum.apply_symm_apply,(same j).2]⟩

end LayerInsertion
end F4Support.AffineReturns
