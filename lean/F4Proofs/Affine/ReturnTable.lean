import F4Proofs.Affine.ReturnColumns

namespace F4Support.AffineReturns
open MvPolynomial Finset DegreeCompletion Pairs Mono
open scoped Classical
variable {K : Type*} [Field K] {r k e : ℕ}

/-- Polynomial data at a return on the degree-e layer. The extra rows are
the variable multiples of the active rows. Seed supports, recursive tails,
the pivot partition and the earliest reducer are computed from this data. -/
structure ReturnTable (K : Type*) [Field K] (r k e : ℕ) where
  order : MonomialOrder.{0,0} (Fin r)
  stored : Fin k → Poly K r
  active : List (Poly K r)
  monic : ∀ i, order.Monic (stored i)
  graded : ∀ i, (stored i).totalDegree ≤ (order.degree (stored i)).degree
  activeFit : ∀ p ∈ active, p.totalDegree ≤ e

namespace ReturnTable
variable (B : ReturnTable K r k e)

noncomputable def head (i : Fin k) : Mono r := B.order.degree (B.stored i)

def tails (i : Fin k) : Set (Mono r) := {u | ∃ a ∈ (B.stored i).support, (a : Mono r) = u}

def seeds : Set (Mono r) := {u | ∃ j, ∃ a ∈ (extraProducts B.active j).support, (a : Mono r) = u}

noncomputable def columns := presentSet B.head B.tails B.seeds (e+1)
noncomputable abbrev pivot := pivotLabel B.columns B.head
noncomputable abbrev first := firstAt B.columns B.head
noncomputable abbrev tail := tailLabel B.columns B.head
noncomputable abbrev reducers := reducerProducts B.stored B.head B.pivot B.first

private theorem seedDegree (v) (hv : v ∈ B.seeds) : v.deg ≤ e+1 := by
  obtain ⟨j,a,ha,rfl⟩ := hv
  rw [exp_degree]
  have fit := B.activeFit _ (List.get_mem B.active j.2)
  have le := totalDegree_mul (X j.1) (B.active.get j.2)
  have term : a.degree ≤ (extraProducts B.active j).totalDegree := le_totalDegree ha
  change a.degree ≤ (X j.1 * B.active.get j.2).totalDegree at term
  rw [totalDegree_X] at le
  omega

private theorem tailDegree (i v) (hv : v ∈ B.tails i) : v.deg ≤ (B.head i).deg := by
  obtain ⟨a,ha,rfl⟩ := hv
  exact (exp_degree _).trans_le ((le_totalDegree ha).trans ((B.graded i).trans_eq (exp_degree _).symm))

theorem column_spec (u : Mono r) : u ∈ B.columns ↔ PreColumn B.head B.tails B.seeds u :=
  mem_presentSet B.seedDegree B.tailDegree u

private theorem pivot_mem (j) : B.pivot j ∈ pivotSet B.columns B.head :=
  ((pivotSet B.columns B.head).equivFin.symm j).property

private abbrev firstSpec (j) := firstAt_spec B.columns B.head j

private theorem pivotUnit : IsUnit (coeffBlock B.reducers (exponentColumns B.pivot)) :=
  reducer_block_isUnit B.order B.stored B.head (fun _ => rfl) B.monic B.pivot
    (fun _ _ h => (pivotSet B.columns B.head).equivFin.symm.injective (Subtype.ext h))
    B.first (fun j => (B.firstSpec j).1)

private theorem coverage (v) (hv : v ∈ Set.range B.reducers ∪ Set.range (extraProducts B.active))
    (a : Exp r) (ha : a ∈ v.support) :
    a ∈ Set.range (Sum.elim (exponentColumns B.pivot) B.tail) := by
  apply ((column_partition B.columns B.head).2 a).mpr
  apply (B.column_spec _).mpr
  rcases hv with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · let q := Finsupp.equivFunOnFinite.symm (mdiv (B.pivot j) (B.head (B.first j)))
    have coeffNe := mem_support_iff.mp ha
    change coeff a (monomial q 1 * B.stored (B.first j)) ≠ 0 at coeffNe
    rw [coeff_monomial_mul'] at coeffNe
    split_ifs at coeffNe with le
    · have ht : a-q ∈ (B.stored (B.first j)).support := mem_support_iff.mpr (by simpa using coeffNe)
      have eq : mdiv (B.pivot j) (B.head (B.first j)) + (a-q : Exp r) = (a : Mono r) := by
        funext i
        change q i + (a i - q i) = a i
        exact Nat.add_sub_of_le (le i)
      rw [← eq]
      exact .reduce ((B.column_spec _).mp (mem_pivotSet.mp (B.pivot_mem j)).1) (B.firstSpec j).1
        (B.firstSpec j).2 ⟨_,ht,rfl⟩
    · exact (coeffNe rfl).elim
  · exact .seed ⟨j,a,ha,rfl⟩

theorem support_present {v : Poly K r}
    (hv : v ∈ Set.range B.reducers ∪ Set.range (extraProducts B.active))
    {a : Exp r} (ha : a ∈ v.support) : (a : Mono r) ∈ B.columns :=
  ((column_partition B.columns B.head).2 a).mp (B.coverage v hv a ha)

noncomputable def residual : Matrix (Fin r × Fin B.active.length)
    ↥(B.columns \ pivotSet B.columns B.head) K :=
  let U := coeffBlock B.reducers (exponentColumns B.pivot)
  let V := coeffBlock B.reducers B.tail
  let A := coeffBlock (extraProducts B.active) (exponentColumns B.pivot)
  let D := coeffBlock (extraProducts B.active) B.tail
  D - A * U⁻¹ * V

def IsOutput (rows : List (Poly K r)) : Prop :=
  Submodule.span K (Set.range rows.get) =
    Submodule.span K (Set.range (fun p => decodeColumns B.tail (B.residual p)))

/-- Only ordinary echelon row-space preservation remains at extraction.
The pivot block's invertibility and support coverage are derived above. -/
noncomputable def reduction {F : Fin (r+1) → Poly K r} {rows : List (Poly K r)} {t oldEnd layerStart : ℕ}
    (certDegree : Fin k → ℕ) (cert : ∀ i, B.stored i ∈ certificates F (certDegree i))
    (time : e+1 ≤ t)
    (ordinary : ∀ i : Fin k, i.val < oldEnd → certDegree i ≤ (B.head i).deg)
    (previous : ∀ i : Fin k, oldEnd ≤ i.val → i.val < layerStart →
      e+1 ≤ (B.head i).deg ∧ certDegree i ≤ t)
    (current : ∀ i : Fin k, layerStart ≤ i.val → (B.head i).deg = e ∧ certDegree i ≤ t)
    (covered : ∀ u : Mono r, u.deg = e+1 → ∃ i : Fin k, i.val < layerStart ∧ B.head i ≤ u)
    (out : B.IsOutput rows) : ReturnReduction F t B.active rows := by
  letI := B.pivotUnit.nonempty_invertible.some
  apply ReturnReduction.ofPreprocessedBlock B.stored B.head certDegree cert B.tails B.seeds B.pivot
    (fun j => (B.column_spec _).mp (mem_pivotSet.mp (B.pivot_mem j)).1) B.seedDegree B.tailDegree
    time ordinary previous current (fun j => covered (B.pivot j)) B.first
    (fun j => (B.firstSpec j).1) (fun j => (B.firstSpec j).2) B.tail
    (column_partition B.columns B.head).1 B.coverage
  simpa only [IsOutput, residual, Matrix.invOf_eq_nonsing_inv] using out

/-- Ordinary echelon output uses only irreducible tail columns. -/
theorem output_space {rows : List (Poly K r)} (out : B.IsOutput rows)
    (S : Submodule K (Poly K r)) (allowed : ∀ j, monomial (B.tail j) (1 : K) ∈ S) :
    Submodule.span K (Set.range rows.get) ≤ S := by
  rw [out]
  apply Submodule.span_le.mpr
  rintro _ ⟨p,rfl⟩
  change decodeColumns B.tail (B.residual p) ∈ S
  unfold decodeColumns
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ (fun j _ => S.smul_mem (B.residual p j) (allowed j))

theorem tail_irreducible (j) (i : Fin k) : ¬ B.head i ≤ (B.tail j : Mono r) := by
  intro dvd
  obtain ⟨present,notPivot⟩ := mem_sdiff.mp j.property
  exact notPivot (mem_pivotSet.mpr ⟨present,i,dvd⟩)

theorem tail_degree (j) : (B.tail j).degree ≤ e+1 := by
  have h := preColumn_degree_le B.head B.tails B.seeds B.seedDegree B.tailDegree
    ((B.column_spec j.val).mp (mem_sdiff.mp j.property).1)
  exact (exp_degree _).symm.trans_le h

end ReturnTable
end F4Support.AffineReturns
