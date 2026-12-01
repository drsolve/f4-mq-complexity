import F4Proofs.Affine.ReturnPropagation

namespace F4Support.AffineReturns
open MvPolynomial
open scoped Classical
variable {K : Type*} [Field K] {r : ℕ}

namespace ResidualEchelon
variable (m : MonomialOrder (Fin r))

private noncomputable abbrev key (p : Poly K r) := m.toSyn (m.degree p)
private noncomputable def normalize (p : Poly K r) := (m.leadingCoeff p)⁻¹ • p
private noncomputable def clear (p q : Poly K r) := p - coeff (m.degree q) p • q

private theorem normalized {p : Poly K r} (hp : p ≠ 0) :
    m.degree (normalize m p) = m.degree p ∧ m.Monic (normalize m p) := by
  have hn := m.leadingCoeff_ne_zero_iff.mpr hp
  have deg := m.degree_smul_of_mem_nonZeroDivisors (f := p) (mem_nonZeroDivisors_iff_ne_zero.mpr (inv_ne_zero hn))
  refine ⟨deg,?_⟩
  change coeff (m.degree (normalize m p)) (normalize m p) = 1
  rw [normalize,deg,coeff_smul]
  exact inv_mul_cancel₀ hn

private theorem clear_le (p q : Poly K r) :
    key m (clear m p q) ≤ max (key m p) (key m q) :=
  m.degree_sub_le.trans (sup_le_sup_left m.degree_smul_le _)

private theorem clear_lt {p q : Poly K r} (le : key m p ≤ key m q)
    (monic : m.Monic q) (nz : clear m p q ≠ 0) : key m (clear m p q) < key m q := by
  apply lt_of_le_of_ne ((clear_le m p q).trans_eq (max_eq_right le))
  intro eq
  have z := m.coeff_degree_ne_zero_iff.mpr nz
  rw [m.toSyn.injective eq] at z
  simp [clear,coeff_sub,coeff_smul,monic.coeff_degree] at z

/-- Insert one decoded Schur row into the descending monic echelon list.
Zero remainders are discarded. At each old pivot perform one ordinary
row subtraction before going on to the smaller pivot columns. -/
noncomputable def insertRow : List (Poly K r) → Poly K r → List (Poly K r)
  | [], p => if p = 0 then [] else [normalize m p]
  | q :: qs, p =>
    if p = 0 then q :: qs
    else if key m q < key m p then normalize m p :: q :: qs
    else q :: insertRow qs (clear m p q)

private theorem normalize_mem {p : Poly K r} (hp : p ≠ 0) (S : Submodule K (Poly K r)) :
    normalize m p ∈ S ↔ p ∈ S := by
  refine ⟨fun h => ?_,fun h => S.smul_mem _ h⟩
  have h' := S.smul_mem (m.leadingCoeff p) h
  simpa [normalize,smul_smul,m.leadingCoeff_ne_zero_iff.mpr hp] using h'

private theorem clear_mem (p q : Poly K r) (S : Submodule K (Poly K r)) (hq : q ∈ S) :
    clear m p q ∈ S ↔ p ∈ S := by
  have h := S.smul_mem (coeff (m.degree q) p) hq
  exact ⟨fun hc => by simpa [clear] using S.add_mem hc h,fun hp => S.sub_mem hp h⟩

private theorem insert_mem (S : Submodule K (Poly K r)) (qs : List (Poly K r)) (p : Poly K r) :
    (∀ x ∈ insertRow m qs p, x ∈ S) ↔ p ∈ S ∧ ∀ x ∈ qs, x ∈ S := by
  induction qs generalizing p with
  | nil => by_cases z : p = 0 <;> simp [insertRow,z,normalize_mem]
  | cons q qs ih =>
    by_cases z : p = 0
    · simp [insertRow,z]
    by_cases ht : key m q < key m p
    · simp [insertRow,z,ht,normalize_mem]
    · simp only [insertRow,if_neg z,if_neg ht,List.forall_mem_cons,ih]
      exact ⟨fun ⟨hq,hc,hs⟩ => ⟨(clear_mem m p q S hq).mp hc,hq,hs⟩,
        fun ⟨hp,hq,hs⟩ => ⟨hq,(clear_mem m p q S hq).mpr hp,hs⟩⟩

private theorem insert_below (qs : List (Poly K r)) (p q : Poly K r)
    (hp : p ≠ 0 → key m p < key m q) (hs : ∀ x ∈ qs, key m x < key m q) :
    ∀ x ∈ insertRow m qs p, key m x < key m q := by
  induction qs generalizing p with
  | nil =>
    by_cases z : p = 0
    · simp [insertRow,z]
    · simpa [insertRow,z,key,(normalized m z).1] using hp z
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp hs
    by_cases z : p = 0
    · simpa [insertRow,z] using hs
    by_cases cmp : key m x < key m p
    · simpa [insertRow,z,cmp,key,(normalized m z).1] using And.intro (hp z) hs
    · simp only [insertRow,if_neg z,if_neg cmp,List.forall_mem_cons]
      exact ⟨hx,ih _ (fun _ => (clear_le m p x).trans_lt (max_lt (hp z) hx)) ht⟩

abbrev Descending (rows : List (Poly K r)) : Prop :=
  rows.Pairwise (fun p q => m.toSyn (m.degree q) < m.toSyn (m.degree p))

private theorem insert_descending (qs : List (Poly K r)) (p : Poly K r)
    (one : ∀ q ∈ qs, m.Monic q) (sorted : Descending m qs) : Descending m (insertRow m qs p) := by
  induction qs generalizing p with
  | nil => by_cases z : p = 0 <;> simp [insertRow,z,Descending]
  | cons q qs ih =>
    obtain ⟨below,tail⟩ := List.pairwise_cons.mp sorted
    obtain ⟨hq,hqs⟩ := List.forall_mem_cons.mp one
    by_cases z : p = 0
    · simpa [insertRow,z] using sorted
    by_cases cmp : key m q < key m p
    · rw [insertRow,if_neg z,if_pos cmp]
      apply List.pairwise_cons.mpr
      rw [(normalized m z).1]
      exact ⟨List.forall_mem_cons.mpr ⟨cmp,fun x hx => (below x hx).trans cmp⟩,sorted⟩
    · rw [insertRow,if_neg z,if_neg cmp]
      exact List.pairwise_cons.mpr ⟨insert_below m _ _ _ (clear_lt m (le_of_not_gt cmp) hq) below,
        ih _ hqs tail⟩

private theorem insert_monic (qs : List (Poly K r)) (p : Poly K r)
    (one : ∀ q ∈ qs, m.Monic q) : ∀ q ∈ insertRow m qs p, m.Monic q := by
  induction qs generalizing p with
  | nil => by_cases z : p = 0 <;> simp [insertRow,z,normalized]
  | cons q qs ih =>
    by_cases z : p = 0
    · simpa [insertRow,z] using one
    by_cases cmp : key m q < key m p
    · simpa only [insertRow,if_neg z,if_pos cmp,List.forall_mem_cons] using
        And.intro (normalized m z).2 one
    · simp only [insertRow,if_neg z,if_neg cmp,List.forall_mem_cons]
      exact ⟨(List.forall_mem_cons.mp one).1,ih _ (List.forall_mem_cons.mp one).2⟩

/-- Forward elimination, retaining normalized nonzero rows in head order. -/
noncomputable def extract : List (Poly K r) → List (Poly K r)
  | [] => []
  | p :: rows => insertRow m (extract rows) p

theorem extract_spec (rows : List (Poly K r)) :
    (∀ p ∈ extract m rows, m.Monic p) ∧ Descending m (extract m rows) ∧
    ∀ S : Submodule K (Poly K r), (∀ p ∈ extract m rows, p ∈ S) ↔ ∀ p ∈ rows, p ∈ S := by
  induction rows with
  | nil => simp [extract,Descending]
  | cons p rows ih =>
    refine ⟨insert_monic m _ _ ih.1,insert_descending m _ _ ih.1 ih.2.1,?_⟩
    intro S
    rw [extract,insert_mem,ih.2.2 S,List.forall_mem_cons]

end ResidualEchelon
namespace ReturnTable
variable {k e : ℕ} (B : ReturnTable K r k e)

private noncomputable def residualRows : List (Poly K r) :=
  List.ofFn (fun i => decodeColumns B.tail (B.residual ((Fintype.equivFin _).symm i)))

private theorem mem_residualRows (p : Poly K r) : p ∈ B.residualRows ↔
    ∃ j, decodeColumns B.tail (B.residual j) = p := by
  rw [residualRows,List.mem_ofFn]
  exact ⟨fun ⟨i,h⟩ => ⟨_,h⟩,fun ⟨j,h⟩ => ⟨(Fintype.equivFin _) j,by simpa using h⟩⟩

/-- The nonzero echelon rows of the decoded residual coefficient matrix. -/
noncomputable def extracted := ResidualEchelon.extract B.order B.residualRows

abbrev EchelonOutput (rows : List (Poly K r)) : Prop :=
  B.IsOutput rows ∧ (∀ i, B.order.Monic (rows.get i)) ∧
    ResidualEchelon.Descending B.order rows ∧ Function.Injective (fun i => B.order.degree (rows.get i))

theorem extract_from_residual_rows (input : List (Poly K r))
    (mem : ∀ p, p ∈ input ↔ ∃ j, decodeColumns B.tail (B.residual j) = p) :
    B.EchelonOutput (ResidualEchelon.extract B.order input) := by
  obtain ⟨monic,sorted,span⟩ := ResidualEchelon.extract_spec B.order input
  have eq (S : Submodule K (Poly K r)) :
      (∀ p ∈ ResidualEchelon.extract B.order input, p ∈ S) ↔ ∀ j, decodeColumns B.tail (B.residual j) ∈ S := by
    rw [span]
    exact ⟨fun h j => h _ ((mem _).mpr ⟨j,rfl⟩),
      fun h p hp => by obtain ⟨j,rfl⟩ := (mem p).mp hp; exact h j⟩
  refine ⟨le_antisymm ?_ ?_,fun i => monic _ (List.get_mem ..),sorted,?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (eq _).mpr (fun j => Submodule.subset_span (Set.mem_range_self j)) _ (List.get_mem ..)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (eq _).mp (fun _ hp => Submodule.subset_span (List.mem_iff_get.mp hp)) j
  · intro i j same
    rcases lt_trichotomy i j with lt | equal | gt
    · exact ((sorted.rel_get_of_lt lt).ne (congrArg B.order.toSyn same.symm)).elim
    · exact equal
    · exact ((sorted.rel_get_of_lt gt).ne (congrArg B.order.toSyn same)).elim

theorem extracted_spec : B.EchelonOutput B.extracted :=
  B.extract_from_residual_rows B.residualRows B.mem_residualRows

end ReturnTable
end F4Support.AffineReturns
