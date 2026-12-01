import F4Proofs.Affine.AffineReturnSchur

namespace F4Support.AffineReturns

open MvPolynomial Pairs Finset
variable {K : Type*} [Field K] {r k : ℕ}

/-- Degree bound on every column of the recursive affine matrix closure. -/
theorem preColumn_degree_le (head : Fin k → Mono r) (tail : Fin k → Set (Mono r))
    (seeds : Set (Mono r)) {d : ℕ} (seed : ∀ v ∈ seeds, v.deg ≤ d)
    (tails : ∀ i v, v ∈ tail i → v.deg ≤ (head i).deg) {c : Mono r}
    (present : PreColumn head tail seeds c) : c.deg ≤ d := by
  induction present with
  | seed h => exact seed _ h
  | @reduce c i v _ dv _ ht ih =>
    have eq := deg_mdiv dv
    have small := tails i v ht
    have add : (mdiv c (head i) + v).deg = (mdiv c (head i)).deg + v.deg := sum_add_distrib
    omega

noncomputable def quotientMonomial (col head : Mono r) : Poly K r :=
  monomial (Finsupp.equivFunOnFinite.symm (mdiv col head)) 1

private theorem quotientMonomial_degree {col head : Mono r} (dvd : head ≤ col) :
    (quotientMonomial (K := K) col head).totalDegree = col.deg - head.deg := by
  classical
  let q := Finsupp.equivFunOnFinite.symm (mdiv col head)
  have sum : q.sum (fun _ e => e) = (mdiv col head).deg := by
    change (∑ j ∈ q.support, q j) = ∑ j, q j
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ out => Finsupp.notMem_support_iff.mp out)
  rw [quotientMonomial,totalDegree_monomial _ one_ne_zero]
  change q.sum _ = _
  have := deg_mdiv dvd
  omega

/-- The coefficient matrix on a labelled block of columns. -/
noncomputable def coeffBlock {ι κ : Type*} (row : ι → Poly K r) (label : κ → Fin r →₀ ℕ) :
    Matrix ι κ K := fun i j => coeff (label j) (row i)

noncomputable def decodeColumns {κ : Type*} [Fintype κ] (label : κ → Fin r →₀ ℕ) :
    (κ → K) →ₗ[K] Poly K r :=
  ∑ j, (LinearMap.proj j).smulRight (monomial (label j) 1)

private theorem decode_eq {κ : Type*} [Fintype κ] (label : κ → Fin r →₀ ℕ) (v : κ → K) :
    decodeColumns label v = ∑ j, monomial (label j) (v j) := by
  classical
  simp [decodeColumns,LinearMap.sum_apply,smul_eq_C_mul,C_mul_monomial]

/-- Reading and then decoding the two coefficient blocks recovers the entire
polynomial, even if the matrix column set strictly contains its support. -/
theorem decode_partition {α β : Type*} [Fintype α] [Fintype β]
    (l : α → Fin r →₀ ℕ) (t : β → Fin r →₀ ℕ) (unique : Function.Injective (Sum.elim l t))
    (p : Poly K r) (covers : ∀ e ∈ p.support, e ∈ Set.range (Sum.elim l t)) :
    decodeColumns l (fun i => coeff (l i) p) + decodeColumns t (fun j => coeff (t j) p) = p := by
  classical
  rw [decode_eq,decode_eq]
  let key := Sum.elim l t
  let term := fun e => monomial e (coeff e p)
  calc
    _ = ∑ i : α ⊕ β, term (key i) := (Fintype.sum_sum_type ..).symm
    _ = ∑ e ∈ univ.image key, term e := (Finset.sum_image (fun _ _ _ _ eq => unique eq)).symm
    _ = ∑ e ∈ p.support, term e := by
      symm
      apply Finset.sum_subset
      · intro e he
        obtain ⟨j,rfl⟩ := covers e he
        exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
      · intro e _ absent
        have hz := not_ne_iff.mp (mt mem_support_iff.mpr absent)
        simp [term,hz]
    _ = p := support_sum_monomial_coeff p

noncomputable def reducerProducts {n : ℕ} (stored : Fin k → Poly K r) (head : Fin k → Mono r)
    (column : Fin n → Mono r) (first : Fin n → Fin k) (j : Fin n) :=
  quotientMonomial (column j) (head (first j)) * stored (first j)

noncomputable def exponentColumns {n : ℕ} (column : Fin n → Mono r) (j : Fin n) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (column j)

noncomputable def extraProducts (old : List (Poly K r)) (p : Fin r × Fin old.length) :=
  X p.1 * old.get p.2

/-- The Schur constructor with the polynomial reducer rows and budgets read
from the actual first-divisor indices of present columns. A bound per reducer
multiple is no longer an input. -/
noncomputable def ReturnReduction.ofPreprocessedBlock {F : Fin (r+1) → Poly K r}
    {old newRows : List (Poly K r)} {n e t oldEnd layerStart : ℕ} {c : Type*}
    (stored : Fin k → Poly K r) (head : Fin k → Mono r) (certDegree : Fin k → ℕ)
    (cert : ∀ i, stored i ∈ certificates F (certDegree i))
    (tail : Fin k → Set (Mono r)) (seeds : Set (Mono r)) (column : Fin n → Mono r)
    (present : ∀ j, PreColumn head tail seeds (column j))
    (seedDegree : ∀ v ∈ seeds, v.deg ≤ e+1) (tails : ∀ i v, v ∈ tail i → v.deg ≤ (head i).deg)
    (time : e+1 ≤ t)
    (ordinary : ∀ i : Fin k, i.val < oldEnd → certDegree i ≤ (head i).deg)
    (previous : ∀ i : Fin k, oldEnd ≤ i.val → i.val < layerStart →
      e+1 ≤ (head i).deg ∧ certDegree i ≤ t)
    (current : ∀ i : Fin k, layerStart ≤ i.val → (head i).deg = e ∧ certDegree i ≤ t)
    (covered : ∀ j, (column j).deg = e+1 → ∃ i : Fin k, i.val < layerStart ∧ head i ≤ column j)
    (first : Fin n → Fin k) (divides : ∀ j, head (first j) ≤ column j)
    (earliest : ∀ j i, i < first j → ¬ head i ≤ column j)
    [Fintype c] (tailCol : c → Fin r →₀ ℕ)

    (unique : Function.Injective (Sum.elim (exponentColumns column) tailCol))
    (coverage : ∀ v ∈ Set.range (reducerProducts stored head column first) ∪ Set.range (extraProducts old),
      ∀ e ∈ v.support, e ∈ Set.range (Sum.elim (exponentColumns column) tailCol))
    [Invertible (coeffBlock (reducerProducts stored head column first) (exponentColumns column))]
    (echelon : let reducers := reducerProducts stored head column first
               let extras := extraProducts old
               let U := coeffBlock reducers (exponentColumns column)
               let V := coeffBlock reducers tailCol
               let A := coeffBlock extras (exponentColumns column)
               let B := coeffBlock extras tailCol
               Submodule.span K (Set.range newRows.get) =
                 Submodule.span K (Set.range (fun p => decodeColumns tailCol ((B - A * ⅟U * V) p)))) :
    ReturnReduction F t old newRows := by
  let reducers := reducerProducts stored head column first
  let extras := extraProducts old
  apply ReturnReduction.ofSchurBlock (coeffBlock reducers (exponentColumns column)) (coeffBlock reducers tailCol)
    (coeffBlock extras (exponentColumns column)) (coeffBlock extras tailCol) (decodeColumns (exponentColumns column)) (decodeColumns tailCol)
    (fun j => stored (first j)) (fun j => quotientMonomial (column j) (head (first j)))
    (fun j => certDegree (first j)) (fun j => cert (first j)) _ _ _ echelon
  · intro j
    rw [quotientMonomial_degree (divides j)]
    exact earliest_reducer_certificate head certDegree (column j)
      (preColumn_degree_le head tail seeds seedDegree tails (present j)) time ordinary previous current
      (covered j) (first j) (divides j) (earliest j)
  · intro j
    exact decode_partition (exponentColumns column) tailCol unique (reducers j) (coverage _ (Or.inl ⟨j,rfl⟩))
  · intro p
    exact decode_partition (exponentColumns column) tailCol unique (extras p) (coverage _ (Or.inr ⟨p,rfl⟩))

end F4Support.AffineReturns
