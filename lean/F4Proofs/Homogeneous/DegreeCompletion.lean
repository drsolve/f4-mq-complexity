import F4Proofs.Affine.AffineReturnPairs
import F4Proofs.Affine.AffineReturnAlgebra
import Mathlib.Tactic.Abel

namespace F4Support.DegreeCompletion

open Finset Pairs AffineReturns
open scoped Classical

variable {r : ℕ}

abbrev Edge (r : ℕ) := Mono r × Mono r

/-- A test on the later endpoint gives a witness only among old rows whose
lcms divide T. Minimize degree first, then the insertion index. -/
private theorem retained_below {k : ℕ} (old : Fin k → Mono r) (v T : Mono r)
    (hv : v ≤ T) (someOld : ∃ i, old i ≤ T) :
    ∃ i, retained old v i ∧ old i ≤ T := by
  classical
  let candidates := univ.filter fun i => old i ≤ T
  obtain ⟨j,hj⟩ := someOld
  have ne : candidates.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨a,ha,best⟩ := exists_min_image candidates (fun i => (mlcm (old i) v).deg) ne
  let ties := univ.filter fun i => mlcm (old i) v = mlcm (old a) v
  have tied : ties.Nonempty := ⟨a,by simp [ties]⟩
  let i := ties.min' tied
  have eq : mlcm (old i) v = mlcm (old a) v := (mem_filter.mp (min'_mem ties tied)).2
  have cap := mlcm_le (mem_filter.mp ha).2 hv
  refine ⟨i,⟨?_,?_⟩,(le_mlcm_left _ _).trans (eq ▸ cap)⟩
  · rintro ⟨b,lt⟩
    rw [eq] at lt
    have mem : b ∈ candidates := mem_filter.mpr ⟨mem_univ _,(le_mlcm_left _ _).trans (lt.le.trans cap)⟩
    exact (SquareMQ.degree_lt_of_proper_divisor lt.le lt.ne).not_ge (best b mem)
  · intro b earlier same
    exact earlier.not_ge (min'_le ties b (mem_filter.mpr ⟨mem_univ _,same.trans eq⟩))

/-- At each common multiple, agreement on the available pair edges
forces agreement between all divisor heads. Bool suffices to test
connectivity, including for the finite-degree Buchberger criterion. -/
def Covers (heads : List (Mono r)) (edges : Set (Edge r)) : Prop :=
  ∀ T (color : Mono r → Bool),
    (∀ p ∈ edges, mlcm p.1 p.2 ≤ T → color p.1 = color p.2) →
    ∀ u ∈ heads, ∀ v ∈ heads, u ≤ T → v ≤ T → color u = color v

theorem covers_empty : Covers ([] : List (Mono r)) ∅ := by simp [Covers]

/-- The actual four-step queue update preserves the truncated pair
criterion. Deleted old pairs are recovered at their two strictly smaller
mixed lcms. Processed pairs may be reused at every subsequent insertion. -/
theorem covers_insert (old : List (Mono r)) (v : Mono r)
    (pending : Finset (Edge r)) (donePairs : Set (Edge r))
    (endpoints : ∀ p ∈ pending, p.1 ∈ old ∧ p.2 ∈ old)
    (before : Covers old (↑pending ∪ donePairs)) :
    Covers (old ++ [v]) (↑(insertQueue old.get v pending) ∪ donePairs) := by
  classical
  intro T color
  induction h : T.deg using Nat.strong_induction_on generalizing T with
  | h d ih =>
    intro agree
    have previous : ∀ p ∈ (↑pending ∪ donePairs : Set (Edge r)),
        mlcm p.1 p.2 ≤ T → color p.1 = color p.2 := by
      intro p hp cap
      rcases hp with pend | done
      · by_cases saved : survivesInsertion p v
        · exact agree p (Or.inl (mem_union_left _ (mem_filter.mpr ⟨pend,saved⟩))) cap
        · have cuts : mlcm p.1 v < mlcm p.1 p.2 ∧ mlcm p.2 v < mlcm p.1 p.2 :=
            Classical.byContradiction saved
          have link (w : Mono r) (mem : w ∈ old) (cut : mlcm w v < mlcm p.1 p.2) :
              color w = color v := by
            let U := mlcm w v
            have less : U.deg < d := by
              rw [← h]
              exact SquareMQ.degree_lt_of_proper_divisor (cut.le.trans cap)
                (fun eq => cut.not_ge (cap.trans eq.ge))
            apply ih U.deg less U rfl (fun edge he small => agree edge he (small.trans (cut.le.trans cap)))
            · simp [mem]
            · simp
            · exact le_mlcm_left w v
            · exact le_mlcm_right w v
          exact (link _ (endpoints p pend).1 cuts.1).trans (link _ (endpoints p pend).2 cuts.2).symm
      · exact agree p (Or.inr done) cap
    have oldEq := before T color previous
    intro u hu w hw uT wT
    have link (a) (mem : a ∈ old) (aT : a ≤ T) (vT : v ≤ T) : color a = color v := by
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp mem
      obtain ⟨i,ret,cap⟩ := retained_below old.get v T vT ⟨j,hj ▸ aT⟩
      have edge : (old.get i,v) ∈ insertQueue old.get v pending :=
        mem_union_right _ (mem_image.mpr ⟨i,by simpa [newPairs] using ret,rfl⟩)
      exact (oldEq a mem _ (List.get_mem ..) aT cap).trans
        (agree _ (Or.inl edge) (mlcm_le cap vT))
    simp only [List.mem_append,List.mem_singleton] at hu hw
    rcases hu with hu | rfl <;> rcases hw with hw | rfl
    · exact oldEq u hu w hw uT wT
    · exact link u hu uT wT
    · exact (link _ hw wT uT).symm
    · rfl

/-- Moving selected pairs into the processed set preserves the test on every
degree, even when deletion and processing have taken place in earlier rounds. -/
theorem covers_process {heads : List (Mono r)} {pending : Finset (Edge r)} {donePairs : Set (Edge r)}
    (state : Covers heads (↑pending ∪ donePairs)) (selected : Finset (Edge r))
    (sub : selected ⊆ pending) :
    Covers heads (↑(pending \ selected) ∪ (↑selected ∪ donePairs)) := by
  have eq : (↑(pending \ selected) ∪ (↑selected ∪ donePairs) : Set (Edge r)) =
      ↑pending ∪ donePairs := by
    ext p
    simp only [Set.mem_union,mem_coe,mem_sdiff]
    by_cases h : p ∈ selected <;> simp [h]
    exact Or.inl (sub h)
  rwa [eq]

/-- At a fixed common multiple the normalized row difference telescopes
along the surviving edges. Membership in S represents a standard
representation using strictly lower head columns. -/
theorem all_pair_differences {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {heads : List (Mono r)} {edges : Set (Edge r)} (state : Covers heads edges)
    (T : Mono r) (row : Mono r → V) (S : Submodule K V)
    (resolved : ∀ p ∈ edges, mlcm p.1 p.2 ≤ T → row p.1 - row p.2 ∈ S)
    {u v : Mono r} (hu : u ∈ heads) (hv : v ∈ heads) (uT : u ≤ T) (vT : v ≤ T) :
    row u - row v ∈ S := by
  classical
  let color := fun w => decide (row w - row v ∈ S)
  have same := state T color (fun p hp cap => by
    have diff := resolved p hp cap
    apply decide_eq_decide.mpr
    constructor
    · intro h
      rw [show row p.2-row v = (row p.1-row v)-(row p.1-row p.2) by abel]
      exact S.sub_mem h diff
    · intro h
      simpa only [sub_add_sub_cancel] using S.add_mem diff h) u hu v hv uT vT
  simpa [color] using same

section Columns
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Span of homogeneous row multiples with head column strictly below k.
Column indices increase with the monomial order within the fixed degree. -/
def below (row : ι → V) (head : ι → ℕ) (k : ℕ) : Submodule K V :=
  Submodule.span K {v | ∃ i, head i < k ∧ row i = v}

private theorem row_mem_below (row : ι → V) (head : ι → ℕ) {i k} (hi : head i < k) :
    row i ∈ below (K := K) row head k := Submodule.subset_span ⟨i,hi,rfl⟩

/-- Remove one entire head fibre when its coefficient in f is zero.
All differences of monic rows of that fibre have lower representations. -/
theorem drop_column (row : ι → V) (head : ι → ℕ) (k : ℕ) (c : V →ₗ[K] K)
    (lower : ∀ i, head i < k → c (row i) = 0) (monic : ∀ i, head i = k → c (row i) = 1)
    (differences : ∀ i j, head i = k → head j = k → row i-row j ∈ below (K := K) row head k)
    {f : V} (hf : f ∈ below (K := K) row head (k+1)) (zero : c f = 0) : f ∈ below (K := K) row head k := by
  classical
  by_cases existsHead : ∃ j, head j = k
  · obtain ⟨j,hj⟩ := existsHead
    let remove := LinearMap.id (R := K) (M := V) - c.smulRight (row j)
    have maps : below (K := K) row head (k+1) ≤ (below (K := K) row head k).comap remove := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      change row i - c (row i) • row j ∈ below (K := K) row head k
      rcases Nat.lt_or_eq_of_le (by omega : head i ≤ k) with lt | eq
      · simpa [lower i lt] using row_mem_below (K := K) row head lt
      · simpa [monic i eq] using differences i j eq hj
    have mem : f - c f • row j ∈ below (K := K) row head k := maps hf
    simpa [zero] using mem
  · apply (show below (K := K) row head (k+1) ≤ below (K := K) row head k from ?_) hf
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have ne : head i ≠ k := fun eq => existsHead ⟨i,eq⟩
    exact row_mem_below (K := K) row head (by omega)

/-- Truncated Buchberger criterion in one homogeneous degree. Every nonzero
leading column in the span of the row multiples occurs as a multiple head
when the critical differences have standard representations. -/
theorem leading_column (row : ι → V) (head : ι → ℕ) (coeff : ℕ → V →ₗ[K] K)
    (monic : ∀ i, coeff (head i) (row i) = 1)
    (triangular : ∀ i k, head i < k → coeff k (row i) = 0)
    (differences : ∀ i j, head i = head j → row i-row j ∈ below (K := K) row head (head i))
    {f : V} (j : ℕ) (nonzero : coeff j f ≠ 0) (leading : ∀ k, j < k → coeff k f = 0)
    (bound : ℕ) (hf : f ∈ below (K := K) row head bound) : ∃ i, head i = j := by
  induction bound with
  | zero =>
    have empty : below (K := K) row head 0 = ⊥ := by simp [below]
    rw [empty,Submodule.mem_bot] at hf
    exact False.elim (nonzero (by simp [hf]))
  | succ k ih =>
    by_cases high : j < k
    · apply ih
      apply drop_column row head k (coeff k) (fun i => triangular i k)
        (fun i eq => eq ▸ monic i) _ hf (leading k high)
      intro i l hi hl
      exact hi ▸ differences i l (hi.trans hl.symm)
    · by_contra missing
      have vanish : below (K := K) row head (k+1) ≤ LinearMap.ker (coeff j) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,hi,rfl⟩
        have ne : head i ≠ j := fun eq => missing ⟨i,eq⟩
        exact triangular i j (by omega)
      exact nonzero (vanish hf)

/-- In an echelon family, a row-space element vanishing in columns at or
above k is spanned by the echelon rows strictly below k. -/
theorem echelon_lower (row : ι → V) (head : ι → ℕ) (coeff : ℕ → V →ₗ[K] K)
    (uniqueHead : Function.Injective head) (monic : ∀ i, coeff (head i) (row i) = 1)
    (triangular : ∀ i k, head i < k → coeff k (row i) = 0)
    {f : V} {k bound : ℕ} (hf : f ∈ below (K := K) row head bound)
    (zero : ∀ l, k ≤ l → coeff l f = 0) : f ∈ below (K := K) row head k := by
  induction bound with
  | zero =>
    have eq : f = 0 := by simpa [below] using hf
    exact eq ▸ Submodule.zero_mem _
  | succ l ih =>
    by_cases h : k ≤ l
    · apply ih
      apply drop_column row head l (coeff l) (fun i => triangular i l)
        (fun i eq => eq ▸ monic i) _ hf (zero l h)
      intro i j hi hj
      rw [uniqueHead (hi.trans hj.symm), sub_self]
      exact Submodule.zero_mem _
    · apply (show below (K := K) row head (l+1) ≤ below (K := K) row head k from ?_) hf
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact row_mem_below (K := K) row head (by omega)

/-- The two monic halves at a selected lcm give a standard representation
strictly below that lcm after echelon extraction. It suffices to identify
each lower echelon row with a member of the updated lower row space. -/
theorem processed_difference_of_echelon (row : ι → V) (head : ι → ℕ)
    (coeff : ℕ → V →ₗ[K] K) (uniqueHead : Function.Injective head)
    (monic : ∀ i, coeff (head i) (row i) = 1)
    (triangular : ∀ i k, head i < k → coeff k (row i) = 0)
    {x y : V} {k bound : ℕ} (hx : x ∈ below (K := K) row head bound)
    (hy : y ∈ below (K := K) row head bound) (atHead : coeff k x = coeff k y)
    (above : ∀ l, k < l → coeff l x = 0 ∧ coeff l y = 0)
    (S : Submodule K V) (represented : ∀ i, head i < k → row i ∈ S) : x-y ∈ S := by
  have lowerRows : below (K := K) row head k ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact represented i hi
  apply lowerRows
  apply echelon_lower row head coeff uniqueHead monic triangular
    ((below (K := K) row head bound).sub_mem hx hy)
  intro l hl
  rw [map_sub, sub_eq_zero]
  rcases hl.eq_or_lt with rfl | lt
  · exact atHead
  · exact (above l lt).1.trans (above l lt).2.symm

end Columns

/-- All multiples of the current heads in one Macaulay degree, indexed by
the generator head and the head of its multiple. -/
abbrev MultipleAt (heads : List (Mono r)) (d : ℕ) :=
  {p : Edge r // p.1 ∈ heads ∧ p.1 ≤ p.2 ∧ p.2.deg = d}

/-- Degree completion from the processed edges alone once no pending pair
fits in degree d. The row and column data describe monic homogeneous
multiples. A nonzero leading column in their span has a divisor in heads. -/
theorem degree_complete_of_processed {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {heads : List (Mono r)} {pending : Finset (Edge r)} {donePairs : Set (Edge r)}
    (state : Covers heads (↑pending ∪ donePairs)) (d : ℕ)
    (later : ∀ p ∈ pending, d < (mlcm p.1 p.2).deg)
    (column : Mono r → ℕ)
    (distinct : ∀ {T U : Mono r}, T.deg = d → U.deg = d → column T = column U → T = U)
    (multiple : Mono r → Mono r → V) (coeff : ℕ → V →ₗ[K] K)
    : let row := fun i : MultipleAt heads d => multiple i.val.1 i.val.2
      let head := fun i : MultipleAt heads d => column i.val.2
      ∀ (_monic : ∀ i, coeff (head i) (row i) = 1)
    (_triangular : ∀ i k, head i < k → coeff k (row i) = 0)
    (_resolved : ∀ T : Mono r, T.deg = d → ∀ p ∈ donePairs, mlcm p.1 p.2 ≤ T →
      multiple p.1 T - multiple p.2 T ∈ below (K := K) row head (column T))
    (T : Mono r) (_hT : T.deg = d) (f : V) (_leading : coeff (column T) f ≠ 0)
    (_zero : ∀ k, column T < k → coeff k f = 0)
    (bound : ℕ) (_hf : f ∈ below (K := K) row head bound),
    ∃ u ∈ heads, u ≤ T := by
  intro row head monic triangular resolved T hT f leading zero bound hf
  have differences (i j : MultipleAt heads d) (eq : head i = head j) :
      row i - row j ∈ below (K := K) row head (head i) := by
    have same := distinct i.property.2.2 j.property.2.2 eq
    change multiple i.val.1 i.val.2 - multiple j.val.1 j.val.2 ∈ _
    rw [← same]
    apply all_pair_differences state i.val.2 (fun u => multiple u i.val.2) _
      _ i.property.1 j.property.1 i.property.2.1 (same ▸ j.property.2.1)
    intro p hp cap
    rcases hp with pend | done
    · exact False.elim ((later p pend).not_ge (i.property.2.2 ▸
        (Finset.sum_le_sum (fun i _ => cap i) : (mlcm p.1 p.2).deg ≤ i.val.2.deg)))
    · exact resolved _ i.property.2.2 p done cap
  obtain ⟨i,hi⟩ := leading_column row head coeff monic triangular differences
    _ leading zero bound hf
  exact ⟨i.val.1,i.property.1,distinct i.property.2.2 hT hi ▸ i.property.2.1⟩
end F4Support.DegreeCompletion
