import F4Proofs.Affine.ReturnColumns
import F4Proofs.Staircase.Compression

namespace F4Support.AffineReturns.SparseRow

open Finset Mono Pairs SquareMQ
open scoped Classical

variable {r k : ℕ} {J : Set (Mono r)} {head : Fin k → Mono r}

/-- A degree-complete batch opening, in increasing degree and descending
grevlex within a degree. Only predecessors of stored heads are needed. -/
structure OrderedOpening (J : Set (Mono r)) (head : Fin k → Mono r) : Prop where
  minimal : ∀ a, SquareMQ.Minimal J (head a)
  predecessors : ∀ a g, SquareMQ.Minimal J g →
    (g.deg < (head a).deg ∨ (g.deg = (head a).deg ∧ dlt (head a) g)) →
    ∃ b < a, head b = g

/-- A strict earlier-variable factor in the cofactor would let us move a
later variable of the head to that factor. Some minimal divisor of the
result must already precede the chosen reducer. -/
theorem earliest_cofactor (hJ : SquareStaircase J) (opening : OrderedOpening J head)
    {a : Fin k} {c : Mono r} (dvd : head a ≤ c)
    (first : ∀ b < a, ¬head b ≤ c) {i l : Fin r} (il : i < l)
    (positive : 0 < head a l) : mdiv c (head a) i = 0 := by
  by_contra nonzero
  have spare : head a i < c i := by change c i - head a i ≠ 0 at nonzero; omega
  let w := move (head a) l i
  have wd : w.deg = (head a).deg := deg_move _ (Ne.symm il.ne) positive
  have earlier : dlt (head a) w := by
    apply (dlt_iff_exists_exp wd.symm).2
    refine ⟨l, ?_, ?_⟩
    · simp [w, move]; omega
    · intro j hj
      have jl : j ≠ l := ne_of_gt (show l < j from hj)
      have ji : j ≠ i := ne_of_gt (lt_trans il (show l < j from hj))
      simp [w, move, jl, ji]
  have wc : w ≤ c := by
    intro j
    have hj := dvd j
    by_cases jl : j = l
    · subst j; simpa [w, move] using (Nat.sub_le (head a l) 1).trans (dvd l)
    · by_cases ji : j = i
      · subst j; simpa [w, move, jl] using spare
      · simpa [w, move, jl, ji] using hj
  obtain ⟨g, hg, gw⟩ := exists_minimal_divisor (hJ.2.1 _ (opening.minimal a) w wd earlier)
  have precedes : g.deg < (head a).deg ∨ (g.deg = (head a).deg ∧ dlt (head a) g) := by
    by_cases eq : g = w
    · exact Or.inr (eq ▸ And.intro wd earlier)
    · exact Or.inl ((degree_lt_of_proper_divisor gw eq).trans_eq wd)
  obtain ⟨b, ba, hb⟩ := opening.predecessors a g hg precedes
  exact first b ba (hb ▸ gw.trans wc)

/-- After Schur extraction a row term is either an allowed homogeneous
tail (including the pivot) or a standard term of smaller degree. -/
def RowTerm (J : Set (Mono r)) (g t : Mono r) : Prop :=
  Tail J g t ∨ (t.deg < g.deg ∧ t ∉ J)

private theorem term_prefix (hJ : SquareStaircase J) {g t : Mono r}
    (hg : SquareMQ.Minimal J g) (ht : RowTerm J g t) {j : ℕ} (outside : ¬inLevel j g) :
    prefixDegree t j ≤ cutoff J j := by
  rcases ht with tail | ⟨_, std⟩
  · have std : restrictTo j t ∉ J := by
      by_cases eq : t = g
      · subst t
        intro hin
        have le : restrictTo j g ≤ g := by
          intro i; by_cases h : i.val < j <;> simp [restrictTo, h]
        exact outside (hg.2 _ hin le ▸ restrict_level j g)
      · exact tail_prefix_standard hJ outside tail eq
    simpa only [restrict_prefix le_rfl] using standard_prefix_bound hJ std j
  · exact standard_prefix_bound hJ std j

private theorem term_degree {g t : Mono r} (ht : RowTerm J g t) : t.deg ≤ g.deg := by
  rcases ht with (rfl | ⟨hd, _⟩) | ⟨hd, _⟩
  · rfl
  · exact hd.le
  · exact hd.le

def variableMono (i : Fin r) : Mono r := fun j => if j = i then 1 else 0

/-- The paper numbers variables from one. Here the first j variables have
indices strictly below j, so the extra unit appears exactly when i.val < j. -/
def FitsHalf (J : Set (Mono r)) (i l : Fin r) (c : Mono r) : Prop :=
  ∀ j ≤ l.val, prefixDegree c j ≤ cutoff J j + if i.val < j then 1 else 0

/-- Every column recursively reachable from this particular half-row
obeys its own prefix caps, including after a strict degree drop. -/
theorem halfRow_prefix (hJ : SquareStaircase J) (opening : OrderedOpening J head)
    {tails : Fin k → Set (Mono r)} (rows : ∀ a t, t ∈ tails a → RowTerm J (head a) t)
    {v : Mono r} (hv : SquareMQ.Minimal J v) {i l : Fin r} (lastPos : 0 < v l)
    {terms : Set (Mono r)} (raw : ∀ t ∈ terms, RowTerm J v t) {c : Mono r}
    (present : PreColumn head tails ((variableMono i + ·) '' terms) c) :
    FitsHalf J i l c := by
  induction present with
  | seed h =>
    obtain ⟨t, ht, rfl⟩ := h
    intro j jl
    have outside : ¬inLevel j v := fun inside => (Nat.ne_of_gt lastPos) (inside l jl)
    have bound := term_prefix hJ hv (raw t ht) outside
    have unit : prefixDegree (variableMono i) j = (if i.val < j then 1 else 0) := by
      rw [← restrict_degree]
      by_cases hi : i.val < j
      · have eq : restrictTo j (variableMono i) = variableMono i := by
          funext x; by_cases hx : x = i <;> simp_all [restrictTo, variableMono]
        simp [eq, variableMono, Mono.deg, hi]
      · have eq : restrictTo j (variableMono i) = 0 := by
          funext x; by_cases hx : x = i <;> simp_all [restrictTo, variableMono]
        simp [eq, Mono.deg, hi]
    rw [prefix_add, unit]
    omega
  | @reduce col a t _ dvd first ht ih =>
    intro j jl
    let q := mdiv col (head a)
    have split : q + head a = col := by
      funext x; exact Nat.sub_add_cancel (dvd x)
    change prefixDegree (q + t) j ≤ _
    rw [prefix_add]
    by_cases inside : inLevel j (head a)
    · have old := ih j jl
      rw [← split, prefix_add, prefix_full inside] at old
      have small := term_degree (rows a t ht)
      have le : prefixDegree t j ≤ t.deg := Nat.sub_le _ _
      omega
    · obtain ⟨b, jb, hb⟩ : ∃ b : Fin r, j ≤ b.val ∧ head a b ≠ 0 := by
        by_contra! free
        exact inside free
      have zero : restrictTo j q = 0 := by
        funext x
        by_cases xj : x.val < j
        · simpa [restrictTo, xj, q] using earliest_cofactor hJ opening dvd first
            (show x.val < b.val from lt_of_lt_of_le xj jb) (Nat.pos_of_ne_zero hb)
        · simp [restrictTo, xj]
      have empty : prefixDegree q j = 0 := by rw [← restrict_degree, zero]; simp [Mono.deg]
      have bound := term_prefix hJ (opening.minimal a) (rows a t ht) inside
      change prefixDegree q j + _ ≤ _
      omega

open MvPolynomial DegreeCompletion

variable {K : Type*} [Field K]

private def termsOf (p : Poly K r) : Set (Mono r) :=
  {t | ∃ a ∈ p.support, (a : Mono r) = t}

private theorem multiple_term {q a : Exp r} {f : Poly K r}
    (ha : a ∈ (monomial q 1 * f).support) :
    ∃ t ∈ termsOf f, (q : Mono r) + t = (a : Mono r) := by
  have nz := mem_support_iff.mp ha
  rw [coeff_monomial_mul'] at nz
  split_ifs at nz with le
  · refine ⟨(a-q : Exp r), ⟨_, mem_support_iff.mpr (by simpa using nz), rfl⟩, ?_⟩
    funext j
    exact Nat.add_sub_of_le (le j)
  · exact (nz rfl).elim

/-- Count coefficient updates in a single sparse forward sweep. A nonzero
pivot coefficient charges one update per term of its monic reducer. -/
noncomputable def updates {n : ℕ} (pivot : Fin n → Exp r) (red : Fin n → Poly K r) :
    List (Fin n) → Poly K r → ℕ
  | [], _ => 0
  | a :: rest, p => by
      classical
      exact if coeff (pivot a) p = 0 then updates pivot red rest p
        else (red a).support.card +
          updates pivot red rest (p - coeff (pivot a) p • red a)

private theorem sweep_bound {n : ℕ} (pivot : Fin n → Exp r) (red : Fin n → Poly K r)
    (P : Mono r → Prop) (closed : ∀ a, P (pivot a) → ∀ t ∈ (red a).support, P t)
    (eligible : Fin n → Prop) [DecidablePred eligible] (covers : ∀ a, P (pivot a) → eligible a)
    (order : List (Fin n)) (once : order.Nodup) (p : Poly K r)
    (start : ∀ t ∈ p.support, P t) :
    updates pivot red order p ≤
      ∑ a ∈ order.toFinset.filter eligible, (red a).support.card := by
  classical
  induction order generalizing p with
  | nil => simp [updates]
  | cons a rest ih =>
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp once
    have absent : a ∉ rest.toFinset.filter eligible := by simp [fresh]
    by_cases zero : coeff (pivot a) p = 0
    · rw [updates, if_pos zero]
      apply (ih distinct p start).trans
      apply sum_le_sum_of_subset
      intro b hb
      simp only [List.toFinset_cons, mem_filter, mem_insert] at *
      exact ⟨Or.inr hb.1, hb.2⟩
    · have pa := start _ (mem_support_iff.mpr zero)
      rw [updates, if_neg zero, List.toFinset_cons, filter_insert, if_pos (covers a pa),
        sum_insert absent]
      apply Nat.add_le_add_left
      apply ih distinct
      intro t ht
      by_cases old : t ∈ p.support
      · exact start _ old
      · apply closed a pa
        by_contra missing
        have h₁ := notMem_support_iff.mp old
        have h₂ := notMem_support_iff.mp missing
        exact (mem_support_iff.mp ht) (by simp [coeff_sub, coeff_smul, h₁, h₂])

/-- Explicit per-half bound for actual polynomial updates. The ambient
columns can be shared by all targets. Each target pays only for reducers
whose pivots satisfy its own prefix restrictions. -/
theorem halfRow_updates_le (hJ : SquareStaircase J) (opening : OrderedOpening J head)
    (stored : Fin k → Poly K r) (rows : ∀ a t, t ∈ (stored a).support →
      RowTerm J (head a) t) {v : Mono r} (hv : SquareMQ.Minimal J v) {i l : Fin r}
    (lastPos : 0 < v l) (f : Poly K r) (raw : ∀ t ∈ f.support, RowTerm J v t)
    (cols : Finset (Mono r)) (order : List (Fin (pivotSet cols head).card)) (once : order.Nodup) :
    let piv := pivotLabel cols head
    let red := reducerProducts stored head piv (firstAt cols head)
    updates (exponentColumns piv) red order (X i * f) ≤
      ∑ a ∈ univ.filter (fun a => FitsHalf J i l (piv a)), (red a).support.card := by
  classical
  intro piv red
  let P := PreColumn head (fun a => termsOf (stored a)) ((variableMono i + ·) '' termsOf f)
  have start (t : Exp r) (ht : t ∈ (X i * f).support) : P t := by
    obtain ⟨w, hw, eq⟩ := multiple_term (q := Finsupp.single i 1) ht
    apply PreColumn.seed
    refine ⟨w, hw, ?_⟩
    have unit : variableMono i = ((Finsupp.single i 1 : Exp r) : Mono r) := by
      funext j; simp [variableMono, Finsupp.single_apply, eq_comm]
    exact unit ▸ eq
  have closed (a) (pa : P (exponentColumns piv a)) (t : Exp r) (ht : t ∈ (red a).support) : P t := by
    let q := Finsupp.equivFunOnFinite.symm (mdiv (piv a) (head (firstAt cols head a)))
    obtain ⟨w, hw, eq⟩ := multiple_term (q := q) ht
    have spec := firstAt_spec cols head a
    rw [← eq]
    exact PreColumn.reduce pa spec.1 spec.2 hw
  have covers (a) (pa : P (exponentColumns piv a)) : FitsHalf J i l (piv a) := by
    apply halfRow_prefix hJ opening (tails := fun a => termsOf (stored a))
      (terms := termsOf f) _ hv lastPos _ pa
    · rintro b _ ⟨t, ht, rfl⟩; exact rows b t ht
    · rintro _ ⟨t, ht, rfl⟩; exact raw t ht
  apply (sweep_bound _ red P closed _ covers order once _ start).trans
  exact sum_le_sum_of_subset (filter_subset_filter _ (subset_univ _))

end F4Support.AffineReturns.SparseRow
