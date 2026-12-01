import F4Proofs.Affine.SparsePrefixSum

namespace F4Support.AffineReturns.SparseRow

open Finset Mono SquareMQ MvPolynomial DegreeCompletion Pairs
open scoped Classical

variable {r k d : ℕ} {J : Set (Mono r)} {K : Type*} [Field K]

noncomputable def classCharge (J : Set (Mono r)) (degrees : ℕ → Finset ℕ) (j : Fin r) (e a : ℕ) :=
  let H := fun b => (prefixSlice J (j.val+1) b).card
  let n := min (H (e-1)) (H (min a (cutoff J j))) - H e
  let base := (∑ b ∈ degrees e, r.choose b) + ∑ i ∈ univ.filter (j < ·),
    ((prefixSlice J (i.val+1) (e-1)).card - (prefixSlice J (i.val+1) e).card)
  n * base + n * (n+1) / 2

/-- Heads first introduced at this variable and height. Each old degree is
charged separately, with the rank interval belonging to that degree. -/
private noncomputable def bornHeads (head : Fin k → Mono r) (d : ℕ) (i : Fin r) (t a : ℕ) :=
  (univ.image head).filter fun g => inLevel (i.val+1) g ∧ 0 < g i ∧ g.deg < d ∧
    g.deg ≤ t ∧ prefixDegree g i.val ≤ a

noncomputable def enteringCharge (J : Set (Mono r)) (degrees : ℕ → Finset ℕ) (d : ℕ) (entry : Fin r → ℕ → ℕ)
    (i : Fin r) (t : ℕ) := ∑ e ∈ range (min d (t+1)), classCharge J degrees i e (entry i t)

private theorem born_mass {head : Fin k → Mono r} (hJ : SquareStaircase J)
    (opening : OrderedOpening J head) (stored : Mono r → Poly K r)
    (rows : ∀ i u, u ∈ (stored (head i)).support → RowTerm J (head i) u)
    (degrees : ℕ → Finset ℕ) (allowed : ∀ i u, u ∈ (stored (head i)).support →
      Mono.deg (u : Mono r) ∈ degrees (head i).deg)
    (entry : Fin r → ℕ → ℕ) (i : Fin r) (t : ℕ) :
    ∑ g ∈ bornHeads head d i t (entry i t), (stored g).support.card ≤ enteringCharge J degrees d entry i t := by
  let B := bornHeads head d i t (entry i t)
  have info (g) (hg : g ∈ B) := mem_filter.mp hg
  have belongs : ∀ g ∈ B, g.deg ∈ range (min d (t+1)) := by
    intro g hg
    have h := (info g hg).2
    exact mem_range.mpr (lt_min h.2.2.1 (Nat.lt_succ_of_le h.2.2.2.1))
  rw [← sum_fiberwise_of_maps_to belongs]
  apply sum_le_sum
  intro e he
  let C := B.filter (fun g => g.deg = e)
  have valid (g) (hg : g ∈ C) : SquareMQ.Minimal J g ∧ g.deg = e ∧ inLevel (i.val+1) g ∧
      0 < g i ∧ prefixDegree g i.val ≤ entry i t := by
    obtain ⟨hb, deg⟩ := mem_filter.mp hg
    obtain ⟨a, _, rfl⟩ := mem_image.mp (info g hb).1
    exact ⟨opening.minimal a, deg, (info _ hb).2.1, (info _ hb).2.2.1, (info _ hb).2.2.2.2.2⟩
  have support (g) (hg : g ∈ C) : ∀ u ∈ (stored g).support, RowTerm J g u := by
    obtain ⟨a, _, rfl⟩ := mem_image.mp (info g (mem_filter.mp hg).1).1
    exact rows a
  have fits (g) (hg : g ∈ C) : ∀ u ∈ (stored g).support, Mono.deg (u : Mono r) ∈ degrees e := by
    rw [← (valid g hg).2.1]
    obtain ⟨a, _, rfl⟩ := mem_image.mp (info g (mem_filter.mp hg).1).1
    exact allowed a
  simpa only [monomial_zero', C_1, one_mul, C, classCharge] using
    class_reducer_mass_at hJ i e (entry i t) C stored (fun _ => 0) valid support (degrees e) fits

private theorem weighted_subset_list {α β : Type*} [DecidableEq β] (s : Finset α) (xs : List β)
    (f : α → β) (weight : β → ℕ) (inj : Function.Injective f) (inside : ∀ x ∈ s, f x ∈ xs) :
    ∑ x ∈ s, weight (f x) ≤ (xs.map weight).sum := by
  classical
  have sub : s.image f ⊆ xs.toFinset := by
    rintro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact List.mem_toFinset.mpr (inside x hx)
  rw [← sum_image (f := weight) (g := f) (fun _ _ _ _ => @inj _ _)]
  apply (sum_le_sum_of_subset sub).trans
  clear inside sub
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases hx : x ∈ xs.toFinset
    · rw [insert_eq_of_mem hx]; omega
    · rw [sum_insert hx]; exact Nat.add_le_add_left ih _

/-- Sum the actual earliest-divisor reducer lengths over chosen pivot columns
and degree layers. The two cap hypotheses state the required column geometry.
The recurrence derives the multiplicities and class weights from the staircase. -/
theorem reducer_prefix_bound {head : Fin k → Mono r} (hJ : SquareStaircase J)
    (opening : OrderedOpening J head) (stored : Mono r → Poly K r)
    (rows : ∀ i u, u ∈ (stored (head i)).support → RowTerm J (head i) u)
    (degrees : ℕ → Finset ℕ) (allowed : ∀ i u, u ∈ (stored (head i)).support →
      Mono.deg (u : Mono r) ∈ degrees (head i).deg)
    (last : Fin k → Fin r) (level : ∀ i, inLevel ((last i).val+1) (head i))
    (pos : ∀ i, 0 < head i (last i)) (older : ∀ i, (head i).deg < d)
    (cols : Finset (Mono r)) (pick : Finset (Fin (pivotSet cols head).card)) (layers : Finset ℕ)
    (entry : Fin r → ℕ → ℕ) (cap : Fin r → ℕ)
    (layer : ∀ a ∈ pick, (pivotLabel cols head a).deg ∈ layers)
    (fits : ∀ a ∈ pick, ∀ i : Fin r, prefixDegree (pivotLabel cols head a) (i.val+1) ≤ cap i)
    (steps : ∀ a ∈ pick, ∀ i : Fin r, prefixDegree (pivotLabel cols head a) i.val ≤
      entry i (prefixDegree (pivotLabel cols head a) (i.val+1))) :
    let red := reducerProducts (stored ∘ head) head (pivotLabel cols head) (firstAt cols head)
    ∑ a ∈ pick, (red a).support.card ≤ ∑ b ∈ layers, prefixMass entry cap (enteringCharge J degrees d entry) r b := by
  classical
  intro red
  let col := pivotLabel cols head
  let first := firstAt cols head
  let birth := fun i t => bornHeads head d i t (entry i t)
  let key := fun a => (head (first a), col a)
  let weight := fun p : Mono r × Mono r => (stored p.1).support.card
  have inj : Function.Injective key := by
    intro a b eq
    apply (pivotSet cols head).equivFin.symm.injective
    exact Subtype.ext (congrArg Prod.snd eq)
  have card (a) : (red a).support.card = weight (key a) := by
    let q := Finsupp.equivFunOnFinite.symm (mdiv (col a) (head (first a)))
    have shifted := AddMonoidAlgebra.support_single_mul (stored (head (first a))) (1 : K) (by simp) q
    change (monomial q (1 : K) * stored (head (first a))).support = _ at shifted
    change (monomial q (1 : K) * stored (head (first a))).support.card = _
    rw [shifted, card_map]
    rfl
  simp_rw [card]
  rw [← sum_fiberwise_of_maps_to layer]
  apply sum_le_sum
  intro b hb
  apply (weighted_subset_list _ (prefixProducts entry cap birth r b) key weight inj ?_).trans
    (prefix_mass_bound entry cap birth _ _ (born_mass hJ opening stored rows degrees allowed entry) r b)
  intro a ha
  obtain ⟨picked, degree⟩ := mem_filter.mp ha
  let i := first a
  let l := last i
  have spec := firstAt_spec cols head a
  have early : restrictTo l.val (head i) = restrictTo l.val (col a) := by
    funext x
    by_cases xl : x.val < l.val
    · have z := earliest_cofactor hJ opening spec.1 spec.2 (show x < l from xl) (pos i)
      have le := spec.1 x
      change col a x - head i x = 0 at z
      simp only [restrictTo, if_pos xl]
      exact Nat.le_antisymm le (Nat.sub_eq_zero_iff_le.mp z)
    · simp [restrictTo, xl]
  have prefixEq : prefixDegree (head i) l.val = prefixDegree (col a) l.val := by
    simpa only [restrict_degree] using congrArg Mono.deg early
  have headLe : (head i).deg ≤ prefixDegree (col a) (l.val+1) := by
    rw [← prefix_full (level i), prefix_at_successor, prefix_at_successor, prefixEq]
    exact Nat.add_le_add_left (spec.1 l) _
  have born : head i ∈ birth l (prefixDegree (col a) (l.val+1)) := mem_filter.mpr
    ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩, level i, pos i, older i, headLe, prefixEq ▸ steps a picked l⟩
  exact degree ▸ prefix_product_mem entry cap birth _ _ l early born
    (fun j _ => fits a picked j) (fun j _ => steps a picked j)

/-- The actual number of sparse coefficient updates in a half-row sweep,
using the sharper caps before the largest variable of the source head. Take
degrees e = {e} for homogeneous storage, or {0,...,e} for affine storage. -/
theorem halfRow_prefix_cost {head : Fin k → Mono r} (hJ : SquareStaircase J)
    (opening : OrderedOpening J head) (stored : Mono r → Poly K r)
    (rows : ∀ i u, u ∈ (stored (head i)).support → RowTerm J (head i) u)
    (degrees : ℕ → Finset ℕ) (allowed : ∀ i u, u ∈ (stored (head i)).support →
      Mono.deg (u : Mono r) ∈ degrees (head i).deg)
    (last : Fin k → Fin r) (level : ∀ i, inLevel ((last i).val+1) (head i))
    (pos : ∀ i, 0 < head i (last i)) (older : ∀ i, (head i).deg < d)
    (cols : Finset (Mono r)) (layers : Finset ℕ) (entry : Fin r → ℕ → ℕ) (cap : Fin r → ℕ)
    (layer : ∀ c ∈ cols, c.deg ∈ layers)
    (fits : ∀ c ∈ cols, ∀ j : Fin r, prefixDegree c (j.val+1) ≤ cap j)
    (steps : ∀ c ∈ cols, ∀ j : Fin r, prefixDegree c j.val ≤ entry j (prefixDegree c (j.val+1)))
    {v : Mono r} (hv : SquareMQ.Minimal J v) (i l : Fin r) (lastPos : 0 < v l)
    (f : Poly K r) (raw : ∀ t ∈ f.support, RowTerm J v t)
    (order : List (Fin (pivotSet cols head).card)) (once : order.Nodup) :
    let piv := pivotLabel cols head
    let red := reducerProducts (stored ∘ head) head piv (firstAt cols head)
    let rowCap := fun j : Fin r => if j.val+1 ≤ l.val then
      min (cap j) (cutoff J (j.val+1) + if i.val < j.val+1 then 1 else 0) else cap j
    updates (exponentColumns piv) red order (X i * f) ≤
      ∑ b ∈ layers, prefixMass entry rowCap (enteringCharge J degrees d entry) r b := by
  classical
  intro piv red rowCap
  let picked := univ.filter (fun a => FitsHalf J i l (piv a))
  have mem (a) : piv a ∈ cols := (mem_pivotSet.mp ((pivotSet cols head).equivFin.symm a).property).1
  apply (halfRow_updates_le hJ opening (stored ∘ head) rows hv lastPos f raw cols order once).trans
  apply reducer_prefix_bound hJ opening stored rows degrees allowed last level pos older cols picked layers
    entry rowCap (fun a _ => layer _ (mem a)) _ (fun a _ => steps _ (mem a))
  intro a ha j
  dsimp only [rowCap]
  by_cases before : j.val+1 ≤ l.val
  · rw [if_pos before]
    exact le_min (fits _ (mem a) j) ((mem_filter.mp ha).2 _ before)
  · rw [if_neg before]; exact fits _ (mem a) j

end F4Support.AffineReturns.SparseRow
