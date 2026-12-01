import F4Proofs.Affine.SquareReplayOpening
import F4Proofs.Affine.SquareReplayCost
import F4Proofs.Affine.SquareMatrixPrice

namespace F4Support.AffineReturns.SquareReplay

open Finset Mono Pairs SquareMQ MvPolynomial DegreeCompletion SparseRow
open scoped Classical

variable {r d : ℕ} {J : Set (Mono r)} {heads : List (Mono r)} {edges : Finset (Edge r)}

/-- At fixed degree, each multiplier below l has one budget entry for each
possible head of largest variable l. The third coordinate preserves ties. -/
noncomputable def classCount (J : Set (Mono r)) (d : ℕ) (l : Fin r) :=
  (prefixSlice J (l.val+1) (d-1-1)).card - (prefixSlice J (l.val+1) (d-1)).card

abbrev Slot (r : ℕ) := Σ _ : Fin r, Fin r × ℕ

noncomputable def candidateSlots (J : Set (Mono r)) (d : ℕ) : Finset (Slot r) :=
  univ.sigma fun l => (Iio l).product (range (classCount J d l))

theorem candidateSlots_card (J : Set (Mono r)) (d : ℕ) :
    (candidateSlots J d).card = ∑ l : Fin r, l.val * classCount J d l := by
  simp [candidateSlots,card_sigma,Fin.card_Iio]

private noncomputable def headClass (J : Set (Mono r)) (d : ℕ) (l : Fin r) :=
  (degSlice r (d-1)).filter (fun v => SquareMQ.Minimal J v ∧ inLevel (l.val+1) v ∧ 0 < v l)

private theorem headClass_card (hJ : SquareStaircase J) (d : ℕ) (l : Fin r) :
    (headClass J d l).card ≤ classCount J d l := by
  have bound := head_mass_bound hJ l (d-1) (d-1) 0 (headClass J d l) (by
    intro v hv
    obtain ⟨deg,minimal,level,pos⟩ := mem_filter.mp hv
    have eq := mem_degSlice.mp deg
    exact ⟨minimal,eq,level,pos,eq ▸ Nat.sub_le _ _⟩)
  exact bound.1.trans (Nat.sub_le_sub_right (min_le_left _ _) _)

variable (O : BatchOpening J heads edges d)

noncomputable def multiplier (p : ↥edges) : Fin r := (O.classify p p.property).2.choose
noncomputable def largest (p : ↥edges) : Fin r := (O.classify p p.property).2.choose_spec.choose

theorem half_spec (p : ↥edges) :
    multiplier O p < largest O p ∧ 0 < p.val.2 (largest O p) ∧
    inLevel ((largest O p).val+1) p.val.2 ∧
    mlcm p.val.1 p.val.2 = AffineReturns.timesVar p.val.2 (multiplier O p) :=
  (O.classify p p.property).2.choose_spec.choose_spec

private theorem head_mem_class (p : ↥edges) : p.val.2 ∈ headClass J d (largest O p) := by
  obtain ⟨a,ha⟩ := List.mem_iff_get.mp (O.right_mem _ p.property)
  have deg := (O.classify _ p.property).1
  exact mem_filter.mpr ⟨mem_degSlice.mpr (by omega),ha ▸ O.ordered.minimal a,
    (half_spec O p).2.2.1,(half_spec O p).2.1⟩

noncomputable def candidateSlot (p : ↥edges) : Slot r :=
  ⟨largest O p, multiplier O p, ((headClass J d _).equivFin ⟨p.val.2,head_mem_class O p⟩).val⟩

theorem candidateSlot_mem (hJ : SquareStaircase J) (p : ↥edges) :
    candidateSlot O p ∈ candidateSlots J d :=
  mem_sigma.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_Iio.mpr (half_spec O p).1,
    mem_range.mpr (lt_of_lt_of_le (Fin.isLt _) (headClass_card hJ d _))⟩⟩

theorem candidateSlot_injective : Function.Injective (candidateSlot O) := by
  intro p q eq
  have l : largest O p = largest O q := congrArg Sigma.fst eq
  have i : multiplier O p = multiplier O q := congrArg (fun s => s.2.1) eq
  have index := congrArg (fun s => s.2.2) eq
  change ((headClass J d (largest O p)).equivFin _).val =
    ((headClass J d (largest O q)).equivFin _).val at index
  have decode {a b : Fin r} (leq : a = b) {v w : Mono r}
      (hv : v ∈ headClass J d a) (hw : w ∈ headClass J d b)
      (idx : ((headClass J d a).equivFin ⟨v,hv⟩).val =
        ((headClass J d b).equivFin ⟨w,hw⟩).val) : v = w := by
    subst b
    exact congrArg Subtype.val ((headClass J d a).equivFin.injective (Fin.ext idx))
  have same := decode l (head_mem_class O p) (head_mem_class O q) index
  exact Subtype.ext (O.unique _ p.property _ q.property same (by
    rw [(half_spec O p).2.2.2,(half_spec O q).2.2.2,same,i]))


/-- Sum the largest k slot weights, retaining separate copies of equal weights. -/
noncomputable def topUpdates (J : Set (Mono r)) (d k : ℕ) (weight : Fin r → Fin r → ℕ) :=
  ((((candidateSlots J d).toList.map (fun s => weight s.2.1 s.1)).mergeSort (· ≥ ·)).take k).sum

theorem batch_updates_le (hJ : SquareStaircase J) (rows : List ↥edges) (once : rows.Nodup)
    (work : ↥edges → ℕ) (weight : Fin r → Fin r → ℕ)
    (bound : ∀ p ∈ rows, work p ≤ weight (multiplier O p) (largest O p)) :
    (rows.map work).sum ≤ topUpdates J d rows.length weight := by
  let codes := rows.map (candidateSlot O)
  have sub := (once.map (candidateSlot_injective O)).subperm (l₂ := (candidateSlots J d).toList)
    (by intro s hs; obtain ⟨p,_,rfl⟩ := List.mem_map.mp hs
        exact Finset.mem_toList.mpr (candidateSlot_mem O hJ p))
  obtain ⟨ys,perm,chosen⟩ := sub
  let price := fun s : Slot r => weight s.2.1 s.1
  have pointwise (xs : List ↥edges) (h : ∀ p ∈ xs, work p ≤ price (candidateSlot O p)) :
      (xs.map work).sum ≤ (xs.map (price ∘ candidateSlot O)).sum := by
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      exact Nat.add_le_add (h p List.mem_cons_self) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))
  have first : (rows.map work).sum ≤ (codes.map price).sum := by
    simpa only [codes,List.map_map] using pointwise rows bound
  have len : ys.length = rows.length := perm.length_eq.trans (List.length_map ..)
  apply first.trans
  rw [← (perm.map price).sum_eq]
  simpa [topUpdates,price,len] using retained_cost _ ys chosen price price (fun _ _ => le_rfl)

include O in
theorem batch_size_le (hJ : SquareStaircase J) (rows : List ↥edges) (once : rows.Nodup) :
    rows.length ≤ (candidateSlots J d).card := by
  have nd := once.map (candidateSlot_injective O)
  rw [← List.length_map (as := rows) (candidateSlot O), ← List.toFinset_card_of_nodup nd]
  apply card_le_card
  intro s hs
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
  exact candidateSlot_mem O hJ p

variable {n : ℕ} {K : Type*} [Field K]

/-- Instantiate the prefix recurrence with the stored degrees of this stage.
Learning uses only the top degree, while replay includes the lower layers. -/
noncomputable def openingMass (J : Set (Mono (n+1))) (d : ℕ) (degrees : ℕ → Finset ℕ)
    (layers : Finset ℕ) (cap : Fin (n+1) → ℕ) :=
  ∑ b ∈ layers, prefixMass (squareEntry J d) cap
    (enteringCharge J degrees d (squareEntry J d)) (n+1) b

noncomputable def halfWeight (J : Set (Mono (n+1))) (d : ℕ) (degrees : ℕ → Finset ℕ)
    (layers : Finset ℕ) (i l : Fin (n+1)) :=
  let cap := squareCap J d
  min (openingMass J d degrees layers cap) (openingMass J d degrees layers (fun j =>
    if j.val+1 ≤ l.val then min (cap j) (cutoff J (j.val+1) + if i.val < j.val+1 then 1 else 0)
    else cap j))

/-- Measured reducer entries and sparse updates in a sweep over the selected
degree. Both stages may use any duplicate-free pivot order, including a
pruned order on replay. -/
theorem selected_sparse_budget {J : Set (Mono (n+1))} {heads : List (Mono (n+1))} {edges}
    (O : BatchOpening J heads edges d) (hJ : SquareStaircase J)
    {κ} (est : RowEstimates J κ) (hd : 3 ≤ d)
    (stored : Mono (n+1) → Poly K (n+1))
    (terms : ∀ g ∈ heads, ∀ t ∈ (stored g).support, RowTerm J g t)
    (degrees : ℕ → Finset ℕ) (allowed : ∀ g ∈ heads, ∀ t ∈ (stored g).support,
      Mono.deg (t : Mono (n+1)) ∈ degrees g.deg)
    (cols : Finset (Mono (n+1))) (paths : ∀ c ∈ cols, AffinePath J d c)
    (layers : Finset ℕ) (layer : ∀ c ∈ cols, c.deg ∈ layers)
    (rows : List ↥edges) (unique : rows.Nodup)
    (order : List (Fin (pivotSet cols heads.get).card)) (once : order.Nodup) :
    let piv := pivotLabel cols heads.get
    let red := reducerProducts (stored ∘ heads.get) heads.get piv (firstAt cols heads.get)
    let work := fun p : ↥edges => updates (exponentColumns piv) red order
      (X (multiplier O p) * stored p.val.2)
    (∑ a, (red a).support.card) ≤ openingMass J d degrees layers (squareCap J d) ∧
    (rows.map work).sum ≤ topUpdates J d rows.length (halfWeight J d degrees layers) := by
  classical
  intro piv red work
  have lastExists (a : Fin heads.length) : ∃ l : Fin (n+1),
      inLevel (l.val+1) (heads.get a) ∧ 0 < heads.get a l := by
    let supp := univ.filter fun j => 0 < heads.get a j
    have deg := (Nat.le_succ 1).trans (ideal_degree_two hJ (O.ordered.minimal a).1)
    obtain ⟨j,pos⟩ := exists_pos_of_deg deg
    have ne : supp.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,pos⟩⟩
    refine ⟨supp.max' ne,?_,(mem_filter.mp (supp.max'_mem ne)).2⟩
    intro t high
    by_contra hz
    have le := supp.le_max' t (mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero hz⟩)
    omega
  choose last level pos using lastExists
  have minimal (g) (hg : g ∈ heads) : SquareMQ.Minimal J g := by
    obtain ⟨a,rfl⟩ := List.mem_iff_get.mp hg
    exact O.ordered.minimal a
  have mem (a) : piv a ∈ cols := (mem_pivotSet.mp
    ((pivotSet cols heads.get).equivFin.symm a).property).1
  constructor
  · exact reducer_prefix_bound hJ O.ordered stored (fun i => terms _ (List.get_mem ..)) degrees
      (fun i => allowed _ (List.get_mem ..)) last level pos (fun i => O.older _ (List.get_mem ..))
      cols univ layers _ _ (fun a _ => layer _ (mem a))
      (fun a _ j => (path_caps hJ est hd (paths _ (mem a)) j).1)
      (fun a _ j => (path_caps hJ est hd (paths _ (mem a)) j).2)
  · apply batch_updates_le O hJ rows unique work
    intro p _
    have hr := O.right_mem _ p.property
    exact square_half_cost hJ est hd O.ordered stored (fun i => terms _ (List.get_mem ..))
      degrees (fun i => allowed _ (List.get_mem ..)) last level pos
      (fun i => O.older _ (List.get_mem ..)) cols paths layers layer (minimal _ hr)
      _ _ (half_spec O p).2.1 _ (terms _ hr) order once

end F4Support.AffineReturns.SquareReplay
