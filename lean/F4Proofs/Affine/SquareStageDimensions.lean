import F4Proofs.Affine.SquareReplayOpening
import F4Proofs.Affine.SparsePrefixGeometry

namespace F4Support.AffineReturns.SquareReplay

open Finset Mono Pairs SquareMQ SparseRow MvPolynomial DegreeCompletion
open scoped Classical

variable {r d : ℕ} {J : Set (Mono r)} {heads : List (Mono r)} {edges : Finset (Edge r)}

noncomputable def generators (J : Set (Mono r)) (d : ℕ) :=
  (degSlice r d).filter (SquareMQ.Minimal J)

/-- Reserved columns in a synchronized opening. Use the singleton layer
for learning and all layers through the opening degree for replay. -/
noncomputable def freeLabels (J : Set (Mono r)) (d : ℕ) (layers : Finset ℕ) :=
  (layers.biUnion (standardSlice J)) ∪ generators J d

theorem freeLabels_card (hJ : SquareStaircase J) (d : ℕ) (layers : Finset ℕ) :
    (freeLabels J d layers).card = (∑ b ∈ layers, r.choose b) + (generators J d).card := by
  classical
  have disjoint : Disjoint (layers.biUnion (standardSlice J)) (generators J d) := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hg
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp hb).2 (mem_filter.mp hg).2.1
  rw [freeLabels,card_union_of_disjoint disjoint,card_biUnion]
  · simp_rw [hJ.2.2]
  · intro a _ b _ ne
    refine Finset.disjoint_left.mpr fun v ha hb => ne ?_
    exact (mem_degSlice.mp (mem_filter.mp ha).1).symm.trans (mem_degSlice.mp (mem_filter.mp hb).1)

theorem BatchOpening.dimensions (O : BatchOpening J heads edges d) (hJ : SquareStaircase J)
    (cols envelope : Finset (Mono r)) (layers : Finset ℕ)
    (inside : cols ⊆ envelope) (reserve : freeLabels J d layers ⊆ envelope)
    (fit : ∀ v ∈ cols, v.deg ∈ layers ∧ v.deg ≤ d) :
    let P := pivotSet cols heads.get
    cols.card ≤ envelope.card ∧ P.card ≤ envelope.card - (freeLabels J d layers).card ∧
      (cols \ P).card ≤ (freeLabels J d layers).card := by
  classical
  intro P
  have occupied : P ⊆ envelope \ freeLabels J d layers := by
    intro v hv
    obtain ⟨inCols,i,dvd⟩ := mem_pivotSet.mp hv
    have minHead := O.ordered.minimal i
    refine mem_sdiff.mpr ⟨inside inCols,fun h => ?_⟩
    rcases mem_union.mp h with std | gen
    · obtain ⟨_,_,hb⟩ := mem_biUnion.mp std
      exact (mem_filter.mp hb).2 (hJ.1 _ minHead.1 _ dvd)
    · have eq := (mem_filter.mp gen).2.2 _ minHead.1 dvd
      have low := O.older _ (List.get_mem heads i)
      exact low.ne ((congrArg Mono.deg eq).trans (mem_degSlice.mp (mem_filter.mp gen).1))
  refine ⟨card_le_card inside,by simpa [card_sdiff_of_subset reserve] using card_le_card occupied,
    card_le_card ?_⟩
  intro v hv
  obtain ⟨inCols,free⟩ := mem_sdiff.mp hv
  by_cases hin : v ∈ J
  · obtain ⟨g,mg,dvd⟩ := exists_minimal_divisor hin
    have high : ¬ g.deg < d := by
      intro low
      obtain ⟨i,eq⟩ := List.mem_iff_get.mp (O.completeBelow g mg low)
      exact free (mem_pivotSet.mpr ⟨inCols,i,eq ▸ dvd⟩)
    have same : g = v := by
      by_contra ne
      exact high ((degree_lt_of_proper_divisor dvd ne).trans_le (fit v inCols).2)
    subst g
    exact mem_union_right _ (mem_filter.mpr ⟨mem_degSlice.mpr (by have := (fit v inCols).2; omega),mg⟩)
  · exact mem_union_left _ (mem_biUnion.mpr ⟨v.deg,(fit v inCols).1,
      mem_filter.mpr ⟨mem_degSlice.mpr rfl,hin⟩⟩)

/-- Multiplication by the candidate's variable translates each term.
The allowed standard layers and the head-degree generators bound its length. -/
theorem target_length {K : Type*} [Field K] (hJ : SquareStaircase J)
    {g : Mono r} (hg : SquareMQ.Minimal J g) (f : Poly K r) (i : Fin r)
    (terms : ∀ t ∈ f.support, RowTerm J g t) (degrees : Finset ℕ)
    (allowed : ∀ t ∈ f.support, Mono.deg (t : Mono r) ∈ degrees) :
    (X i * f).support.card ≤ (∑ b ∈ degrees, r.choose b) + (generators J g.deg).card := by
  classical
  let mono := fun t : Exp r => (t : Mono r)
  have inj : Function.Injective mono := fun _ _ eq => Finsupp.ext (congrFun eq)
  have shifted := AddMonoidAlgebra.support_single_mul f (1 : K) (by simp) (Finsupp.single i 1)
  change (X i * f).support = f.support.map _ at shifted
  rw [shifted,card_map,← card_image_of_injective f.support inj,← freeLabels_card hJ]
  apply card_le_card
  rintro v hv
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
  have std (hs : mono t ∉ J) : mono t ∈ freeLabels J g.deg degrees :=
    mem_union_left _ (mem_biUnion.mpr ⟨_,allowed t ht,mem_filter.mpr ⟨mem_degSlice.mpr rfl,hs⟩⟩)
  have gen (eq : Mono.deg (mono t) = g.deg) (minHead : SquareMQ.Minimal J (mono t)) :
      mono t ∈ freeLabels J g.deg degrees :=
    mem_union_right _ (mem_filter.mpr ⟨mem_degSlice.mpr eq,minHead⟩)
  rcases terms t ht with (eq | ⟨eq,_,hs | hm⟩) | ⟨_,hs⟩
  · exact gen (congrArg Mono.deg eq) (by change SquareMQ.Minimal J (t : Mono r); rwa [eq])
  · exact std hs
  · exact gen eq hm
  · exact std hs

variable {n : ℕ} {J : Set (Mono (n+1))}

/-- All exponent vectors admitted by the width recurrence, at the layers
charged by this stage. -/
noncomputable def prefixEnvelope (J : Set (Mono (n+1))) (d : ℕ) (layers : Finset ℕ) :=
  layers.biUnion fun b => (degSlice (n+1) b).filter fun v => ∀ i : Fin (n+1),
    prefixDegree v (i.val+1) ≤ squareCap J d i ∧
    prefixDegree v i.val ≤ squareEntry J d i (prefixDegree v (i.val+1))

theorem path_mem_prefix {κ} (hJ : SquareStaircase J) (est : RowEstimates J κ) (hd : 3 ≤ d)
    {v : Mono (n+1)} (path : AffinePath J d v) {layers} (fit : v.deg ∈ layers) :
    v ∈ prefixEnvelope J d layers :=
  mem_biUnion.mpr ⟨_,fit,mem_filter.mpr ⟨mem_degSlice.mpr rfl,path_caps hJ est hd path⟩⟩

/-- A standard monomial, or a current generator after deleting one
factor, supplies a standard divisor at most one degree below it. This
places every reserved label in the same finite envelope as the matrix. -/
theorem freeLabels_subset_prefix (hJ : SquareStaircase J) (layers : Finset ℕ)
    (top : d ∈ layers) (bounded : ∀ b ∈ layers, b ≤ d) :
    freeLabels J d layers ⊆ prefixEnvelope J d layers := by
  classical
  intro v hv
  have witness : v.deg ∈ layers ∧ ∃ s : Mono (n+1), s ∉ J ∧ s ≤ v ∧
      v.deg ≤ s.deg+1 ∧ ∀ j, prefixDegree v j ≤ prefixDegree s j+1 := by
    rcases mem_union.mp hv with standard | gen
    · obtain ⟨b,layer,hb⟩ := mem_biUnion.mp standard
      obtain ⟨deg,std⟩ := mem_filter.mp hb
      exact ⟨(mem_degSlice.mp deg) ▸ layer,v,std,le_rfl,Nat.le_succ _,fun _ => Nat.le_succ _⟩
    · obtain ⟨deg,mg⟩ := mem_filter.mp gen
      let s := v.trunc (v.deg-1)
      have sd : s.deg = v.deg-1 := by simp [s]
      have pos := ideal_degree_two hJ mg.1
      have below : s ≤ v := trunc_le _ _
      have std : s ∉ J := by intro bad; rw [mg.2 s bad below] at sd; omega
      refine ⟨(mem_degSlice.mp deg) ▸ top,s,std,below,by omega,fun j => ?_⟩
      dsimp only [s]; rw [prefix_trunc]; omega
  obtain ⟨layer,s,std,dvd,near,prefixNear⟩ := witness
  have vd := bounded _ layer
  refine mem_biUnion.mpr ⟨_,layer,mem_filter.mpr ⟨mem_degSlice.mpr rfl,fun i => ?_⟩⟩
  have next := prefix_at_successor v i
  have prev := prefix_mono v (Nat.le_succ i.val)
  have cap := (prefixNear (i.val+1)).trans (Nat.succ_le_succ (standard_prefix_bound hJ std _))
  have small : prefixDegree v (i.val+1) ≤ d := (Nat.sub_le _ _).trans vd
  by_cases last : i.val = n
  · have eq : i = Fin.last n := Fin.ext last
    subst i
    have full := prefix_full (inLevel_top v)
    simp only [squareCap,squareEntry,Fin.val_last,full] at next prev ⊢
    refine ⟨vd,le_min prev ?_⟩
    have le := (standard_last_power hJ std).trans (dvd (Fin.last n))
    have power' : 2*v.deg ≤ n+1+2+v (Fin.last n) := by omega
    have step : v.deg = prefixDegree v n + v (Fin.last n) := next
    change prefixDegree v n ≤ seedWeight (n+1) d - (if v.deg < d then 1 else 0) - v.deg
    unfold seedWeight
    split_ifs <;> omega
  · refine ⟨by simpa only [squareCap,if_neg last] using le_min small (cap.trans (Nat.le_succ _)),?_⟩
    rw [squareEntry,if_neg last,interiorEntry]
    split
    · exact prev
    · rename_i high
      let t := prefixDegree v (i.val+1)
      let a := t-2
      have pos : cutoff J i.val+2 < t := Nat.lt_of_not_ge (fun h => high (Or.inr h))
      have mirror : thresholdAt J i a + mirrorIndex J i a = a := Nat.sub_add_cancel
        (Nat.find_min' (show ∃ p, (prefixSlice J (i.val+1) a).card ≤ (prefixSlice J (i.val+1) p).card
          from ⟨a,le_rfl⟩) le_rfl)
      have bound : thresholdAt J i a ≤ v i := (threshold_of_standard_prefix hJ i
        (standard_restrict hJ std _) (a := a) (by have := prefixNear (i.val+1); dsimp [a,t]; omega)).trans (dvd i)
      apply le_min prev
      change prefixDegree v i.val ≤ mirrorIndex J i a + 2 + _
      change t = prefixDegree v i.val + v i at next
      have eq : a+2 = t := by dsimp [a]; omega
      omega

/-- Number of allowed extensions at a fixed prefix height, starting with
the single empty prefix at height zero. -/
def prefixWidthAt (entry : Fin r → ℕ → ℕ) (cap : Fin r → ℕ) : ℕ → ℕ → ℕ
  | 0, t => if t = 0 then 1 else 0
  | j+1, t => if h : j < r then
      let i : Fin r := ⟨j,h⟩
      if t ≤ cap i then ∑ a ∈ range (entry i t+1), prefixWidthAt entry cap j a else 0
    else 0

private noncomputable def prefixes (entry : Fin r → ℕ → ℕ) (cap : Fin r → ℕ) :
    ℕ → ℕ → Finset (Mono r)
  | 0,t => if t = 0 then {0} else ∅
  | j+1,t => if h : j < r then
      let i : Fin r := ⟨j,h⟩
      if t ≤ cap i then (range (entry i t+1)).biUnion fun a =>
        (prefixes entry cap j a).image fun v => Function.update v i (t-a)
      else ∅
    else ∅

private theorem prefixes_card (entry : Fin r → ℕ → ℕ) (cap : Fin r → ℕ) (j t : ℕ) :
    (prefixes entry cap j t).card ≤ prefixWidthAt entry cap j t := by
  induction j generalizing t with
  | zero => by_cases eq : t = 0 <;> simp [prefixes,prefixWidthAt,eq]
  | succ j ih =>
    rw [prefixes,prefixWidthAt]
    split
    · dsimp only
      split
      · exact card_biUnion_le.trans (sum_le_sum fun a _ => card_image_le.trans (ih a))
      · simp
    · simp

private theorem prefix_mem {entry : Fin r → ℕ → ℕ} {cap : Fin r → ℕ} (v : Mono r)
    (fits : ∀ i : Fin r, prefixDegree v (i.val+1) ≤ cap i ∧
      prefixDegree v i.val ≤ entry i (prefixDegree v (i.val+1))) (j : ℕ) (hj : j ≤ r) :
    restrictTo j v ∈ prefixes entry cap j (prefixDegree v j) := by
  induction j with
  | zero =>
    have eq : restrictTo 0 v = 0 := by ext i; simp [restrictTo]
    have deg := restrict_degree 0 v
    rw [eq] at deg ⊢
    simp [prefixes,← deg,Mono.deg]
  | succ j ih =>
    let i : Fin r := ⟨j,by omega⟩
    rw [prefixes,dif_pos i.isLt,if_pos (fits i).1]
    refine mem_biUnion.mpr ⟨prefixDegree v j,mem_range.mpr (Nat.lt_succ_of_le (fits i).2),
      mem_image.mpr ⟨_,ih (by omega),?_⟩⟩
    funext x
    by_cases eq : x = i
    · subst x
      have step : prefixDegree v (j+1) = prefixDegree v j + v i := prefix_at_successor v i
      simp [restrictTo,i,step]
    · have ne : x.val ≠ j := fun h => eq (Fin.ext h)
      have iff : x.val < j+1 ↔ x.val < j := by omega
      change Function.update (restrictTo j v) i _ x = restrictTo (j+1) v x
      rw [Function.update_of_ne eq]
      simp [restrictTo,iff]

noncomputable def prefixWidth (J : Set (Mono (n+1))) (d : ℕ) (layers : Finset ℕ) :=
  ∑ b ∈ layers, prefixWidthAt (squareEntry J d) (squareCap J d) (n+1) b

theorem prefixEnvelope_card_le (J : Set (Mono (n+1))) (d : ℕ) (layers : Finset ℕ) :
    (prefixEnvelope J d layers).card ≤ prefixWidth J d layers := by
  classical
  apply card_biUnion_le.trans (sum_le_sum ?_)
  intro b _
  apply (card_le_card ?_).trans (prefixes_card (squareEntry J d) (squareCap J d) (n+1) b)
  intro v hv
  obtain ⟨deg,fits⟩ := mem_filter.mp hv
  have full : restrictTo (n+1) v = v := by ext i; simp [restrictTo,i.isLt]
  have h := prefix_mem v fits (n+1) le_rfl
  rwa [full,prefix_full (inLevel_top v),mem_degSlice.mp deg] at h

end F4Support.AffineReturns.SquareReplay
