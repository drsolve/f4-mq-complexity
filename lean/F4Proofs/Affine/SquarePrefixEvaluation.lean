import F4Proofs.Affine.SquarePriceHilbert
import F4Proofs.Affine.SquareGroupedWeights

namespace F4Support.AffineReturns.SquareReplay.PriceEval

open Finset Mono SquareMQ SparseRow

/-- Returning a record keeps the stored row shared across subsequent lookups. -/
structure Memo (α : Type*) where
  cells : Array α
  fallback : ℕ → α

def Memo.get {α} (m : Memo α) (i : ℕ) := if hi : i < m.cells.size then m.cells[i] else m.fallback i

/-- Materialize the indicated interval once, retaining the function outside it. -/
@[noinline] def materialize {α : Type*} (size : ℕ) (f : ℕ → α) : Memo α :=
  ⟨Array.ofFn (fun i : Fin size => f i.val),f⟩

@[macro_inline] def tabulate {α : Type*} (size : ℕ) (f : ℕ → α) := (materialize size f).get

@[simp] theorem tabulate_eq {α : Type*} (size : ℕ) (f : ℕ → α) : tabulate size f = f := by
  funext i
  simp [tabulate,materialize,Memo.get]

private theorem get_materialize {α : Type*} (size : ℕ) (f : ℕ → α) : (materialize size f).get = f :=
  tabulate_eq size f

/-- Keep the evaluated table outside the loops that consume it. -/
@[noinline] def withValue {α β : Type*} (v : α) (f : α → β) := f v

def grid {α : Type*} (rows cols : ℕ) (f : ℕ → ℕ → α) :=
  materialize rows fun j => materialize cols (f j)

def lookup {α : Type*} (g : Memo (Memo α)) (j t : ℕ) := ((g.get j).get t)

@[simp] theorem lookup_grid {α : Type*} (rows cols) (f : ℕ → ℕ → α) :
    lookup (grid rows cols f) = f := by funext j t; simp [lookup,grid,get_materialize]

private theorem range_sum (f : ℕ → ℕ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ a ∈ range k, f a := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ,sum_range_succ,ih]

/-- Entry k is the sum over heights strictly below k. -/
@[noinline] def cumulative (size : ℕ) (f : ℕ → ℕ) : Memo ℕ :=
  let xs := (List.range size).map f
  let a := (xs.scanl (·+·) 0).toArray
  ⟨a,fun k => ((List.range k).map f).sum⟩

theorem cumulative_eq (size : ℕ) (f : ℕ → ℕ) (k : ℕ) : (cumulative size f).get k = ∑ a ∈ range k, f a := by
  dsimp only [cumulative,Memo.get]
  split_ifs with valid
  · have hk : k ≤ size := by simpa using valid
    simp only [List.getElem_toArray,List.getElem_scanl,← List.map_take,List.take_range,min_eq_left hk]
    rw [← range_sum]
    exact (List.sum_eq_foldl ..).symm
  · exact range_sum f k

/-- Width and reducer mass share the same transition. Their initial row
and the contribution from newly admitted heads differ. -/
def table {r : ℕ} (d : ℕ) (entry : Fin r → ℕ → ℕ) (cap : Fin r → ℕ)
    (birth : Fin r → ℕ → ℕ) (base : ℕ → ℕ) : ℕ → Memo ℕ
  | 0 => ⟨#[],base⟩
  | j+1 =>
    if hj : j < r then
      let i : Fin r := ⟨j,hj⟩
      withValue (cumulative (d+1) (table d entry cap birth base j).get) fun sums =>
      materialize (d+1) fun t => if t ≤ cap i then sums.get (entry i t+1) + birth i t else 0
    else ⟨#[],fun _ => 0⟩

theorem table_mass {r : ℕ} (d) (entry : Fin r → ℕ → ℕ) (cap birth) (j t) :
    (table d entry cap birth (fun _ => 0) j).get t = prefixMass entry cap birth j t := by
  induction j generalizing t with
  | zero => simp [table,Memo.get,prefixMass]
  | succ j ih =>
    by_cases hj : j < r
    · simp [table,prefixMass,hj,withValue,get_materialize,cumulative_eq,ih]
    · simp [table,prefixMass,hj,Memo.get]

theorem table_width {r : ℕ} (d) (entry : Fin r → ℕ → ℕ) (cap) (j t) :
    (table d entry cap (fun _ _ => 0) (fun t => if t = 0 then 1 else 0) j).get t = prefixWidthAt entry cap j t := by
  induction j generalizing t with
  | zero => simp [table,Memo.get,prefixWidthAt]
  | succ j ih =>
    by_cases hj : j < r
    · simp [table,prefixWidthAt,hj,withValue,get_materialize,cumulative_eq,ih]
    · simp [table,prefixWidthAt,hj,Memo.get]

/-- All quantities taken from a staircase in the cost formulas have an
integer description in terms of these prefix Hilbert rows. -/
structure Profile where
  H : ℕ → ℕ → ℕ
  D : ℕ → ℕ
  P : ℕ → ℕ → ℕ

def profile (r d : ℕ) : Profile :=
  withValue (grid (r+1) (d+1) (height r)) fun hs =>
  withValue (grid r (d+1) (fun j e =>
    (List.range (e+1)).findIdx (fun t => lookup hs (j+1) e ≤ lookup hs (j+1) t))) fun ps =>
  ⟨lookup hs, tabulate r (lastDegree r),lookup ps⟩

@[simp] theorem profile_H (r d) : (profile r d).H = height r := by simp [profile,withValue]
@[simp] theorem profile_D (r d) : (profile r d).D = lastDegree r := by simp [profile,withValue]
@[simp] theorem profile_P (r d) : (profile r d).P = fun j => mirror r (j+1) := by
  simp only [profile,withValue,lookup_grid]
  rfl

def entries {n : ℕ} (h : Profile) (d : ℕ) (i : Fin (n+1)) (t : ℕ) : ℕ :=
  if i.val = n then min t (seedWeight (n+1) d - (if t < d then 1 else 0) - t)
  else if i.val+1 < 3 ∨ t ≤ h.D i.val+2 then t else
    let a := t-2
    let witness := h.D i.val + 2 ≤ h.D (i.val+1) ∧
      (List.range a).any (fun z => h.D i.val ≤ z &&
        (h.P i.val z = h.P i.val a + 3 || h.P i.val z + 1 = h.P i.val a + 3))
    min t (h.P i.val a + 2 + if witness then 1 else 0)

def caps {n : ℕ} (h : Profile) (d : ℕ) (i : Fin (n+1)) := if i.val = n then d else min d (h.D (i.val+1)+2)

variable {n : ℕ} {J : Set (Mono (n+1))}

theorem entries_eq (hJ : SquareStaircase J) (d) (i : Fin (n+1)) (t) :
    entries (profile (n+1) d) d i t = squareEntry J d i t := by
  simp only [entries,squareEntry,profile_D,profile_P]
  by_cases last : i.val = n
  · simp [last]
  have proper : i.val+1 < n+1 := by have := i.isLt; omega
  let j : Fin (n+1) := ⟨i.val+1,proper⟩
  rw [if_neg last,if_neg last,interiorEntry,lastDegree_eq hJ i,lastDegree_eq hJ j]
  simp only [mirror_eq hJ i]
  have witness (a) :
      ((List.range a).any (fun z => cutoff J i.val ≤ z &&
        (mirrorIndex J i z = mirrorIndex J i a + 3 || mirrorIndex J i z + 1 = mirrorIndex J i a + 3))) =
        true ↔ ∃ z δ : ℕ, cutoff J i.val ≤ z ∧ z < a ∧ δ ≤ 1 ∧ mirrorIndex J i z + δ = mirrorIndex J i a + 3 := by
    simp only [List.any_eq_true,List.mem_range,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨z,hz,low,h | h⟩
      · exact ⟨z,0,low,hz,by omega,by omega⟩
      · exact ⟨z,1,low,hz,by omega,h⟩
    · rintro ⟨z,δ,low,hz,le,eq⟩
      exact ⟨z,hz,low,by omega⟩
  simp only [j]
  split_ifs <;> first | rfl | (simp only [witness] at *; contradiction)

theorem caps_eq (hJ : SquareStaircase J) (d) (i : Fin (n+1)) :
    caps (profile (n+1) d) d i = squareCap J d i := by
  by_cases last : i.val = n
  · simp [caps,squareCap,last]
  let j : Fin (n+1) := ⟨i.val+1,by have := i.isLt; omega⟩
  simp only [caps,squareCap,profile_D,if_neg last]
  rw [lastDegree_eq hJ j]

/-- Exact integer matrix arguments before real powers or logarithms. -/
structure Budget where
  C : ℕ
  B : ℕ
  V : ℕ
  z : ℕ
  k : ℕ
  W : ℕ
  L : ℕ
  U : ℕ
deriving DecidableEq, Repr

noncomputable def Budget.price (p : Budget) (ω : ℝ) := matrixPrice ω p.C p.B p.V p.z p.k p.W (p.k*p.L) p.U

def dropAt (h : Profile) (j e : ℕ) := h.H (j+1) (e-1) - h.H (j+1) e
def gen (h : Profile) (r e : ℕ) := ∑ j : Fin r, dropAt h j.val e
def standard (r : ℕ) (aff : Bool) (e : ℕ) := ∑ b ∈ stageLayers aff e, r.choose b

def charge {r : ℕ} (h : Profile) (base : ℕ → ℕ → ℕ) (j : Fin r) (e a : ℕ) :=
  let c := min (h.H (j.val+1) (e-1)) (h.H (j.val+1) (min a (h.D j.val))) - h.H (j.val+1) e
  c * base j.val e + c*(c+1)/2

def baseAt (r : ℕ) (aff : Bool) (h : Profile) (j e : ℕ) :=
  standard r aff e + ∑ i ∈ univ.filter (fun i : Fin r => j < i.val), dropAt h i.val e

def budget (n : ℕ) (aff : Bool) (d : ℕ) : Budget :=
  let r := n+1
  let h := profile r d
  withValue (grid r (d+1) (fun j t =>
    if hj : j < r then entries h d (⟨j,hj⟩ : Fin (n+1)) t else 0)) fun es =>
  let next := fun (j : Fin r) t => lookup es j.val t
  let cap := caps h d
  withValue (grid r (d+1) (baseAt r aff h)) fun bs =>
  withValue (grid r (d+1) (fun j t => if hj : j < r then
    ∑ e ∈ range (min d (t+1)), charge h (lookup bs) (⟨j,hj⟩ : Fin r) e (lookup es j t) else 0)) fun born =>
  let layers := stageLayers aff d
  let mass := fun limit =>
    withValue (table d next limit (fun (j : Fin r) t => lookup born j.val t) (fun _ => 0) r) fun row =>
    ∑ t ∈ layers, row.get t
  let W := mass cap
  let weight := fun (i l : Fin r) => min W (mass (fun j =>
    if j.val+1 ≤ l.val then min (cap j) (h.D (j.val+1) + if i.val < j.val+1 then 1 else 0) else cap j))
  withValue (table d next cap (fun _ _ => 0) (fun t => if t = 0 then 1 else 0) r) fun width =>
  let C := ∑ t ∈ layers, width.get t
  let z := gen h r d
  let V := standard r aff d + z
  let copies := fun (l : Fin r) => dropAt h l.val (d-1)
  let k := if aff then z else ∑ l : Fin r, l.val * copies l
  let L := (range (d+1)).sup fun e => standard r aff e + gen h r e
  ⟨C,C-V,V,z,k,W,L,greatest copies weight k⟩

end F4Support.AffineReturns.SquareReplay.PriceEval
