import F4Proofs.Closure.Witness
import F4Proofs.Hilbert.HilbertRows

namespace F4Support.SquareMQ
open Mono Finset
open scoped Classical

/-- Recover the monomial of ascending grevlex rank r in degree d at level j.
    At each level the first height above r determines the degree p of the
    preceding prefix. Subtract the number of entries before that block. -/
def unrankPrefix (m : ℕ) : ℕ → ℕ → ℕ → Mono m
  | 0, _, _ => 0
  | j+1, d, r =>
    let row := hilbertRow m (m-(j+1))
    let p := row.findIdx (fun h => r < h)
    let before := if p=0 then 0 else row[p-1]?.getD 0
    let v := unrankPrefix m j p (r-before)
    fun i => if i.val=j then d-p else v i

/-- The lower prefix degree and residual rank are the block and position
    selected by the executable Hilbert row. -/
theorem hilbertRow_rank_block {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    {v : Mono m} (hs : v ∉ J) (j : ℕ) (hj : j+1 < m) :
    let row := hilbertRow m (m-(j+1))
    let r := potential J v (j+1)
    let p := prefixDegree v j
    row.findIdx (fun h => r < h) = p ∧
      r - (if p=0 then 0 else row[p-1]?.getD 0) = potential J v j := by
  let i : Fin m := ⟨j,by omega⟩
  let p := prefixDegree v j
  let u := restrictTo j v
  have us := standard_restrict hJ hs j
  have ul := restrict_level j v
  have ud : u.deg = p := restrict_degree _ _
  have pos : (prefixSlice J j p).Nonempty := ⟨u,mem_prefixSlice.mpr ⟨ud,us,ul⟩⟩
  have hit := (standard_iff_rank_windows hJ u).mp us (j+1) (by omega)
  have same : potential J u (j+1) = potential J v (j+1) :=
    potential_congr J (fun a ha => restrict_prefix (by omega) v)
  rw [same, prefix_full (inLevel_mono (Nat.le_succ j) ul), restrict_degree] at hit
  let D := cutoff J (j+1)
  have cap : p ≤ D := (prefix_nonempty_iff_le_cutoff hJ ⟨j+1,hj⟩ p).mp
    (prefix_nonempty_up_level (Nat.le_succ j) pos)
  have heights := hilbertRow_correct hJ (⟨j+1,hj⟩ : Fin m) (m-(j+1)) (by dsimp; omega)
  change hilbertRow m (m-(j+1)) = (List.range' 0 (D+1)).map _ at heights
  dsimp only
  change _ = p ∧ _ - (if p=0 then 0 else _) = _
  rw [heights]
  have base : (if p=0 then 0 else (prefixSlice J (j+1) (p-1)).card) + potential J v j =
      potential J v (j+1) := rfl
  constructor
  · apply (List.findIdx_eq (by simp; omega)).2
    have earlier (a : ℕ) (ha : a < p) : (prefixSlice J (j+1) a).card ≤ potential J v (j+1) := by
      have le := prefix_height_le_of_lower_nonempty hJ (k := i) (a := a) (b := p-1) (by omega)
        (prefix_nonempty_down hJ pos (Nat.sub_le _ _))
      change (prefixSlice J (j+1) a).card ≤ (prefixSlice J (j+1) (p-1)).card at le
      rw [if_neg (by omega)] at base
      omega
    simpa using And.intro hit earlier
  · split
    · rename_i z
      simpa [z] using base.symm
    · rename_i nz
      have hlt : p-1 < D+1 := by omega
      change potential J v (j+1) - (((List.range' 0 (D+1)).map _)[p-1]?).getD 0 = _
      simp [List.getElem?_map, List.getElem?_range' hlt, ← base, nz]

/-- Correctness on every standard monomial, including prefixes of degree zero. -/
theorem unrankPrefix_correct {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    {v : Mono m} (hs : v ∉ J) (j : ℕ) (hj : j < m) :
    unrankPrefix m j (prefixDegree v j) (potential J v j) = restrictTo j v := by
  induction j with
  | zero => funext i; simp [unrankPrefix, restrictTo]
  | succ j ih =>
    obtain ⟨idx,rank⟩ := hilbertRow_rank_block hJ hs j hj
    simp only [unrankPrefix, idx, rank, ih (by omega)]
    funext i
    by_cases eq : i.val = j
    · have add := prefix_at_successor v i
      rw [eq] at add
      simp [restrictTo, eq, add]
    · by_cases lt : i.val < j
      · simp [restrictTo, eq, lt, lt_trans lt (Nat.lt_succ_self j)]
      · simp [restrictTo, eq, lt, show ¬ i.val < j+1 by omega]

/-- Within a nonempty rank window the decoder returns its unique standard
    monomial. This applies to both the tail witness and the generator rank. -/
theorem unrankPrefix_spec {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    {j d r : ℕ} (hj : j < m) (hr : r < (prefixSlice J j d).card) :
    unrankPrefix m j d r ∈ prefixSlice J j d ∧ potential J (unrankPrefix m j d r) j = r := by
  obtain ⟨v,⟨vm,vr⟩,_⟩ := rank_positions hJ hj.le r hr
  obtain ⟨vd,vs,vl⟩ := mem_prefixSlice.mp vm
  have dec := unrankPrefix_correct hJ vs j hj
  rw [prefix_full vl, vd, vr] at dec
  have eq : restrictTo j v = v := by
    funext i
    by_cases h : i.val < j
    · simp [restrictTo, h]
    · simp [restrictTo, h, vl i (Nat.le_of_not_gt h)]
  exact dec.trans eq ▸ ⟨vm,vr⟩

private theorem dle_of_rank_le {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    {j d : ℕ} (hj : j ≤ m) {u v : Mono m}
    (um : u ∈ prefixSlice J j d) (vm : v ∈ prefixSlice J j d)
    (le : potential J u j ≤ potential J v j) : dle u v := by
  obtain ⟨ud, us, ul⟩ := mem_prefixSlice.mp um
  obtain ⟨vd, vs, vl⟩ := mem_prefixSlice.mp vm
  rcases dlt_trichotomy (ud.trans vd.symm) with o | eq | rev
  · exact Or.inl o
  · exact Or.inr eq
  have inc : predecessors J j v ⊆ predecessors J j u := by
    intro a ha
    obtain ⟨am, av⟩ := mem_filter.mp ha
    rw [vd, ← ud] at am
    exact mem_filter.mpr ⟨am, dlt_trans av rev⟩
  have strict : (predecessors J j v).card < (predecessors J j u).card := by
    apply card_lt_card ((ssubset_iff_of_subset inc).2 _)
    exact ⟨v, mem_filter.mpr ⟨ud ▸ vm, rev⟩, fun h => dlt_irrefl v (mem_filter.mp h).2⟩
  rw [rank_eq_potential hJ hj v vl vs, rank_eq_potential hJ hj u ul us] at strict
  omega

/-- The generator at equality lies above the first allowed rank in its
    own prefix degree. Both the rank and the decoded monomial are exact. -/
theorem boundary_generator_lower {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    {i : Fin m} {g : Mono m} (hg : Minimal J g) (hl : inLevel (i.val+1) g)
    (hp : 0 < g i) (eq : g i = thresholdAt J i g.deg) :
    dle (unrankPrefix m i.val (mirrorIndex J i g.deg) (keepAt J i g.deg)) (restrictTo i.val g) := by
  let u := restrictTo i.val g
  have us : u ∉ J := by
    intro bad
    have le : u ≤ g := by
      intro a
      by_cases h : a.val < i.val <;> simp [u, restrictTo, h]
    have same := congrFun (hg.2 u bad le) i
    simp [u, restrictTo] at same
    omega
  have mem : u ∈ prefixSlice J i.val (mirrorIndex J i g.deg) :=
    mem_prefixSlice.mpr ⟨(restrict_degree _ _).trans (boundary_prefix_degree hl eq), us, restrict_level _ _⟩
  have rank := generator_boundary_rank hJ hl hg hp eq
  have same : potential J u i.val = potential J g i.val :=
    potential_congr J (fun a ha => restrict_prefix ha.le g)
  have cap := rank_lt_card (restrict_level i.val g) us
  rw [rank_eq_potential hJ i.isLt.le _ (restrict_level i.val g) us,
    (mem_prefixSlice.mp mem).1] at cap
  obtain ⟨vm,vr⟩ := unrankPrefix_spec hJ i.isLt (lt_of_le_of_lt (rank.trans_eq same.symm) cap)
  exact dle_of_rank_le hJ i.isLt.le vm mem (vr.le.trans (rank.trans_eq same.symm))

/-- The largest degree-d cofactor in grevlex puts all d factors in x₁. -/
def firstPower (n d : ℕ) : Mono (n+1) := fun i => if i=0 then d else 0

private theorem le_firstPower {n : ℕ} (v : Mono (n+1)) : dle v (firstPower n v.deg) := by
  have deg : (firstPower n v.deg).deg = v.deg := by simp [firstPower, Mono.deg]
  have free : inLevel 1 (firstPower n v.deg) := by
    intro i hi
    have ne : i ≠ 0 := by intro eq; subst i; simp at hi
    simp [firstPower, ne]
  by_cases level : inLevel 1 v
  · right
    have h : v.deg = v 0 := by
      unfold Mono.deg
      exact Finset.sum_eq_single _ (fun i _ ne => level i (by
        have : i.val ≠ 0 := fun eq => ne (Fin.ext eq)
        omega)) (by simp)
    funext i
    by_cases eq : i=0
    · subst i; simp [firstPower, h]
    · have ne : i.val ≠ 0 := fun e => eq (Fin.ext e)
      simp [firstPower, eq, level i (by omega)]
  · exact Or.inl (dlt_of_inLevel deg.symm free level)

/-- At a drop, a tail attaining its prefix threshold creates the boundary
    witness with the actual lower cofactor replaced by a power of x₁.
    Neither product in the resulting comparison needs to be standard. -/
theorem boundary_witness_of_standard_prefix {n : ℕ} {J : Set (Mono (n+1))} (hJ : SquareStaircase J)
    {t : Mono (n+1)} (i : Fin (n+1)) (st : restrictTo (i.val+1) t ∉ J) (q : Mono (n+1))
    (eq : t i = thresholdAt J i (prefixDegree t (i.val+1))) :
    let d := prefixDegree t (i.val+1)
    let w := unrankPrefix (n+1) i.val (mirrorIndex J i d) (keepAt J i d - 1)
    dle (restrictTo i.val (t+q)) (w + firstPower n (prefixDegree q i.val)) := by
  let s := restrictTo (i.val+1) t
  have sd : s.deg = prefixDegree t (i.val+1) := restrict_degree _ _
  have eqs : s i = thresholdAt J i s.deg := by simpa [s, restrictTo, restrict_degree] using eq
  obtain ⟨w,wm,wr,upper⟩ := tail_boundary_witness hJ i (restrict_level _ _) st eqs q
  obtain ⟨wd,ws,wl⟩ := mem_prefixSlice.mp wm
  have dec := unrankPrefix_correct hJ ws i.val i.isLt
  rw [prefix_full wl, wd, wr, sd] at dec
  have ident : restrictTo i.val w = w := by
    funext a
    by_cases h : a.val < i.val
    · simp [restrictTo,h]
    · simp [restrictTo,h,wl a (by omega)]
  have low : restrictTo i.val s = restrictTo i.val t := by
    funext a
    by_cases h : a.val < i.val
    · simp [s, restrictTo, h, lt_trans h (Nat.lt_succ_self _)]
    · simp [restrictTo,h]
  dsimp only
  rw [dec, ident, restrict_add]
  rw [restrict_add, low] at upper
  have cq := le_firstPower (restrictTo i.val q)
  rw [restrict_degree] at cq
  apply dle_trans upper
  rw [add_comm w _, add_comm w _]
  exact (dle_add_iff (v := w)).2 cq

theorem boundary_witness_after_drop {n : ℕ} {J : Set (Mono (n+1))} (hJ : SquareStaircase J)
    {g t : Mono (n+1)} (i : Fin (n+1)) (ht : Tail J g t) (ne : t ≠ g)
    (outside : ¬ inLevel (i.val+1) t) (q : Mono (n+1))
    (eq : t i = thresholdAt J i (prefixDegree t (i.val+1))) :
    let d := prefixDegree t (i.val+1)
    let w := unrankPrefix (n+1) i.val (mirrorIndex J i d) (keepAt J i d - 1)
    dle (restrictTo i.val (t+q)) (w + firstPower n (prefixDegree q i.val)) :=
  boundary_witness_of_standard_prefix hJ i (standard_of_tail_outside hJ outside ht ne) q eq

/-- A single grevlex comparison excludes a boundary generator in either
    exceptional configuration. W is the upper bound from the previous
    witness. Only the total degree of the lower cofactor enters the test. -/
theorem rankWitness_excludes_generator {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    {i k : Fin m} (idx : k.val+1 = i.val) {g q W : Mono m} (hg : Minimal J g)
    (hl : inLevel (i.val+1) g) (hp : 0 < g i) (eq : g i = thresholdAt J i g.deg)
    (cmp : dlt W (lastString k (unrankPrefix m i.val (mirrorIndex J i g.deg)
      (keepAt J i g.deg)) (prefixDegree q i.val))) :
    ¬ dle (restrictTo i.val (g+q)) W := by
  intro upper
  have lower := boundary_generator_lower hJ hg hl hp eq
  have ql : inLevel (k.val+1) (restrictTo i.val q) := idx ▸ restrict_level _ _
  have least := last_only_is_least (g := unrankPrefix m i.val (mirrorIndex J i g.deg)
    (keepAt J i g.deg)) ql
  rw [restrict_degree] at least
  rw [restrict_add] at upper
  have conflict := dle_trans least (dle_trans ((dle_add_iff).2 lower) upper)
  rcases conflict with lt | tie
  · exact dlt_asymm cmp lt
  · exact dlt_irrefl W (tie ▸ cmp)

end F4Support.SquareMQ
