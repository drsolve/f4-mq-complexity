import F4Proofs.Ranks.RankWitness

namespace F4Support.SquareMQ
open Mono Finset

/-- Mirror column and number of retained entries in its boundary block. -/
def rowBoundary (row : List ℕ) (e : ℕ) : ℕ × ℕ :=
  let height := row[e]?.getD 0
  let p := row.findIdx (fun h => height ≤ h)
  (p, height - (if p=0 then 0 else row[p-1]?.getD 0))

def hilbertBoundary (m k e : ℕ) : ℕ × ℕ := rowBoundary (hilbertRow m k) e

theorem hilbertBoundary_correct {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) (hi : i.val+1 < m) (e : ℕ) (he : e ≤ cutoff J (i.val+1)) :
    hilbertBoundary m (m-(i.val+1)) e = (mirrorIndex J i e, keepAt J i e) := by
  let D := cutoff J (i.val+1)
  let p := mirrorIndex J i e
  let row := hilbertRow m (m-(i.val+1))
  have heights := hilbertRow_correct hJ (⟨i.val+1,hi⟩ : Fin m) (m-(i.val+1)) (by dsimp; omega)
  change row = (List.range' 0 (D+1)).map (fun a => (prefixSlice J (i.val+1) a).card) at heights
  have entry (a : ℕ) (ha : a ≤ D) : row[a]?.getD 0 = (prefixSlice J (i.val+1) a).card := by
    rw [heights]
    simp [List.getElem?_map, List.getElem?_range' (show a < D+1 by omega)]
  have pe : p ≤ e := Nat.find_min' _ le_rfl
  have idx : row.findIdx (fun h => row[e]?.getD 0 ≤ h) = p := by
    rw [entry e he, heights]
    apply (List.findIdx_eq (by simp; dsimp [D]; omega)).2
    have earlier (a : ℕ) (ha : a < p) :
        (prefixSlice J (i.val+1) a).card < (prefixSlice J (i.val+1) e).card := by
      by_contra! cmp
      exact (Nat.not_le_of_lt ha) (Nat.find_min' _ cmp)
    simpa using And.intro (height_at_mirror J i e) earlier
  unfold hilbertBoundary rowBoundary
  change (row.findIdx _, _) = _
  rw [idx]
  change (p, row[e]?.getD 0 - (if p=0 then 0 else row[p-1]?.getD 0)) = _
  rw [entry e he, entry (p-1) (by dsimp [D]; omega)]
  rfl

/-- The decoder has no variables outside the requested prefix, including
    when applied before checking that a rank is in range. -/
theorem unrankPrefix_level (m j d r : ℕ) : inLevel j (unrankPrefix m j d r) := by
  induction j generalizing d r with
  | zero => intro i _; rfl
  | succ j ih =>
    intro i hi
    simp only [unrankPrefix, if_neg (show i.val ≠ j by omega)]
    exact ih _ _ i (by omega)

/-- An exponent comparison at the last supported variable suffices for
    the witness exclusion. Later suffixes of both monomials vanish. -/
private theorem dlt_last {m : ℕ} {k : Fin m} {u v : Mono m}
    (ul : inLevel (k.val+1) u) (vl : inLevel (k.val+1) v) (exp : v k < u k) : dlt u v := by
  have beyond {w : Mono m} (level : inLevel (k.val+1) w) (j : ℕ) (hj : k.val < j) :
      w.suffix j = 0 := by
    apply sum_eq_zero
    intro a ha
    exact level a (le_trans hj (mem_filter.mp ha).2)
  refine ⟨k.val, ?_, fun j hj => (beyond ul j hj).trans (beyond vl j hj).symm⟩
  have us := u.suffix_succ k.isLt
  have vs := v.suffix_succ k.isLt
  rw [beyond ul _ (Nat.lt_succ_self _)] at us
  rw [beyond vl _ (Nat.lt_succ_self _)] at vs
  change u.suffix k.val = u k + 0 at us
  change v.suffix k.val = v k + 0 at vs
  omega

/-- The top exponent of the boundary monomial in the preceding prefix;
    the generator uses the first omitted rank and the tail the last retained
    rank. At that top variable, decoding requires just one more Hilbert row. -/
def boundaryTop (m k e : ℕ) (generator : Bool) : ℕ :=
  let (p,h) := hilbertBoundary m k e
  let rank := if generator then h else h-1
  p - (hilbertRow m (k+1)).findIdx (fun v => rank < v)

/-- A certificate for a pair of actual boundary degrees. The multiplier of
    the old witness can have any degree, provided it stays in the prefix. -/
theorem boundaryTop_excludes {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    {i k : Fin m} (idx : k.val+1 = i.val) (hi : i.val+1 < m)
    {g q u : Mono m} (hg : Minimal J g) (gl : inLevel (i.val+1) g) (hp : 0 < g i)
    (eq : g i = thresholdAt J i g.deg) (ul : inLevel i.val u)
    (z : ℕ) (gz : g.deg ≤ cutoff J (i.val+1)) (wz : z ≤ cutoff J (i.val+1))
    (cmp : boundaryTop m (m-(i.val+1)) g.deg true + prefixDegree q i.val <
      boundaryTop m (m-(i.val+1)) z false) :
    ¬ dle (restrictTo i.val (g+q))
      (unrankPrefix m i.val (mirrorIndex J i z) (keepAt J i z-1) + u) := by
  apply rankWitness_excludes_generator hJ idx hg gl hp eq
  apply dlt_last (k := k)
  · intro a ha
    change unrankPrefix _ _ _ _ a + u a = 0
    rw [unrankPrefix_level _ _ _ _ a (by omega), ul a (by omega), Nat.zero_add]
  · apply string_level
    rw [idx]; apply unrankPrefix_level
  · have top (p r : ℕ) : unrankPrefix m i.val p r k =
        p - (hilbertRow m ((m-(i.val+1))+1)).findIdx (fun v => r < v) := by
      rw [← idx]
      simp only [unrankPrefix, if_pos rfl]
      rw [show m-(k.val+1) = m-(k.val+1+1)+1 by omega]
    simp only [boundaryTop, hilbertBoundary_correct hJ i hi _ gz,
      hilbertBoundary_correct hJ i hi _ wz, Bool.false_eq_true, if_false, if_true] at cmp
    rw [string_apply]
    change _ + (if k=k then _ else 0) < unrankPrefix _ _ _ _ k + u k
    simp only [↓reduceIte, top]
    omega

/-- Same-prefix replacements which preserve the degree and the last
    exponent in the prefix. These steps carry a grevlex witness forward. -/
def EqualExponentStep {m : ℕ} (J : Set (Mono m)) (i : Fin m) (M N : Mono m) : Prop :=
  ∃ g t q, M = g+q ∧ N = t+q ∧ inLevel (i.val+1) g ∧ inLevel (i.val+1) t ∧
    Tail J g t ∧ t i = g i

/-- A witness acquired at a boundary tail survives every finite chain
    of equal-exponent prefix replacements. -/
theorem boundary_path_upper {n : ℕ} {J : Set (Mono (n+1))} (hJ : SquareStaircase J)
    {i : Fin (n+1)} {g t q N : Mono (n+1)} (tail : Tail J g t) (ne : t ≠ g)
    (out : ¬ inLevel (i.val+1) t) (hit : t i = thresholdAt J i (prefixDegree t (i.val+1)))
    (path : Relation.ReflTransGen (EqualExponentStep J i) (t+q) N) :
    let z := prefixDegree t (i.val+1)
    dle (restrictTo i.val N) (unrankPrefix (n+1) i.val (mirrorIndex J i z)
      (keepAt J i z-1) + firstPower n (prefixDegree q i.val)) := by
  induction path with
  | refl => exact boundary_witness_after_drop hJ i tail ne out q hit
  | tail _ step ih =>
    obtain ⟨h,s,c,rfl,rfl,hl,sl,ht,same⟩ := step
    exact preserve_prefix_witness hl sl ht same ih

/-- Combine witness creation, propagation through any number of equal
    exponent steps, and the numerical exclusion of a later generator. -/
theorem boundary_path_excluded {n : ℕ} {J : Set (Mono (n+1))} (hJ : SquareStaircase J)
    {i k : Fin (n+1)} (idx : k.val+1 = i.val) (hi : i.val+1 < n+1)
    {g t q g' q' : Mono (n+1)} (tail : Tail J g t) (ne : t ≠ g) (out : ¬ inLevel (i.val+1) t)
    (hit : t i = thresholdAt J i (prefixDegree t (i.val+1)))
    (hg : Minimal J g') (gl : inLevel (i.val+1) g') (hp : 0 < g' i)
    (eq : g' i = thresholdAt J i g'.deg) (cap : g'.deg ≤ cutoff J (i.val+1))
    (cmp : boundaryTop (n+1) ((n+1)-(i.val+1)) g'.deg true + prefixDegree q' i.val <
      boundaryTop (n+1) ((n+1)-(i.val+1)) (prefixDegree t (i.val+1)) false) :
    ¬ Relation.ReflTransGen (EqualExponentStep J i) (t+q) (g'+q') := by
  let z := prefixDegree t (i.val+1)
  let u := firstPower n (prefixDegree q i.val)
  have ul : inLevel i.val u := by
    intro a ha
    have nz : a ≠ 0 := by intro e; subst a; change i.val ≤ 0 at ha; omega
    simp [u,firstPower,nz]
  have st := standard_of_tail_outside hJ out tail ne
  have capZ : z ≤ cutoff J (i.val+1) :=
    (prefix_nonempty_iff_le_cutoff hJ ⟨i.val+1,hi⟩ z).mp
      ⟨_, mem_prefixSlice.mpr ⟨restrict_degree _ _, st, restrict_level _ _⟩⟩
  exact fun path => boundaryTop_excludes hJ idx hi hg gl hp eq ul z cap capZ cmp (boundary_path_upper hJ tail ne out hit path)

set_option maxRecDepth 8192 in
/-- Two boundary comparisons on the obstructed row in dimension 724.
    Here 722 is the length of the lower prefix and the generator has
    offset 6 above its cutoff 349. -/
theorem boundary_pairs_724 {J : Set (Mono 724)} (hJ : SquareStaircase J)
    {g q u : Mono 724} (hg : Minimal J g) (gl : inLevel 723 g) (hp : 0 < g ⟨722,by decide⟩)
    (deg : g.deg = 355) (eq : g ⟨722,by decide⟩ = thresholdAt J ⟨722,by decide⟩ g.deg)
    (ul : inLevel 722 u) {z : ℕ}
    (pairs : (z=354 ∧ prefixDegree q 722 ≤ 2) ∨ (z=356 ∧ prefixDegree q 722 = 0)) :
    ¬ dle (restrictTo 722 (g+q))
      (unrankPrefix 724 722 (mirrorIndex J ⟨722,by decide⟩ z)
        (keepAt J ⟨722,by decide⟩ z - 1) + u) := by
  have row := hilbertRow_correct hJ (⟨723,by decide⟩ : Fin 724) 1 (by decide)
  have len : (hilbertRow 724 1).length = 363 := by decide +kernel
  rw [row, List.length_map, List.length_range'] at len
  change cutoff J 723 + 1 = 363 at len
  apply boundaryTop_excludes hJ (i := ⟨722, by decide⟩) (k := ⟨721,by decide⟩) rfl
    (by decide) hg gl hp eq ul z (by change _ ≤ cutoff J 723; omega) (by change _ ≤ cutoff J 723; omega)
  rw [deg]
  change boundaryTop 724 1 355 true + prefixDegree q 722 < boundaryTop 724 1 z false
  have topG : boundaryTop 724 1 355 true = 5 := by decide +kernel
  rcases pairs with ⟨rfl,hq⟩ | ⟨rfl,hq⟩
  · have topW : boundaryTop 724 1 354 false = 19 := by decide +kernel
    omega
  · have topW : boundaryTop 724 1 356 false = 12 := by decide +kernel
    omega

end F4Support.SquareMQ
