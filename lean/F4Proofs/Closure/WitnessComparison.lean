import F4Proofs.Closure.WitnessObstruction

namespace F4Support.SquareMQ
open Mono Finset

/-- Compare the first j exponent coordinates, reading from the last
    variable towards the first, as in ascending grevlex at fixed degree. -/
def prefixGrevlexLT {m : ℕ} (u v : Mono m) : ℕ → Bool
  | 0 => false
  | j+1 => if h : j < m then
      let k : Fin m := ⟨j,h⟩
      if u k = v k then prefixGrevlexLT u v j else decide (v k < u k)
    else false

theorem prefixGrevlexLT_sound {m j : ℕ} {u v : Mono m} (ul : inLevel j u) (vl : inLevel j v)
    (lt : prefixGrevlexLT u v j = true) : dlt u v := by
  have compare (a : ℕ) (ok : prefixGrevlexLT u v a = true) :
      ∃ i : Fin m, i.val < a ∧ v i < u i ∧ ∀ l : Fin m, i.val < l.val → l.val < a → u l = v l := by
    induction a with
    | zero => contradiction
    | succ a ih =>
      simp only [prefixGrevlexLT] at ok
      split at ok
      · rename_i ha
        split at ok
        · rename_i same
          obtain ⟨i,ia,exp,after⟩ := ih ok
          refine ⟨i,by omega,exp,fun l hl la => ?_⟩
          by_cases low : l.val < a
          · exact after l hl low
          have eq : l = (⟨a,ha⟩ : Fin m) := Fin.ext (show l.val = a by omega)
          exact eq ▸ same
        · exact ⟨⟨a,ha⟩,by simp,of_decide_eq_true ok,by intro l hl hla; simp at hl; omega⟩
      · contradiction
  obtain ⟨i,ij,exp,eq⟩ := compare j lt
  have after (a : ℕ) (ha : i.val < a) : u.suffix a = v.suffix a := by
    apply sum_congr rfl
    intro l hl
    have al := (mem_filter.mp hl).2
    by_cases lj : l.val < j
    · exact eq l (by omega) lj
    · rw [ul l (by omega), vl l (by omega)]
  refine ⟨i.val, ?_, after⟩
  have us := u.suffix_succ i.isLt
  have vs := v.suffix_succ i.isLt
  change u.suffix i.val = u i + _ at us
  change v.suffix i.val = v i + _ at vs
  rw [after (i.val+1) (Nat.lt_succ_self _)] at us
  omega

/-- Compare the extremal tail and generator after placing the witness
    multiplier in x₁ and the lower cofactor in the last lower variable.
    All inputs are integers and the scan stops at the first difference. -/
def checkBoundaryPair (n j eG eW cofactor multiplier : ℕ) : Bool :=
  let m := n+1
  let k := m-(j+1)
  let (pG,hG) := hilbertBoundary m k eG
  let (pW,hW) := hilbertBoundary m k eW
  let W := unrankPrefix m j pW (hW-1) + firstPower n multiplier
  let G : Mono (n+1) := fun x =>
    unrankPrefix m j pG hG x + (if x.val+1=j then cofactor else 0)
  prefixGrevlexLT W G j

/-- Any passing exact rank comparison excludes the corresponding reduction
    path in every square staircase of that dimension. -/
theorem boundary_path_excluded_of_check {n : ℕ} {J : Set (Mono (n+1))} (hJ : SquareStaircase J)
    {i k : Fin (n+1)} (idx : k.val+1 = i.val) (hi : i.val+1 < n+1)
    {g t q g' q' : Mono (n+1)} (tail : Tail J g t) (ne : t ≠ g) (out : ¬ inLevel (i.val+1) t)
    (hit : t i = thresholdAt J i (prefixDegree t (i.val+1)))
    (hg : Minimal J g') (gl : inLevel (i.val+1) g') (hp : 0 < g' i)
    (eq : g' i = thresholdAt J i g'.deg) (cap : g'.deg ≤ cutoff J (i.val+1))
    (ok : checkBoundaryPair n i.val g'.deg (prefixDegree t (i.val+1))
      (prefixDegree q' i.val) (prefixDegree q i.val) = true) :
    ¬ Relation.ReflTransGen (EqualExponentStep J i) (t+q) (g'+q') := by
  intro path
  let z := prefixDegree t (i.val+1)
  let u := firstPower n (prefixDegree q i.val)
  let w := unrankPrefix (n+1) i.val (mirrorIndex J i z) (keepAt J i z-1)
  let v := unrankPrefix (n+1) i.val (mirrorIndex J i g'.deg) (keepAt J i g'.deg)
  have st := standard_of_tail_outside hJ out tail ne
  have capZ : z ≤ cutoff J (i.val+1) :=
    (prefix_nonempty_iff_le_cutoff hJ ⟨i.val+1,hi⟩ z).mp
      ⟨_, mem_prefixSlice.mpr ⟨restrict_degree _ _, st, restrict_level _ _⟩⟩
  have upper := boundary_path_upper hJ tail ne out hit path
  apply rankWitness_excludes_generator hJ idx hg gl hp eq _ upper
  apply prefixGrevlexLT_sound (j := i.val)
  · intro a ha
    change w a + u a = 0
    have nz : a ≠ 0 := by intro h; subst a; change i.val ≤ 0 at ha; omega
    simp [w, u, firstPower, nz, unrankPrefix_level _ _ _ _ a ha]
  · rw [← idx]
    exact string_level _ (unrankPrefix_level _ _ _ _)
  · simp only [checkBoundaryPair, hilbertBoundary_correct hJ i hi _ cap,
      hilbertBoundary_correct hJ i hi (prefixDegree t (i.val+1)) capZ] at ok
    have same : (fun x : Fin (n+1) => v x + if x.val+1=i.val then prefixDegree q' i.val else 0)
        = lastString k v (prefixDegree q' i.val) := by
      funext x
      rw [string_apply]
      have iff : x.val+1=i.val ↔ x=k := ⟨fun h => Fin.ext (by omega), fun h => h ▸ idx⟩
      simp only [iff]
    change prefixGrevlexLT (w+u) _ i.val = true at ok
    change prefixGrevlexLT (w+u) (lastString k v _) i.val = true
    rw [← same]
    exact ok

set_option maxRecDepth 4096 in
/-- A recorded Config II instance in which the first exponents tie. The
    full rank test detects the strict order in the next variable. -/
theorem boundary_pair_96 :
    boundaryTop 96 1 45 true = boundaryTop 96 1 46 false ∧
    checkBoundaryPair 95 94 45 46 0 1 = true := by decide +kernel

end F4Support.SquareMQ
