import F4Proofs.Affine.SparsePrefixCost
import F4Proofs.Closure.WitnessClosure

namespace F4Support.AffineReturns.SparseRow

open Mono SquareMQ Finset Pairs
open scoped Classical

variable {n d : ℕ} {J : Set (Mono (n+1))} {κ : Fin (n+1) → ℕ → ℝ}

abbrev RowEstimates (J : Set (Mono (n+1))) (κ : Fin (n+1) → ℕ → ℝ) :=
  ∀ i : Fin (n+1), i.val+1 < n+1 → cutoff J i.val+2 ≤ cutoff J (i.val+1) →
    MirrorSamples (cutoff J i.val) (cutoff J (i.val+1)) (thresholdAt J i) (κ i) ∧ ExceptionalRanks J i (κ i)

private theorem deg_sum (v w : Mono (n+1)) : (v+w).deg = v.deg+w.deg := sum_add_distrib

private theorem weight_drop (hJ : SquareStaircase J) {g t : Mono (n+1)}
    (hg : SquareMQ.Minimal J g) (lower : t.deg < g.deg) (std : t ∉ J) :
    2*t.deg + g (Fin.last n) < 2*g.deg + t (Fin.last n) := by
  by_cases pos : 0 < g (Fin.last n)
  · have head := generator_last_upper hJ hg pos
    have tail := standard_last_power hJ std
    omega
  · omega

/-- Preserve the witness alternative across a strict affine degree drop.
At the largest variable of the head the same positive-drop rank comparison
applies to the standard restriction of the lower term. -/
theorem witness_lower (hJ : SquareStaircase J) (est : RowEstimates J κ)
    {q g t : Mono (n+1)} (source : WitnessEnvelope J κ (g+q).deg (g+q))
    (hg : SquareMQ.Minimal J g) (lower : t.deg < g.deg) (std : t ∉ J) :
    WitnessEnvelope J κ (t+q).deg (t+q) := by
  have comp (j) (outside : ¬inLevel j g) : prefixDegree q j ≤ 2 := source.cofactor hJ hg outside
  obtain ⟨_, power, env, old⟩ := source
  refine ⟨rfl, ?_, ?_, ?_⟩
  · have weight := weight_drop hJ hg lower std
    rw [deg_sum] at power ⊢
    simp only [Pi.add_apply] at power ⊢
    omega
  · intro j hj
    rw [prefix_add]
    by_cases hl : inLevel j g
    · have old := env j hj
      rw [prefix_add, prefix_full hl] at old
      exact (Nat.add_le_add_right ((Nat.sub_le t.deg _).trans lower.le) _).trans old
    · have small := comp j hl
      have bound := standard_prefix_bound hJ std j
      omega
  · intro i hi
    let j := i.val+1
    let a := prefixDegree (g+q) j - 2
    let x := prefixDegree (t+q) j - 2
    change WitnessRow J i (κ i) x (t+q)
    have start : WitnessRow J i (κ i) a (g+q) := old i hi
    have cap : a ≤ cutoff J j := by have h := env j hi; dsimp [a]; omega
    have st := standard_restrict hJ std j
    by_cases low : x ≤ cutoff J i.val
    · exact Or.inl (by rw [threshold_zero_before hJ i low]; omega)
    by_cases small : prefixDegree q j ≤ 2
    · left
      apply (threshold_of_standard_prefix hJ i st (a := x) ?_).trans (Nat.le_add_right (t i) (q i))
      change x ≤ prefixDegree t j
      dsimp [x]; rw [prefix_add]; omega
    have gl : inLevel j g := of_not_not (fun h => small (comp j h))
    have sourceDeg := prefix_add g q j
    rw [prefix_full gl] at sourceDeg
    have newDeg := prefix_add t q j
    have tail : prefixDegree t j < g.deg := (Nat.sub_le _ _).trans_lt lower
    have xa : x < a := by dsimp [x,a] at *; omega
    by_cases zero : g i = 0
    · have bound : thresholdAt J i a ≤ (g+q) i + 1 := by
        rcases start with h | ⟨eq,_⟩ <;> omega
      have rise := threshold_rise hJ i (Nat.lt_of_not_ge low) xa.le
        ((prefix_nonempty_iff_le_cutoff hJ ⟨i.val+1,hi⟩ a).2 cap)
      left; simp only [Pi.add_apply, zero, zero_add] at bound ⊢; omega
    have positive := Nat.pos_of_ne_zero zero
    have above := head_offset hJ hg positive
    have ya : g.deg < a := by dsimp [a]; omega
    obtain ⟨R,L⟩ := est i hi (by change _ ≤ cutoff J j; omega)
    let b := g.deg-prefixDegree t j
    have hb : 0 < b := Nat.sub_pos_of_lt tail
    have same : x = a-b := by dsimp [x,a,b] at *; omega
    rw [same]
    apply witnessRow_drop_of_standard hJ hi R L hg gl positive st
      (q := q) (by change prefixDegree (g+q) j = a+2; dsimp [a]; omega) cap ya hb
      (Nat.add_sub_of_le tail.le) (by omega) start

/-- The square last-layer endpoint keeps one unit of slack after the first
strict drop. Larger opening degrees use the last factor of the seed head. -/
def seedWeight (r d : ℕ) := if d ≤ r/2+2 then 2*d else r+3

private theorem seed_weight (hJ : SquareStaircase J) {u : Mono (n+1)}
    (hd : 3 ≤ d) (seed : Seed J d u) : 2*u.deg ≤ seedWeight (n+1) d + u (Fin.last n) := by
  have degree := reach_degree (.seed seed)
  unfold seedWeight
  split_ifs with small
  · omega
  · rcases seed with h | ⟨g, hg, dg, i, k, ik, pos, rfl⟩
    · omega
    let s := g.trunc (g.deg-1)
    have sd : s.deg = g.deg-1 := by simp [s]
    have proper : s ≠ g := fun eq => by rw [eq] at sd; omega
    have std : s ∉ J := fun h => proper (hg.2 s h (trunc_le _ _))
    have bound := standard_last_power hJ std
    have le := trunc_le (g.deg-1) g (Fin.last n)
    have last : 0 < g (Fin.last n) := by change s (Fin.last n) ≤ _ at le; omega
    let w : Mono (n+1) := Function.update g (Fin.last n) (g (Fin.last n)-1)
    have add : w + variableMono (Fin.last n) = g := by
      funext j; by_cases eq : j = Fin.last n
      · subst j; simp [w, variableMono]; omega
      · simp [w, variableMono, eq]
    have sum := congrArg Mono.deg add
    rw [deg_sum, show (variableMono (Fin.last n)).deg = 1 by simp [Mono.deg,variableMono]] at sum
    have ws : w ∉ J := by
      intro bad
      have eq := hg.2 w bad (fun j => by
        by_cases same : j = Fin.last n <;> simp [w, same])
      rw [eq] at sum; omega
    have power := standard_last_power hJ ws
    simp only [w, Function.update_self] at power
    rw [degree]
    change 2*d ≤ n+1+3 + (g (Fin.last n) + _)
    change w.deg + 1 = g.deg at sum
    change 2*w.deg - (n+1) ≤ g (Fin.last n)-1 at power
    omega

/-- A symbolic path starts at the selected lcm and replaces a head by a raw
row term with its same cofactor. Its degree may fall more than once. -/
inductive AffinePath (J : Set (Mono (n+1))) (d : ℕ) : Mono (n+1) → Prop where
  | seed {u} : Seed J d u → AffinePath J d u
  | reduce {g q t} : AffinePath J d (g+q) → SquareMQ.Minimal J g → RowTerm J g t → AffinePath J d (t+q)

theorem path_envelope (hJ : SquareStaircase J) (est : RowEstimates J κ) (hd : 3 ≤ d)
    {v : Mono (n+1)} (path : AffinePath J d v) :
    WitnessEnvelope J κ v.deg v ∧ v.deg ≤ d ∧
    2*v.deg + (if v.deg < d then 1 else 0) ≤ seedWeight (n+1) d + v (Fin.last n) := by
  induction path with
  | seed h =>
    have eq := reach_degree (.seed h)
    exact ⟨eq ▸ witnessEnvelope_seed hJ hd h, eq.le, by simpa [eq] using seed_weight hJ hd h⟩
  | @reduce g q t _ hg row ih =>
    obtain ⟨env, degree, weight⟩ := ih
    rcases row with tail | ⟨lower, std⟩
    · rcases tail with rfl | ht
      · exact ⟨env, degree, weight⟩
      · have same : (t+q).deg = (g+q).deg := by simp [deg_sum, ht.1]
        have ex := last_exponent_le (k := Fin.last n) (inLevel_top t) (inLevel_top g) ht.1 ht.2.1
        exact ⟨same ▸ witnessEnvelope_replace hJ est env hg (Or.inr ht), same ▸ degree,
          by rw [same]; exact weight.trans (Nat.add_le_add_left (Nat.add_le_add_right ex _) _)⟩
    · have strict := weight_drop hJ hg lower std
      refine ⟨witness_lower hJ est env hg lower std, ?_, ?_⟩
      · rw [deg_sum] at degree ⊢; omega
      · rw [deg_sum] at weight degree ⊢
        simp only [Pi.add_apply] at weight ⊢
        split_ifs at * <;> omega

/-- Incoming height at an interior variable. The extra unit is available only
when the previous boundary witness has an admissible mirror index. -/
noncomputable def interiorEntry (J : Set (Mono (n+1))) (i : Fin (n+1)) (t : ℕ) : ℕ :=
  if i.val+1 < 3 ∨ t ≤ cutoff J i.val+2 then t else
    let a := t-2
    let witness := cutoff J i.val+2 ≤ cutoff J (i.val+1) ∧ ∃ z δ : ℕ,
      cutoff J i.val ≤ z ∧ z < a ∧ δ ≤ 1 ∧ mirrorIndex J i z + δ = mirrorIndex J i a + 3
    min t (mirrorIndex J i a + 2 + if witness then 1 else 0)

noncomputable def squareEntry (J : Set (Mono (n+1))) (d : ℕ) (i : Fin (n+1)) (t : ℕ) :=
  if i.val = n then min t (seedWeight (n+1) d - (if t < d then 1 else 0) - t)
    else interiorEntry J i t

noncomputable def squareCap (J : Set (Mono (n+1))) (d : ℕ) (i : Fin (n+1)) :=
  if i.val = n then d else min d (cutoff J (i.val+1) + 2)

theorem path_caps (hJ : SquareStaircase J) (est : RowEstimates J κ) (hd : 3 ≤ d)
    {v : Mono (n+1)} (path : AffinePath J d v) (i : Fin (n+1)) :
    prefixDegree v (i.val+1) ≤ squareCap J d i ∧
      prefixDegree v i.val ≤ squareEntry J d i (prefixDegree v (i.val+1)) := by
  obtain ⟨env, degree, weight⟩ := path_envelope hJ est hd path
  have next := prefix_at_successor v i
  have le := prefix_mono v (Nat.le_succ i.val)
  have small : prefixDegree v (i.val+1) ≤ d := (Nat.sub_le _ _).trans degree
  by_cases last : i.val = n
  · have eq : i = Fin.last n := Fin.ext last
    subst i
    have full : prefixDegree v (n+1) = v.deg := prefix_full (inLevel_top v)
    simp only [squareCap, squareEntry, Fin.val_last, full] at next le small ⊢
    exact ⟨degree, le_min le (by omega)⟩
  · have proper : i.val+1 < n+1 := by have := i.isLt; omega
    refine ⟨by simpa only [squareCap, if_neg last] using le_min small (env.2.2.1 _ proper), ?_⟩
    rw [squareEntry, if_neg last, interiorEntry]
    split
    · exact le
    · rename_i above
      let t := prefixDegree v (i.val+1)
      let a := t-2
      have high : cutoff J i.val+2 < t := lt_of_not_ge (fun h => above (Or.inr h))
      have exactDeg : a+2 = t := by dsimp [a]; omega
      have mirror : thresholdAt J i a + mirrorIndex J i a = a := Nat.sub_add_cancel
        (Nat.find_min' (show ∃ p, (prefixSlice J (i.val+1) a).card ≤ (prefixSlice J (i.val+1) p).card from
          ⟨a, le_rfl⟩) (le_rfl : (prefixSlice J (i.val+1) a).card ≤ _))
      apply le_min le
      change prefixDegree v i.val ≤ mirrorIndex J i a + 2 + _
      change t = prefixDegree v i.val + v i at next
      rcases env.2.2.2 i proper with ok | ⟨loss, span, z, δ, hz, za, hδ, eq, _, _⟩
      · change thresholdAt J i a ≤ v i at ok; omega
      · change v i + 1 = thresholdAt J i a at loss
        rw [if_pos ⟨span, z, δ, hz, za, hδ, eq⟩]
        omega

/-- Recursive earliest-divisor preprocessing stays inside the path family
once the seed supports do. This includes transitions with unit cofactor. -/
theorem present_path {k : ℕ} {head : Fin k → Mono (n+1)} {tail : Fin k → Set (Mono (n+1))}
    {seed : Set (Mono (n+1))} (minimal : ∀ i, SquareMQ.Minimal J (head i))
    (rows : ∀ i t, t ∈ tail i → RowTerm J (head i) t)
    (starts : ∀ v ∈ seed, AffinePath J d v) {v} (present : PreColumn head tail seed v) :
    AffinePath J d v := by
  induction present with
  | seed h => exact starts _ h
  | @reduce c i t _ dvd _ ht ih =>
    have eq : head i + mdiv c (head i) = c := by funext x; exact Nat.add_sub_of_le (dvd x)
    have src : AffinePath J d (head i + mdiv c (head i)) := by rw [eq]; exact ih
    simpa only [add_comm t] using AffinePath.reduce src (minimal i) (rows i t ht)

open MvPolynomial DegreeCompletion
variable {K : Type*} [Field K] {m : MonomialOrder (Fin (n+1))}

private theorem half_support_path {p : Poly K (n+1)} {T : Exp (n+1)}
    (src : AffinePath J d T) (dvd : m.degree p ≤ T) (minHead : SquareMQ.Minimal J (m.degree p))
    (terms : ∀ t ∈ p.support, RowTerm J (m.degree p) t) {v : Exp (n+1)}
    (hit : v ∈ (halfRow m p T).support) : AffinePath J d v := by
  let q := T-m.degree p
  have nz := MvPolynomial.mem_support_iff.mp hit
  change coeff v (monomial q 1 * p) ≠ 0 at nz
  rw [coeff_monomial_mul'] at nz
  split_ifs at nz with le
  · have ht : v-q ∈ p.support := MvPolynomial.mem_support_iff.mpr (by simpa using nz)
    have sourceEq : (m.degree p : Mono (n+1)) + (q : Mono (n+1)) = (T : Mono (n+1)) := by
      funext i; exact Nat.add_sub_of_le (dvd i)
    have targetEq : (v-q : Exp (n+1)) + q = v := tsub_add_cancel_of_le le
    have path := AffinePath.reduce (sourceEq ▸ src) minHead (terms _ ht)
    exact congrArg (fun a : Exp (n+1) => (a : Mono (n+1))) targetEq ▸ path
  · exact (nz rfl).elim

/-- Both raw pair halves and all recursively generated matrix columns satisfy
the prefix recurrence's caps from the staircase row and selected-lcm hypotheses. -/
theorem matrix_column_path (a : RoundState (n+1) K)
    (minimal : ∀ p ∈ a.rows, SquareMQ.Minimal J (m.degree p))
    (raw : ∀ p ∈ a.rows, ∀ t ∈ p.support, RowTerm J (m.degree p) t)
    (seeds : ∀ p ∈ selectedRows m a d, Seed J d (pairLcm m p))
    {v : Exp (n+1)} (present : presentColumn m a.rows.get (pairSeeds m (selectedRows m a d)) v) :
    AffinePath J d v := by
  apply present_path (fun i => minimal _ (List.get_mem ..)) _ _ present
  · rintro i _ ⟨t, ht, rfl⟩
    exact raw _ (List.get_mem ..) t ht
  · rintro _ ⟨_, ⟨p, hp, left | right⟩, t, ht, rfl⟩
    · rw [← left] at ht
      exact half_support_path (.seed (seeds p hp)) le_sup_left (minimal _ hp.1) (raw _ hp.1) ht
    · rw [← right] at ht
      exact half_support_path (.seed (seeds p hp)) le_sup_right (minimal _ hp.2.1) (raw _ hp.2.1) ht

end F4Support.AffineReturns.SparseRow
