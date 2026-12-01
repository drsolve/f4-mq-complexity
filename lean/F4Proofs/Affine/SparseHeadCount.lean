import F4Proofs.Affine.SparseRowBudget
import F4Proofs.Closure.Witness
import Mathlib.Algebra.BigOperators.Intervals

namespace F4Support.AffineReturns.SparseRow

open Finset Mono SquareMQ
open scoped Classical

variable {r : ℕ} {J : Set (Mono r)}

/-- Heads of one degree and largest variable that pass the entering cap
in the row-specific prefix count. -/
private def Admitted (J : Set (Mono r)) (j : Fin r) (e cap : ℕ) (g : Mono r) : Prop :=
  SquareMQ.Minimal J g ∧ g.deg = e ∧ inLevel (j.val+1) g ∧ 0 < g j ∧ prefixDegree g j ≤ cap

/-- Upper end of the rank interval used by the term for this head class
in PrefixUpdates.head_mass. The class occupies ranks starting at H_j(e). -/
private theorem admitted_rank {j : Fin r} {e cap : ℕ} (hJ : SquareStaircase J)
    {g : Mono r} (hg : Admitted J j e cap g) :
    let H := fun d => (prefixSlice J (j.val+1) d).card
    H e ≤ potential J g (j.val+1) ∧ potential J g (j.val+1) <
      min (H (e-1)) (H (min cap (cutoff J j))) := by
  obtain ⟨minimal, rfl, level, pos, enters⟩ := hg
  have window := minimal_rank_window hJ minimal level pos
  let s := restrictTo j g
  have sl : inLevel (j.val+1) s := inLevel_mono (Nat.le_succ _) (restrict_level _ _)
  have std : s ∉ J := by
    intro hin
    have le : s ≤ g := by
      intro x; by_cases lt : x.val < j.val <;> simp [s, restrictTo, lt]
    have eq := congrFun (minimal.2 _ hin le) j
    simp [s, restrictTo] at eq
    omega
  have rank := rank_lt_card sl std
  rw [rank_eq_potential hJ (by omega) s sl std] at rank
  have same : potential J s (j.val+1) = potential J g (j.val+1) :=
    potential_congr J (fun a ha => restrict_prefix (by omega) _)
  have deg : s.deg = prefixDegree g j := restrict_degree _ _
  have fit : s.deg ≤ min cap (cutoff J j) := le_min (deg ▸ enters)
    (by have lev : inLevel j.val s := restrict_level j g
        simpa only [prefix_full lev] using standard_prefix_bound hJ std j)
  have mono := prefix_height_le_of_lower_nonempty hJ (k := j) fit
    ((prefix_nonempty_iff_le_cutoff hJ j _).2 (min_le_right ..))
  exact ⟨window.1, lt_min window.2 (same ▸ rank.trans_le mono)⟩

private theorem rank_times_variable (J : Set (Mono r)) (j : Fin r) (w : Mono r) :
    potential J (SquareMQ.timesVar j w) (j.val+1) = potential J w (j.val+1) :=
  potential_congr J (fun _ ha => prefix_timesVar j w _ (by omega))

private theorem head_rank_injective {j : Fin r} {e cap : ℕ} (hJ : SquareStaircase J)
    {g h : Mono r} (hg : Admitted J j e cap g) (hh : Admitted J j e cap h)
    (eq : potential J g (j.val+1) = potential J h (j.val+1)) : g = h := by
  obtain ⟨u, rfl, us, ul⟩ := factor_minimal_last hg.1 hg.2.2.1 hg.2.2.2.1
  obtain ⟨v, rfl, vs, vl⟩ := factor_minimal_last hh.1 hh.2.2.1 hh.2.2.2.1
  rw [rank_times_variable, rank_times_variable] at eq
  have ud := hg.2.1
  have vd := hh.2.1
  rw [deg_timesVar] at ud vd
  have rank := rank_lt_card ul us
  rw [rank_eq_potential hJ (by omega) u ul us] at rank
  obtain ⟨_, _, unique⟩ := rank_positions hJ (Nat.succ_le_of_lt j.isLt) _ rank
  have same : u = v := (unique u ⟨mem_prefixSlice.mpr ⟨rfl, us, ul⟩, rfl⟩).trans
    (unique v ⟨mem_prefixSlice.mpr ⟨by omega, vs, vl⟩, eq.symm⟩).symm
  exact congrArg (SquareMQ.timesVar j) same

/-- For distinct admitted heads, sum their rank-dependent length budgets.
This gives the capped class count and the triangular term used by the
sparse prefix recurrence, including empty classes and a zero entering cap. -/
theorem head_mass_bound (hJ : SquareStaircase J) (j : Fin r) (e cap base : ℕ)
    (heads : Finset (Mono r))
    (valid : ∀ g ∈ heads, SquareMQ.Minimal J g ∧ g.deg = e ∧ inLevel (j.val+1) g ∧
      0 < g j ∧ prefixDegree g j ≤ cap) :
    let H := fun d => (prefixSlice J (j.val+1) d).card
    let n := min (H (e-1)) (H (min cap (cutoff J j))) - H e
    let offset := fun g => potential J g (j.val+1) - H e
    heads.card ≤ n ∧ (∑ g ∈ heads, (base + (offset g + 1))) ≤ n*base + n*(n+1)/2 := by
  classical
  intro H n offset
  have bounds (g) (hg : g ∈ heads) := admitted_rank hJ (j := j) (e := e) (cap := cap) (valid g hg)
  have inj : Set.InjOn offset heads := by
    intro g hg h hh same
    apply head_rank_injective hJ (valid g hg) (valid h hh)
    have lo := (bounds g hg).1
    have lo' := (bounds h hh).1
    change potential J g (j.val+1) - H e = potential J h (j.val+1) - H e at same
    dsimp only at lo lo'
    dsimp only [H] at same
    omega
  have fits : heads.image offset ⊆ range n := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hx
    have ⟨lo, hi⟩ := bounds g hg
    apply mem_range.mpr
    dsimp only at lo hi
    dsimp only [offset, n, H]
    omega
  refine ⟨by simpa [card_image_of_injOn inj] using card_le_card fits, ?_⟩
  calc
    _ = ∑ x ∈ heads.image offset, (base + (x+1)) := (sum_image (fun a ha b hb => inj ha hb)).symm
    _ ≤ ∑ x ∈ range n, (base + (x+1)) := sum_le_sum_of_subset fits
    _ = _ := by
      have triangular : (∑ x ∈ range n, (x+1)) = n*(n+1)/2 := by
        calc
          _ = ∑ x ∈ range (n+1), x := by rw [sum_range_succ']; simp
          _ = _ := by rw [sum_range_id]; simp [Nat.mul_comm]
      rw [sum_add_distrib, triangular]
      simp

/-- Same-class minimal heads are ranked in grevlex order. Removing their
last factor identifies the ranks with those of standard monomials. -/
private theorem head_rank_le {j : Fin r} {e cap : ℕ} (hJ : SquareStaircase J)
    {g h : Mono r} (hg : Admitted J j e cap g) (hh : Admitted J j e cap h)
    (order : dle g h) : potential J g (j.val+1) ≤ potential J h (j.val+1) := by
  obtain ⟨u, rfl, us, ul⟩ := factor_minimal_last hg.1 hg.2.2.1 hg.2.2.2.1
  obtain ⟨v, rfl, vs, vl⟩ := factor_minimal_last hh.1 hh.2.2.1 hh.2.2.2.1
  rw [rank_times_variable, rank_times_variable, ← rank_eq_potential hJ j.isLt u ul us, ← rank_eq_potential hJ j.isLt v vl vs]
  apply card_le_card
  have uv : dle u v := (dle_add_iff (v := fun x => if x = j then 1 else 0)).mp order
  have same : u.deg = v.deg := by
    have eq := hg.2.1.trans hh.2.1.symm
    simpa only [deg_timesVar, Nat.add_right_cancel_iff] using eq
  intro x hx
  obtain ⟨mem, before⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨same ▸ mem, ?_⟩
  rcases uv with lt | rfl
  · exact dlt_trans before lt
  · exact before

/-- Head-independent part of the affine row length: standard terms through e,
and degree-e minimal heads with a variable strictly beyond j. -/
noncomputable def baseTermsAt (J : Set (Mono r)) (j : Fin r) (e : ℕ) (degrees : Finset ℕ) : Finset (Mono r) :=
  ((allStandard J).filter (fun t => t.deg ∈ degrees)) ∪
    ((degSlice r e).filter (fun t => SquareMQ.Minimal J t ∧ ¬inLevel (j.val+1) t))

noncomputable abbrev baseTerms (J : Set (Mono r)) (j : Fin r) (e : ℕ) :=
  baseTermsAt J j e (range (e+1))

/-- The common part of a class length is budgeted by the cumulative square
Hilbert function and the positive drops for later largest variables. -/
theorem baseTermsAt_card_le (hJ : SquareStaircase J) (j : Fin r) (e : ℕ) (degrees : Finset ℕ) :
    (baseTermsAt J j e degrees).card ≤ (∑ b ∈ degrees, r.choose b) +
      ∑ u ∈ univ.filter (j < ·), ((prefixSlice J (u.val+1) (e-1)).card -
        (prefixSlice J (u.val+1) e).card) := by
  classical
  let S := (allStandard J).filter (fun t => t.deg ∈ degrees)
  let B := (degSlice r e).filter (fun t => SquareMQ.Minimal J t ∧ ¬inLevel (j.val+1) t)
  let later := univ.filter (j < ·)
  let A := fun u : Fin r => (degSlice r e).filter (fun t =>
    SquareMQ.Minimal J t ∧ inLevel (u.val+1) t ∧ 0 < t u)
  have std : S ⊆ degrees.biUnion (standardSlice J) := by
    intro t ht
    obtain ⟨hs, le⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨t.deg, le,
      mem_filter.mpr ⟨mem_degSlice.mpr rfl, (mem_allStandard hJ).mp hs⟩⟩
  have byClass : B ⊆ later.biUnion A := by
    intro t ht
    obtain ⟨degree, minHead, outside⟩ := mem_filter.mp ht
    let vars := univ.filter (fun u : Fin r => 0 < t u)
    obtain ⟨v, vj, positive⟩ : ∃ v : Fin r, j.val < v.val ∧ 0 < t v := by
      by_contra! none
      exact outside (fun v hv => Nat.eq_zero_of_le_zero (none v hv))
    have vmem : v ∈ vars := mem_filter.mpr ⟨mem_univ _, positive⟩
    let u := vars.max' ⟨v, vmem⟩
    have vu : v ≤ u := le_max' _ _ vmem
    have umem : u ∈ vars := max'_mem ..
    have level : inLevel (u.val+1) t := by
      intro x hx
      by_contra nz
      have mem : x ∈ vars := mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero nz⟩
      have le : x ≤ u := le_max' _ _ mem
      exact (Nat.not_le_of_gt hx) (show x.val ≤ u.val from le)
    exact mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (show j < v from vj) vu⟩,
      mem_filter.mpr ⟨degree, minHead, level, (mem_filter.mp umem).2⟩⟩
  have count (u) : (A u).card ≤ (prefixSlice J (u.val+1) (e-1)).card -
      (prefixSlice J (u.val+1) e).card := by
    have valid (t) (ht : t ∈ A u) : Admitted J u e e t := by
      obtain ⟨dt, hm, hl, hp⟩ := mem_filter.mp ht
      have deg := mem_degSlice.mp dt
      exact ⟨hm, deg, hl, hp, (Nat.sub_le _ _).trans deg.le⟩
    exact (head_mass_bound hJ u e e 0 _ valid).1.trans
      (Nat.sub_le_sub_right (min_le_left ..) _)
  have sCount := (card_le_card std).trans card_biUnion_le
  have bCount := (card_le_card byClass).trans card_biUnion_le
  apply (card_union_le S B).trans
  exact Nat.add_le_add (by simpa only [hJ.2.2] using sCount)
    (bCount.trans (sum_le_sum (fun u _ => count u)))

theorem baseTerms_card_le (hJ : SquareStaircase J) (j : Fin r) (e : ℕ) :
    (baseTerms J j e).card ≤ (∑ b ∈ range (e+1), r.choose b) +
      ∑ u ∈ univ.filter (j < ·), ((prefixSlice J (u.val+1) (e-1)).card -
        (prefixSlice J (u.val+1) e).card) := baseTermsAt_card_le hJ j e _

private theorem support_card_le_rank (hJ : SquareStaircase J) {j : Fin r} {e cap : ℕ}
    {g : Mono r} (hg : Admitted J j e cap g) (terms : Finset (Mono r))
    (raw : ∀ t ∈ terms, RowTerm J g t) (degrees : Finset ℕ) (fit : ∀ t ∈ terms, t.deg ∈ degrees) :
    terms.card ≤ (baseTermsAt J j e degrees).card +
      ((potential J g (j.val+1) - (prefixSlice J (j.val+1) e).card) + 1) := by
  classical
  let rest := terms \ baseTermsAt J j e degrees
  let offset := fun t => potential J t (j.val+1) - (prefixSlice J (j.val+1) e).card
  have info (t) (ht : t ∈ rest) : Admitted J j e e t ∧ dle t g := by
    obtain ⟨mem, missing⟩ := mem_sdiff.mp ht
    have std (hs : t ∉ J) : False :=
      missing (mem_union_left _ (mem_filter.mpr ⟨(mem_allStandard hJ).2 hs, fit _ mem⟩))
    have facts : SquareMQ.Minimal J t ∧ t.deg = e ∧ dle t g := by
      rcases raw t mem with (rfl | ⟨deg, ord, hs | hm⟩) | ⟨lt, hs⟩
      · exact ⟨hg.1, hg.2.1, dle_refl _⟩
      · exact (std hs).elim
      · exact ⟨hm, deg.trans hg.2.1, Or.inl ord⟩
      · exact (std hs).elim
    obtain ⟨hm, deg, ord⟩ := facts
    have level : inLevel (j.val+1) t := by
      by_contra none
      exact missing (mem_union_right _ (mem_filter.mpr ⟨mem_degSlice.mpr deg, hm, none⟩))
    have outside : ¬inLevel j.val g := fun free => (Nat.ne_of_gt hg.2.2.2.1) (free j le_rfl)
    have pos : 0 < t j := by
      by_contra! hz
      have free : inLevel j.val t := by
        intro x hx
        by_cases eq : x = j
        · subst x; omega
        · exact level x (by have := fun h : x.val = j.val => eq (Fin.ext h); omega)
      have wrong := dlt_of_inLevel (hg.2.1.trans deg.symm) free outside
      rcases ord with lt | eq
      · exact dlt_asymm lt wrong
      · exact dlt_irrefl _ (eq ▸ wrong)
    exact ⟨⟨hm, deg, level, pos, (Nat.sub_le _ _).trans deg.le⟩, ord⟩
  have head : Admitted J j e e g :=
    ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, (Nat.sub_le _ _).trans hg.2.1.le⟩
  have count : rest.card ≤ offset g + 1 := by
    rw [← card_range (offset g + 1)]
    apply card_le_card_of_injOn offset
    · intro t ht
      have bound := head_rank_le hJ (info t ht).1 head (info t ht).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le_sub_right bound _))
    · intro t ht u hu eq
      apply head_rank_injective hJ (info t ht).1 (info u hu).1
      have lo := (admitted_rank hJ (info t ht).1).1
      have lo' := (admitted_rank hJ (info u hu).1).1
      dsimp only at lo lo'
      dsimp only [offset] at eq
      omega
  have incl : terms ⊆ baseTermsAt J j e degrees ∪ rest := by
    intro t ht
    by_cases h : t ∈ baseTermsAt J j e degrees
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ht, h⟩)
  exact (card_le_card incl).trans ((card_union_le ..).trans (Nat.add_le_add_left count _))

/-- Apply the class formula to the term counts of the supplied affine rows.
The rank-based length bound is derived from the tail condition on each row. -/
theorem class_support_mass_at (hJ : SquareStaircase J) (j : Fin r) (e cap : ℕ)
    (heads : Finset (Mono r)) (terms : Mono r → Finset (Mono r))
    (valid : ∀ g ∈ heads, SquareMQ.Minimal J g ∧ g.deg = e ∧ inLevel (j.val+1) g ∧
      0 < g j ∧ prefixDegree g j ≤ cap)
    (rows : ∀ g ∈ heads, ∀ t ∈ terms g, RowTerm J g t) (degrees : Finset ℕ)
    (fit : ∀ g ∈ heads, ∀ t ∈ terms g, Mono.deg t ∈ degrees) :
    let H := fun d => (prefixSlice J (j.val+1) d).card
    let n := min (H (e-1)) (H (min cap (cutoff J j))) - H e
    (∑ g ∈ heads, (terms g).card) ≤ n*(baseTermsAt J j e degrees).card + n*(n+1)/2 := by
  apply le_trans _ (head_mass_bound hJ j e cap _ heads valid).2
  exact sum_le_sum fun g hg => support_card_le_rank hJ (valid g hg) _ (rows g hg) degrees (fit g hg)

theorem class_support_mass (hJ : SquareStaircase J) (j : Fin r) (e cap : ℕ)
    (heads : Finset (Mono r)) (terms : Mono r → Finset (Mono r))
    (valid : ∀ g ∈ heads, SquareMQ.Minimal J g ∧ g.deg = e ∧ inLevel (j.val+1) g ∧
      0 < g j ∧ prefixDegree g j ≤ cap)
    (rows : ∀ g ∈ heads, ∀ t ∈ terms g, RowTerm J g t) :
    let H := fun d => (prefixSlice J (j.val+1) d).card
    let n := min (H (e-1)) (H (min cap (cutoff J j))) - H e
    (∑ g ∈ heads, (terms g).card) ≤ n*(baseTerms J j e).card + n*(n+1)/2 := by
  apply class_support_mass_at hJ j e cap heads terms valid rows (range (e+1))
  intro g hg t ht
  rw [mem_range, Nat.lt_succ_iff, ← (valid g hg).2.1]
  rcases rows g hg t ht with (rfl | ⟨eq, _⟩) | ⟨lt, _⟩
  · rfl
  · exact eq.le
  · exact lt.le

open MvPolynomial DegreeCompletion

/-- One cofactor per admitted head at a fixed prefix height. Multiplication
by that cofactor translates the polynomial support and preserves its size. -/
theorem class_reducer_mass_at {K : Type*} [Field K] (hJ : SquareStaircase J)
    (j : Fin r) (e cap : ℕ) (heads : Finset (Mono r))
    (stored : Mono r → Poly K r) (cofactor : Mono r → Exp r)
    (valid : ∀ g ∈ heads, SquareMQ.Minimal J g ∧ g.deg = e ∧ inLevel (j.val+1) g ∧
      0 < g j ∧ prefixDegree g j ≤ cap)
    (rows : ∀ g ∈ heads, ∀ t ∈ (stored g).support, RowTerm J g t) (degrees : Finset ℕ)
    (fit : ∀ g ∈ heads, ∀ t ∈ (stored g).support, Mono.deg (t : Mono r) ∈ degrees) :
    let H := fun d => (prefixSlice J (j.val+1) d).card
    let n := min (H (e-1)) (H (min cap (cutoff J j))) - H e
    let base := (∑ b ∈ degrees, r.choose b) + ∑ u ∈ univ.filter (j < ·),
      ((prefixSlice J (u.val+1) (e-1)).card - (prefixSlice J (u.val+1) e).card)
    (∑ g ∈ heads, (monomial (cofactor g) 1 * stored g).support.card) ≤
      n*base + n*(n+1)/2 := by
  classical
  let mono := fun t : Exp r => (t : Mono r)
  have inj : Function.Injective mono := fun _ _ h => Finsupp.ext (congrFun h)
  let terms := fun g => (stored g).support.image mono
  have validTerms (g) (hg : g ∈ heads) : ∀ t ∈ terms g, RowTerm J g t := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
    exact rows g hg a ha
  have card (g) : (monomial (cofactor g) 1 * stored g).support.card = (terms g).card := by
    have shifted := AddMonoidAlgebra.support_single_mul (stored g) (1 : K)
      (by simp) (cofactor g)
    change (monomial (cofactor g) 1 * stored g).support =
      (stored g).support.map _ at shifted
    dsimp only [terms]
    rw [shifted, card_map, card_image_of_injective _ inj]
  intro H n base
  simp_rw [card]
  have allowed (g) (hg : g ∈ heads) : ∀ t ∈ terms g, Mono.deg t ∈ degrees := by
    rintro _ ht
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
    exact fit g hg a ha
  apply (class_support_mass_at hJ j e cap heads terms valid validTerms degrees allowed).trans
  exact Nat.add_le_add_right (Nat.mul_le_mul_left n (baseTermsAt_card_le hJ j e degrees)) _

theorem class_reducer_mass {K : Type*} [Field K] (hJ : SquareStaircase J)
    (j : Fin r) (e cap : ℕ) (heads : Finset (Mono r))
    (stored : Mono r → Poly K r) (cofactor : Mono r → Exp r)
    (valid : ∀ g ∈ heads, SquareMQ.Minimal J g ∧ g.deg = e ∧ inLevel (j.val+1) g ∧
      0 < g j ∧ prefixDegree g j ≤ cap)
    (rows : ∀ g ∈ heads, ∀ t ∈ (stored g).support, RowTerm J g t) :
    let H := fun d => (prefixSlice J (j.val+1) d).card
    let n := min (H (e-1)) (H (min cap (cutoff J j))) - H e
    let base := (∑ b ∈ range (e+1), r.choose b) + ∑ u ∈ univ.filter (j < ·),
      ((prefixSlice J (u.val+1) (e-1)).card - (prefixSlice J (u.val+1) e).card)
    (∑ g ∈ heads, (monomial (cofactor g) 1 * stored g).support.card) ≤
      n*base + n*(n+1)/2 := by
  apply class_reducer_mass_at hJ j e cap heads stored cofactor valid rows (range (e+1))
  intro g hg t ht
  rw [mem_range, Nat.lt_succ_iff, ← (valid g hg).2.1]
  rcases rows g hg t ht with (eq | ⟨eq, _⟩) | ⟨lt, _⟩
  · exact (congrArg Mono.deg eq).le
  · exact eq.le
  · exact lt.le

end F4Support.AffineReturns.SparseRow
