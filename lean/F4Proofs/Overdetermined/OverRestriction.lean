import F4Proofs.Hilbert.HilbertRows

namespace F4Support.SquareMQ.Over

open Mono Finset
open scoped Classical

abbrev Up {n : ℕ} (J : Set (Mono n)) := ∀ a ∈ J, ∀ b, a ≤ b → b ∈ J

theorem standard_mem {n d : ℕ} {J : Set (Mono n)} {v : Mono n} :
    v ∈ standardSlice J d ↔ v.deg = d ∧ v ∉ J := by simp [standardSlice,mem_degSlice]

/-- An almost-revlex ideal is determined by its Hilbert function. At the first
degree of disagreement, both discrepant monomials would be minimal generators. -/
theorem ideal_unique {n : ℕ} {I J : Set (Mono n)}
    (ui : Up I) (uj : Up J) (ai : AlmostRevlex I) (aj : AlmostRevlex J)
    (cards : ∀ d, (standardSlice I d).card = (standardSlice J d).card) : I = J := by
  classical
  suffices eq : ∀ d, ∀ v : Mono n, v.deg = d → (v ∈ I ↔ v ∈ J) by
    exact Set.ext fun v => eq _ v rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have mini {A B : Set (Mono n)} (up : Up B) (prev : ∀ w : Mono n, w.deg < d → w ∈ A → w ∈ B)
        {v : Mono n} (vd : v.deg = d) (ha : v ∈ A) (hb : v ∉ B) : Minimal A v := by
      refine ⟨ha, fun w hw le => ?_⟩
      by_contra ne
      exact hb (up w (prev w (vd ▸ degree_lt_of_proper_divisor le ne) hw) v le)
    have incl : standardSlice I d ⊆ standardSlice J d := by
      intro v hv
      obtain ⟨vd, vi⟩ := standard_mem.mp hv
      refine standard_mem.mpr ⟨vd, ?_⟩
      intro vj
      have miss : ¬ standardSlice J d ⊆ standardSlice I d := by
        intro sub
        have same := Finset.eq_of_subset_of_card_le sub (cards d).le
        exact (standard_mem.mp (same.symm ▸ hv)).2 vj
      obtain ⟨w, hw, hn⟩ := Finset.not_subset.mp miss
      obtain ⟨wd, wj⟩ := standard_mem.mp hw
      have wi : w ∈ I := by by_contra h; exact hn (standard_mem.mpr ⟨wd,h⟩)
      have mw := mini uj (fun u h => (ih _ h u rfl).mp) wd wi wj
      have mv := mini ui (fun u h => (ih _ h u rfl).mpr) vd vj vi
      rcases dlt_trichotomy (vd.trans wd.symm) with vw | rfl | wv
      · exact wj (aj _ mv _ (wd.trans vd.symm) vw)
      · exact vi wi
      · exact vi (ai _ mw _ (vd.trans wd.symm) wv)
    have same := Finset.eq_of_subset_of_card_le incl (cards d).ge
    intro v vd
    have hn : v ∉ I ↔ v ∉ J := by
      simpa [standard_mem,vd] using (Finset.ext_iff.mp same v)
    tauto

/-- Embed a monomial in the polynomial ring on the first m of s variables. -/
def extend {m s : ℕ} (_hm : m ≤ s) (v : Mono m) : Mono s :=
  fun i => if h : i.val < m then v ⟨i.val,h⟩ else 0

theorem extend_inj {m s : ℕ} (hm : m ≤ s) : Function.Injective (extend hm) := by
  intro a b eq
  funext i
  simpa [extend,i.isLt] using congrFun eq (i.castLE hm)

theorem extend_level {m s : ℕ} (hm : m ≤ s) (a : Mono m) : inLevel m (extend hm a) := by
  intro i hi
  simp [extend,Nat.not_lt.mpr hi]

theorem extend_of_level {m s : ℕ} (hm : m ≤ s) {a : Mono s} (ha : inLevel m a) :
    extend hm (fun i => a (i.castLE hm)) = a := by
  funext i
  by_cases hi : i.val < m
  · simp [extend,hi]
  · simp [extend,hi,ha i (by omega)]

theorem extend_le {m s : ℕ} (hm : m ≤ s) {a b : Mono m} :
    extend hm a ≤ extend hm b ↔ a ≤ b := by
  constructor
  · intro h i; simpa [extend,i.isLt] using h (i.castLE hm)
  · intro h i; unfold extend; split
    · exact h _
    · rfl

theorem extend_suffix {m s : ℕ} (hm : m ≤ s) (v : Mono m) (k : ℕ) :
    (extend hm v).suffix k = v.suffix k := by
  have aux : ∀ t, (extend hm v).suffix (m-t) = v.suffix (m-t) := by
    intro t
    induction t with
    | zero =>
      simp only [Nat.sub_zero,suffix_of_le v le_rfl]
      exact sum_eq_zero fun i hi => extend_level hm v i (mem_filter.mp hi).2
    | succ t ih =>
      by_cases ht : t < m
      · let i := m-(t+1)
        have eq : i+1=m-t := by dsimp [i]; omega
        rw [suffix_succ _ (show m-(t+1)<s by omega),suffix_succ v (by omega)]
        change extend hm v ⟨i,_⟩ + (extend hm v).suffix (i+1) = v ⟨i,_⟩ + v.suffix (i+1)
        simp [extend,show i<m by dsimp [i]; omega,eq,ih]
      · simpa [Nat.sub_eq_zero_of_le (show m ≤ t by omega),
          Nat.sub_eq_zero_of_le (show m ≤ t+1 by omega)] using ih
  by_cases hk : k ≤ m
  · simpa [Nat.sub_sub_self hk] using aux (m-k)
  · rw [suffix_of_le v (by omega)]
    exact sum_eq_zero fun i hi => extend_level hm v i (by have := (mem_filter.mp hi).2; omega)

theorem extend_deg {m s : ℕ} (hm : m ≤ s) (v : Mono m) : (extend hm v).deg = v.deg := by
  simpa using extend_suffix hm v 0

theorem extend_dlt {m s : ℕ} (hm : m ≤ s) {v w : Mono m} :
    dlt (extend hm v) (extend hm w) ↔ dlt v w := by simp [dlt,extend_suffix]

def restrictIdeal {m s : ℕ} (hm : m ≤ s) (A : Set (Mono s)) : Set (Mono m) := extend hm ⁻¹' A

theorem restrict_minimal {m s : ℕ} (hm : m ≤ s) {A : Set (Mono s)} {g : Mono m} :
    Minimal (restrictIdeal hm A) g ↔ Minimal A (extend hm g) := by
  constructor
  · rintro ⟨hg,minimal⟩
    refine ⟨hg,fun v hv le => ?_⟩
    have level : inLevel m v := fun i hi => Nat.eq_zero_of_le_zero (extend_level hm g i hi ▸ le i)
    rw [← extend_of_level hm level] at hv le ⊢
    exact congrArg (extend hm) (minimal _ hv ((extend_le hm).mp le))
  · rintro ⟨hg,minimal⟩
    exact ⟨hg,fun v hv le => extend_inj hm (minimal _ hv ((extend_le hm).mpr le))⟩

theorem restrict_card {m s : ℕ} (hm : m ≤ s) (A : Set (Mono s)) (d : ℕ) :
    (standardSlice (restrictIdeal hm A) d).card = (prefixSlice A m d).card := by
  classical
  have same : (standardSlice (restrictIdeal hm A) d).image (extend hm) = prefixSlice A m d := by
    ext v
    constructor
    · rintro hv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      obtain ⟨hd,hs⟩ := standard_mem.mp hw
      exact mem_prefixSlice.mpr ⟨(extend_deg hm w).trans hd,hs,extend_level hm w⟩
    · intro hv
      obtain ⟨hd,hs,hl⟩ := mem_prefixSlice.mp hv
      have eq := extend_of_level hm hl
      exact mem_image.mpr ⟨_,standard_mem.mpr ⟨(extend_deg hm _).symm.trans ((congrArg Mono.deg eq).trans hd),
        (show extend hm _ ∉ A from eq.symm ▸ hs)⟩,eq⟩
  rw [← same,card_image_of_injective _ (extend_inj hm)]

theorem identify {m s : ℕ} (hm : m ≤ s) {A : Set (Mono s)} (hA : SquareStaircase A)
    {J : Set (Mono m)} (up : Up J) (ar : AlmostRevlex J)
    (row : ∀ d, (standardSlice J d).card = iteratedHilbert s (s-m) d) :
    J = restrictIdeal hm A := by
  apply ideal_unique up (fun g hg w le => hA.1 _ hg _ ((extend_le hm).mpr le)) ar
  · intro g hg w hd hlt
    exact hA.2.1 _ ((restrict_minimal hm).mp hg) _ (by simpa [extend_deg] using hd)
      ((extend_dlt hm).mpr hlt)
  · intro d
    exact (row d).trans ((restrict_card hm A d).trans (prefixHilbert_computed hA (s-m) m (by omega) d)).symm

theorem extend_reach {m s : ℕ} (hm : m ≤ s) {A : Set (Mono s)} {v : Mono m} {d : ℕ}
    (h : Reach (restrictIdeal hm A) d v) : Reach A d (extend hm v) := by
  have add (v q : Mono m) : extend hm (v+q) = extend hm v + extend hm q := by
    funext i; by_cases h : i.val < m <;> simp [extend,h]
  induction h with
  | seed h =>
    apply Reach.seed
    rcases h with ⟨rfl,hd⟩ | ⟨g,hg,gd,i,k,lt,hk,rfl⟩
    · exact Or.inl ⟨rfl,(extend_deg hm _).trans hd⟩
    · refine Or.inr ⟨_,(restrict_minimal hm).mp hg,by simpa [extend_deg] using gd,
        i.castLE hm,k.castLE hm,lt,by simpa [extend,k.isLt] using hk,?_⟩
      funext j
      by_cases hj : j.val < m
      · simp [extend,hj,Fin.ext_iff]
      · have ne : j ≠ i.castLE hm := fun h => hj (h ▸ i.isLt)
        simp [extend,hj,ne]
  | step _ hg lo hi tail ih =>
    rw [add] at ih ⊢
    apply Reach.step ih ((restrict_minimal hm).mp hg) (by simpa [extend_deg] using lo)
      (by simpa [extend_deg] using hi)
    rcases tail with eq | ⟨deg,lt,mem⟩
    · exact Or.inl (congrArg _ eq)
    · exact Or.inr ⟨by simpa [extend_deg] using deg,(extend_dlt hm).mpr lt,mem.imp id (restrict_minimal hm).mp⟩

end F4Support.SquareMQ.Over
