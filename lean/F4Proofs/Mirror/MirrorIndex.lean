import F4Proofs.Hilbert.PositiveSegment

namespace F4Support.SquareMQ

open Mono Finset
open scoped Classical
variable {m : ℕ}

/-- First position on the rising branch reaching the height of degree e. -/
noncomputable def mirrorIndex (J : Set (Mono m)) (k : Fin m) (e : ℕ) : ℕ :=
  Nat.find (show ∃ p, (prefixSlice J (k.val+1) e).card ≤ (prefixSlice J (k.val+1) p).card
    from ⟨e, le_rfl⟩)

noncomputable def thresholdAt (J : Set (Mono m)) (k : Fin m) (e : ℕ) : ℕ :=
  e - mirrorIndex J k e

theorem height_at_mirror (J : Set (Mono m)) (k : Fin m) (e : ℕ) :
    (prefixSlice J (k.val+1) e).card ≤ (prefixSlice J (k.val+1) (mirrorIndex J k e)).card :=
  by unfold mirrorIndex; exact Nat.find_spec (p := fun p => (prefixSlice J (k.val+1) e).card ≤ (prefixSlice J (k.val+1) p).card) _

private theorem restrict_self {v : Mono m} {j : ℕ} (hl : inLevel j v) : restrictTo j v = v := by
  funext i
  by_cases h : i.val < j
  · simp [restrictTo, h]
  · simp [restrictTo, h, hl i (Nat.le_of_not_gt h)]

private theorem remove_last (k : Fin m) (g : Mono m) (hl : inLevel (k.val+1) g) :
    lastString k (restrictTo k.val g) (g k) = g :=
  (restrict_next k g).symm.trans (restrict_self hl)

/-- Corollary 2a, generator side of the threshold. -/
theorem generator_below_threshold {J : Set (Mono m)} (hJ : SquareStaircase J)
    {k : Fin m} {g : Mono m} (hg : Minimal J g) (hl : inLevel (k.val+1) g) (hp : 0 < g k) :
    g k ≤ thresholdAt J k g.deg := by
  let s := restrictTo k.val g
  have eq := remove_last k g hl
  have le : s ≤ g := by intro i; by_cases h : i.val < k.val <;> simp [s, restrictTo, h]
  have std : s ∉ J := by
    intro h
    have he := congrFun (hg.2 s h le) k
    simp [s, restrictTo] at he
    omega
  have sl : inLevel (k.val+1) s := inLevel_mono (Nat.le_succ _) (restrict_level _ _)
  have hr := rank_lt_card sl std
  rw [rank_eq_potential hJ (by omega) s sl std] at hr
  have eqp := string_potential J k s (g k)
  change lastString k s (g k) = g at eq
  rw [eq] at eqp
  have window := (minimal_rank_window hJ hg hl hp).1
  have height := window.trans (eqp ▸ hr.le)
  have bound : mirrorIndex J k g.deg ≤ s.deg := Nat.find_min' _ height
  have hd := string_degree k s (g k)
  rw [eq] at hd
  unfold thresholdAt; omega

/-- Below a nonempty lower prefix the enclosing Hilbert function increases
    strictly at every step, including the last nonempty lower degree. -/
theorem prefix_height_le_of_lower_nonempty {J : Set (Mono m)} (hJ : SquareStaircase J) {k : Fin m}
    {a b : ℕ} (hab : a ≤ b) (hb : (prefixSlice J k.val b).Nonempty) :
    (prefixSlice J (k.val+1) a).card ≤ (prefixSlice J (k.val+1) b).card := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst a; exact le_rfl
  | succ b ih =>
    by_cases ha : a = b+1
    · subst a; exact le_rfl
    have h := ih (by omega) (prefix_nonempty_down hJ hb (Nat.le_succ b))
    have split := hilbert_prefix_difference hJ k b
    have pos := card_pos.mpr hb
    omega

/-- Corollary 2a, standard side of the threshold. -/
theorem standard_above_threshold {J : Set (Mono m)} (hJ : SquareStaircase J)
    {k : Fin m} {v : Mono m} (hl : inLevel (k.val+1) v) (st : v ∉ J) :
    thresholdAt J k v.deg ≤ v k := by
  let s := restrictTo k.val v
  have sl : inLevel k.val s := restrict_level _ _
  have ss : s ∉ J := standard_restrict hJ st _
  have eq : lastString k s (v k) = v := remove_last k v hl
  have hd := string_degree k s (v k)
  rw [eq] at hd
  suffices s.deg ≤ mirrorIndex J k v.deg by unfold thresholdAt; omega
  by_contra! small
  have hdeg : 0 < s.deg := by omega
  have ht := height_at_mirror J k v.deg
  have hmem : (prefixSlice J k.val s.deg).Nonempty := ⟨s, mem_prefixSlice.mpr ⟨rfl, ss, sl⟩⟩
  have inc := prefix_height_le_of_lower_nonempty hJ (a := mirrorIndex J k v.deg) (b := s.deg-1)
    (by omega) (prefix_nonempty_down hJ hmem (Nat.sub_le _ 1))
  have eqp := string_potential J k s (v k)
  rw [eq] at eqp
  have hr := rank_lt_card hl st
  rw [rank_eq_potential hJ (by omega) v hl st, eqp] at hr
  have pref : prefixDegree s k.val = s.deg := by rw [← restrict_degree, restrict_self sl]
  rw [potential, pref, if_neg (Nat.ne_of_gt hdeg)] at hr
  omega

theorem threshold_zero_before {J : Set (Mono m)} (hJ : SquareStaircase J) (i : Fin m) {a : ℕ}
    (ha : a ≤ cutoff J i.val) : thresholdAt J i a = 0 := by
  obtain ⟨s,mem⟩ := (prefix_nonempty_iff_le_cutoff hJ i a).2 ha
  obtain ⟨deg,std,level⟩ := mem_prefixSlice.mp mem
  have h := standard_above_threshold hJ (inLevel_mono (Nat.le_succ _) level) std (k := i)
  rw [deg, level i le_rfl] at h
  omega

end F4Support.SquareMQ
