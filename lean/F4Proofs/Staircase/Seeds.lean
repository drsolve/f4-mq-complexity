import F4Proofs.Width.Width

namespace F4Support.SquareMQ

open Finset Mono
open scoped Classical

variable {m : ℕ}

def restrictTo (j : ℕ) (v : Mono m) : Mono m := fun i => if i.val < j then v i else 0

theorem restrict_degree (j : ℕ) (v : Mono m) : (restrictTo j v).deg = prefixDegree v j := by
  have h : (restrictTo j v).deg + v.suffix j = v.deg := by
    simp only [Mono.deg, Mono.suffix, Finset.sum_filter, restrictTo, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < j
    · simp [hi, Nat.not_le_of_lt hi]
    · simp [hi, Nat.le_of_not_gt hi]
  unfold prefixDegree
  omega

theorem standard_restrict {J : Set (Mono m)} (hJ : SquareStaircase J)
    {v : Mono m} (hv : v ∉ J) (j : ℕ) : restrictTo j v ∉ J := by
  intro h
  apply hv (hJ.1 _ h v _)
  intro i
  by_cases hi : i.val < j <;> simp [restrictTo, hi]

/-- The last nonempty degree of each prefix staircase, expressed using the
    maximum over restrictions of all the standard monomials. -/
noncomputable def cutoff (J : Set (Mono m)) (j : ℕ) : ℕ :=
  (allStandard J).sup (fun v => prefixDegree v j)

theorem cutoff_witnessed {J : Set (Mono m)} (hJ : SquareStaircase J) :
    Witnessed J (cutoff J) := by
  intro i
  have hpos : 0 < (standardSlice J 0).card := by rw [hJ.2.2]; simp
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  have ha' : a ∈ allStandard J := (mem_allStandard hJ).2 (mem_filter.mp ha).2
  obtain ⟨s, hs, hD⟩ := Finset.exists_mem_eq_sup (allStandard J) ⟨a, ha'⟩ (fun v => prefixDegree v i.val)
  refine ⟨restrictTo i.val s, standard_restrict hJ ((mem_allStandard hJ).1 hs) _, ?_, ?_⟩
  · intro k hk; simp [restrictTo, Nat.not_lt.mpr hk]
  · rw [restrict_degree]; exact hD.le

theorem prefix_add (v w : Mono m) (j : ℕ) :
    prefixDegree (v+w) j = prefixDegree v j + prefixDegree w j := by
  have hd : (v+w).deg = v.deg + w.deg := by simp [Mono.deg, Finset.sum_add_distrib]
  have hs : (v+w).suffix j = v.suffix j + w.suffix j := suffix_add _ _ _
  have := v.suffix_le_deg j
  have := w.suffix_le_deg j
  simp only [prefixDegree, hd, hs]
  omega

theorem standard_prefix_bound {J : Set (Mono m)} (hJ : SquareStaircase J)
    {s : Mono m} (hs : s ∉ J) (j : ℕ) : prefixDegree s j ≤ cutoff J j :=
  Finset.le_sup (f := fun v => prefixDegree v j) ((mem_allStandard hJ).2 hs)

theorem seed_in_envelope {J : Set (Mono m)} (hJ : SquareStaircase J)
    {d : ℕ} {M : Mono m} (hd : 3 ≤ d) (hs : Seed J d M) :
    Envelope (cutoff J) 2 M := by
  rcases hs with h | ⟨g, hg, he, i, _, _, _, rfl⟩
  · omega
  let s := g.trunc (g.deg-1)
  have hsd : s.deg = g.deg-1 := by simp [s]
  have hne : s ≠ g := by intro eq; rw [eq] at hsd; omega
  have hstd : s ∉ J := fun hj => hne (hg.2 s hj (trunc_le _ _))
  intro j _
  have hb := standard_prefix_bound hJ hstd j
  change prefixDegree (g.trunc (g.deg - 1)) j ≤ _ at hb
  rw [prefix_trunc] at hb
  let xi : Mono m := fun a => if a = i then 1 else 0
  have hxi : xi.deg = 1 := by simp [xi, Mono.deg]
  have hx : prefixDegree xi j ≤ 1 := by unfold prefixDegree; omega
  change prefixDegree (g + xi) j ≤ _
  rw [prefix_add]
  omega

/-- The unconditional counting and seed results isolate the required
    reachability inclusion. The inclusion is an explicit premise here. -/
theorem width_of_reach_envelope {m d : ℕ} {J : Set (Mono (m+1))}
    (hJ : SquareStaircase J) (hd : 2 ≤ d)
    (hin : ∀ M, Reach J d M → Envelope (cutoff J) 2 M) :
    (reachableSlice J d).card < (m+2).choose 2 * 2^(m+1) := by
  apply lt_of_le_of_lt _ (square_envelope_two hJ (cutoff_witnessed hJ) hd)
  apply card_le_card
  intro v hv
  have hr := mem_reachableSlice.mp hv
  exact mem_filter.mpr ⟨mem_degSlice.mpr (reach_degree hr), hin v hr⟩

theorem reachable_empty_beyond {m d : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hd : m+2 < d) : reachableSlice J d = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨_, hs, _⟩ := reach_below_seed (mem_reachableSlice.mp hv)
  rcases hs with h | ⟨g, hg, gd, _, _, _, _, _⟩
  · omega
  let s := g.trunc (g.deg-1)
  have hdeg : s.deg = g.deg-1 := by simp [s]
  have hne : s ≠ g := by intro h; rw [h] at hdeg; omega
  have hs : s ∉ J := fun h => hne (hg.2 s h (trunc_le _ _))
  obtain ⟨e, he, hmem⟩ := Finset.mem_biUnion.mp ((mem_allStandard hJ).2 hs)
  have heq := mem_degSlice.mp (Finset.mem_filter.mp hmem).1
  have := Finset.mem_range.mp he
  omega

theorem width_quadrics {m : ℕ} (J : Set (Mono m)) (hm : 2 ≤ m) :
    (reachableSlice J 2).card < (m+1).choose 2 * 2^m := by
  rw [reachable_quadrics, card_degSlice]
  have h : m+2-1 = m+1 := by omega
  rw [h]
  exact lt_mul_of_one_lt_right (Nat.choose_pos (by omega)) (one_lt_pow₀ (by decide) (by omega))

/-- The only remaining range of the uniform width bound is inside the
    regularity range and above degree two. -/
theorem squareMQWidth_of_inclusion
    (hin : ∀ (n d : ℕ) (J : Set (Mono (n+1))), 2 ≤ n+1 → SquareStaircase J →
      3 ≤ d → d ≤ n+3 → ∀ M, Reach J d M → Envelope (cutoff J) 2 M) :
    SquareMQWidth := by
  intro m hm J hJ d hd
  obtain _ | n := m
  · omega
  by_cases h2 : d = 2
  · subst d; exact width_quadrics J hm
  by_cases hlarge : n+3 < d
  · rw [reachable_empty_beyond hJ hlarge, Finset.card_empty]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)
  · exact width_of_reach_envelope hJ hd (hin n d J hm hJ (by omega) (by omega))

end F4Support.SquareMQ
