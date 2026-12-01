import F4Proofs.Ranks.BoundaryRank

namespace F4Support.SquareMQ
open Mono Finset
open scoped Classical
variable {m : ℕ}

theorem rank_positions {J : Set (Mono m)} (hJ : SquareStaircase J) {j d : ℕ}
    (hj : j ≤ m) (n : ℕ) (hn : n < (prefixSlice J j d).card) :
    ∃! v, v ∈ prefixSlice J j d ∧ potential J v j = n := by
  let A := prefixSlice J j d
  let R := fun v : Mono m => (A.filter (fun w => dlt w v)).card
  have rank {v} (h : v ∈ A) : R v = potential J v j := by
    obtain ⟨hd, hs, hl⟩ := mem_prefixSlice.mp h
    have eq := rank_eq_potential hJ hj v hl hs
    simpa only [R, A, predecessors, hd] using eq
  have strict {v w} (hv : v ∈ A) (ho : dlt v w) : R v < R w := by
    apply card_lt_card
    have inc : A.filter (fun a => dlt a v) ⊆ A.filter (fun a => dlt a w) := by
      intro a h
      obtain ⟨ha, hlt⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨ha, dlt_trans hlt ho⟩
    apply (ssubset_iff_of_subset inc).2
    exact ⟨v, mem_filter.mpr ⟨hv, ho⟩, fun h => dlt_irrefl _ (mem_filter.mp h).2⟩
  have inj : Set.InjOn R A := by
    intro v hv w hw h
    have hd := (mem_prefixSlice.mp hv).1.trans (mem_prefixSlice.mp hw).1.symm
    rcases dlt_trichotomy hd with o | eq | o
    · exact False.elim ((Nat.ne_of_lt (strict hv o)) h)
    · exact eq
    · exact False.elim ((Nat.ne_of_lt (strict hw o)) h.symm)
  have eq : A.image R = range A.card := by
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hr
      apply mem_range.mpr
      apply card_lt_card
      apply (ssubset_iff_of_subset (filter_subset _ _)).2
      exact ⟨v, hv, fun h => dlt_irrefl _ (mem_filter.mp h).2⟩
    · rw [card_range, card_image_of_injOn inj]
  have mem : n ∈ A.image R := eq ▸ mem_range.mpr hn
  obtain ⟨v, hv, hvn⟩ := mem_image.mp mem
  exact ⟨v, ⟨hv, (rank hv).symm.trans hvn⟩, fun w hw =>
    inj hw.1 hv ((rank hw.1).trans (hw.2.trans hvn.symm))⟩

/-- Every positive boundary height yields the unique grevlex witness in
    the preceding prefix of degree p, including p=0. -/
theorem unique_boundary_witness {J : Set (Mono m)} (hJ : SquareStaircase J)
    (k : Fin m) (e : ℕ) (pos : (prefixSlice J (k.val+1) e).Nonempty) :
    ∃! s, s ∈ prefixSlice J k.val (mirrorIndex J k e) ∧
      potential J s k.val = keepAt J k e - 1 := by
  have he := card_pos.mpr pos
  have hm := height_at_mirror J k e
  apply rank_positions hJ k.isLt.le
  generalize hp : mirrorIndex J k e = p at *
  cases p with
  | zero =>
    have actual (j : ℕ) (hj : j ≤ m) : (prefixSlice J j 0).card = 1 := by
      rw [prefixHilbert_computed hJ (m-j) j (by omega)]
      cases m-j with
      | zero => simp [iteratedHilbert]
      | succ r => rfl
    rw [actual _ (by omega)] at hm ⊢
    simp [keepAt, hp]; omega
  | succ p =>
    have hlt : (prefixSlice J (k.val+1) p).card < (prefixSlice J (k.val+1) e).card := by
      by_contra! cmp
      have h : mirrorIndex J k e ≤ p := Nat.find_min' _ cmp
      omega
    rw [hilbert_prefix_difference hJ k p]
    simp [keepAt, hp]; omega

theorem restrict_add (j : ℕ) (u v : Mono m) :
    restrictTo j (u+v) = restrictTo j u + restrictTo j v := by
  funext i
  by_cases hi : i.val < j <;> simp [restrictTo, hi]

/-- Steps 2.4 and 2.5 at unchanged degree and exponent. Every old grevlex
    witness W still bounds the lower prefix, including an ideal monomial. -/
theorem preserve_prefix_witness {J : Set (Mono m)} {i : Fin m} {g t q W : Mono m}
    (gl : inLevel (i.val+1) g) (tl : inLevel (i.val+1) t)
    (ht : Tail J g t) (same : t i = g i)
    (old : dle (restrictTo i.val (g+q)) W) : dle (restrictTo i.val (t+q)) W := by
  rcases ht with rfl | ⟨_,ord,_⟩
  · exact old
  have split (v : Mono m) (level : inLevel (i.val+1) v) :
      restrictTo i.val v + (fun k => if k = i then v i else 0) = v := by
    funext k
    by_cases eq : k = i
    · subst k; simp [restrictTo]
    · by_cases low : k.val < i.val
      · simp [restrictTo, low, eq]
      · have ne : k.val ≠ i.val := fun h => eq (Fin.ext h)
        simp [restrictTo, low, eq, level k (by omega)]
  have ot : dlt (restrictTo i.val t) (restrictTo i.val g) := by
    apply (dlt_add_iff (v := fun k => if k = i then g i else 0)).mp
    change dlt (restrictTo i.val t + (fun k => if k = i then g i else 0))
      (restrictTo i.val g + (fun k => if k = i then g i else 0))
    rw [split g gl, ← same, split t tl]
    exact ord
  rw [restrict_add] at old ⊢
  exact dle_trans ((dle_add_iff).2 (Or.inl ot)) old

/-- At the equality side of Corollary 2a a standard tail supplies the
    boundary witness of its own degree. The same cofactor can be attached
    on both sides, even if the resulting product is in the ideal. -/
theorem tail_boundary_witness {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) {t : Mono m} (level : inLevel (i.val+1) t) (hs : t ∉ J)
    (eq : t i = thresholdAt J i t.deg) (q : Mono m) :
    ∃ w ∈ prefixSlice J i.val (mirrorIndex J i t.deg),
      potential J w i.val = keepAt J i t.deg - 1 ∧
      dle (restrictTo i.val (t+q)) (w + restrictTo i.val q) := by
  obtain ⟨w,⟨wm,rank⟩,unique⟩ := unique_boundary_witness hJ i t.deg
    ⟨t, mem_prefixSlice.mpr ⟨rfl,hs,level⟩⟩
  refine ⟨w,wm,rank,?_⟩
  rw [restrict_add]
  apply (dle_add_iff (v := restrictTo i.val q)).2
  let u := restrictTo i.val t
  have um : u ∈ prefixSlice J i.val (mirrorIndex J i t.deg) := mem_prefixSlice.mpr
    ⟨(restrict_degree _ _).trans (boundary_prefix_degree level eq), standard_restrict hJ hs _,
      restrict_level _ _⟩
  have ⟨ud,us,ul⟩ := mem_prefixSlice.mp um
  have ⟨wd,ws,wl⟩ := mem_prefixSlice.mp wm
  have ur := standard_boundary_rank hJ level hs eq
  have same : potential J u i.val = potential J t i.val :=
    potential_congr J (fun j hj => restrict_prefix hj.le t)
  rcases dlt_trichotomy (ud.trans wd.symm) with lt | rfl | gt
  · exact Or.inl lt
  · exact dle_refl _
  · have cmp : (predecessors J i.val w).card ≤ (predecessors J i.val u).card := by
      apply card_le_card
      intro s mem
      obtain ⟨sm,so⟩ := mem_filter.mp mem
      exact mem_filter.mpr ⟨(wd.trans ud.symm) ▸ sm, dlt_trans so gt⟩
    rw [rank_eq_potential hJ i.isLt.le w wl ws, rank_eq_potential hJ i.isLt.le u ul us] at cmp
    exact Or.inr (unique u ⟨um, by omega⟩)

end F4Support.SquareMQ
