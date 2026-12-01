import F4Proofs.Ranks.T10Certificate
import F4Proofs.Ranks.ExponentPairs

namespace F4Support.SquareMQ

open Finset Mono
open scoped Classical

/-- The enclosing rank is the first rank of the lower degree block plus
    the rank inside it, and is strictly below the next block. -/
private theorem rank_block {m j : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1 ≤ m) {v : Mono m} (hs : v ∉ J) :
    let p := prefixDegree v j
    (potential J v (j+1) : ℝ) = precedingHeight J (j+1) p + potential J v j ∧
    (potential J v (j+1) : ℝ) < prefixHeight J (j+1) p := by
  dsimp only
  constructor
  · simp only [potential, Nat.cast_add, precedingHeight, prefixHeight]
    split <;> simp_all
  · have low := standard_restrict hJ hs j
    have cap := (standard_iff_rank_windows hJ _).mp low (j+1) hj
    have same := potential_congr (j := j+1) J (fun a ha => restrict_prefix (by omega : a ≤ j) v)
    rw [same, prefix_full (inLevel_mono (Nat.le_succ j) (restrict_level j v)), restrict_degree] at cap
    unfold prefixHeight
    exact_mod_cast cap

/-- The two prefix-degree comparisons forced by g ≤ x₁w in grevlex when
    deg(g)=deg(w)+1. An equality at the upper prefix permits comparison
    one variable further down. -/
private theorem prefix_bounds_of_x1 {n l : ℕ} (hl : l+3 < n+1) {g w : Mono (n+1)}
    (gl : inLevel (l+3) g) (wl : inLevel (l+3) w) (deg : g.deg=w.deg+1)
    (ord : dle g (w+firstPower n 1)) :
    prefixDegree g (l+2) ≤ prefixDegree w (l+2)+1 ∧
    (prefixDegree g (l+2) = prefixDegree w (l+2)+1 →
      prefixDegree g (l+1) ≤ prefixDegree w (l+1)+1) := by
  let i : Fin (n+1) := ⟨l+2,by omega⟩
  let k : Fin (n+1) := ⟨l+1,by omega⟩
  have hi : i ≠ 0 := by intro eq; have := congrArg Fin.val eq; change l+2=0 at this; omega
  have hk : k ≠ 0 := by intro eq; have := congrArg Fin.val eq; change l+1=0 at this; omega
  have level : inLevel (l+3) (w+firstPower n 1) := by
    intro a ha
    have ne : a ≠ 0 := by intro e; subst a; change l+3 ≤ 0 at ha; omega
    simp [firstPower,wl a ha,ne]
  have sumDeg : g.deg = (w+firstPower n 1).deg := by
    exact deg.trans (deg_timesVar (0 : Fin (n+1)) w).symm
  have pair : ExpPairLE ((w+firstPower n 1) i,(w+firstPower n 1) k) (g i,g k) := by
    rcases ord with lt | eq
    · exact pair_of_descent (i := i) (l := k) rfl gl level sumDeg lt
    · rw [eq]; exact ⟨le_rfl, fun _ => le_rfl⟩
  change w i + firstPower n 1 i ≤ g i ∧
    (w i + firstPower n 1 i = g i → w k + firstPower n 1 k ≤ g k) at pair
  simp only [firstPower, if_neg hi, if_neg hk, Nat.add_zero] at pair
  have split₁ (v : Mono (n+1)) (lev : inLevel (l+3) v) :
      v.deg = prefixDegree v (l+2) + v i := by
    simpa only [← prefix_full lev] using prefix_at_successor v i
  have split₂ (v : Mono (n+1)) : prefixDegree v (l+2) = prefixDegree v (l+1) + v k :=
    prefix_at_successor v k
  obtain ⟨top,second⟩ := pair
  have := split₁ g gl
  have := split₁ w wl
  have := split₂ g
  have := split₂ w
  constructor
  · omega
  · intro tie
    have := second (by omega)
    omega

/-- T1-Plus(2). Under the crossing inequalities defining q=r*(y),
    (6.1b) excludes the grevlex comparison with x₁ times the witness.
    The head prefix g and old witness w are standard; x₁w may be in J. -/
theorem config_two_blocked {n l q Y Z : ℕ} {J : Set (Mono (n+1))} (hJ : SquareStaircase J)
    (hl : l+3 < n+1) {g w : Mono (n+1)} (gs : g ∉ J) (ws : w ∉ J)
    (gl : inLevel (l+3) g) (wl : inLevel (l+3) w) (deg : g.deg=w.deg+1)
    (head : Y ≤ potential J g (l+3)) (witness : potential J w (l+3)+1=Z)
    (hq : 2 ≤ q) (cap : q ≤ cutoff J (l+2))
    (left : prefixHeight J (l+3) (q-1) < Y) (right : (Y:ℝ) ≤ prefixHeight J (l+3) q)
    (block : ∀ b ≤ min (q-1) (cutoff J (l+1)), clippedRankRatio J l (q-1) b ≤ (Y:ℝ)/Z) :
    ¬ dle g (w+firstPower n 1) := by
  intro order
  obtain ⟨s,rfl⟩ : ∃ s, q=s+2 := ⟨q-2,by omega⟩
  let H := prefixHeight J (l+3)
  let B := prefixHeight J (l+2)
  let p := prefixDegree g (l+2)
  let z := prefixDegree w (l+2)
  let a := prefixDegree g (l+1)
  let b := prefixDegree w (l+1)
  have Hcap : s+2 ≤ cutoff J (l+3) := (prefix_nonempty_iff_le_cutoff hJ ⟨l+3,hl⟩ _).1
    (prefix_nonempty_up_level (by omega : l+2 ≤ l+3) ((prefix_nonempty_iff_le_cutoff hJ ⟨l+2,by omega⟩ _).2 cap))
  have Hpos (d : ℕ) (hd : d ≤ s+2) : 0 < H d := prefixHeight_pos hJ hl (hd.trans Hcap)
  have Yle : (Y:ℝ) ≤ potential J g (l+3) := by exact_mod_cast head
  have Zrank : (potential J w (l+3) : ℝ)+1=Z := by exact_mod_cast witness
  have Zpos : (0:ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have ⟨gRank,gTop⟩ := rank_block hJ (j := l+2) (by omega) gs
  have ⟨wRank,_⟩ := rank_block hJ (j := l+2) (by omega) ws
  have ⟨wLow,_⟩ := rank_block hJ (j := l+1) (by omega) ws
  have gLow := (rank_block hJ (j := l+1) (by omega) gs).2
  change H (s+1) < Y at left
  change (Y:ℝ) ≤ H (s+2) at right
  change (potential J g (l+3) : ℝ) < H p at gTop
  have pq : s+2 ≤ p := by
    by_contra! small
    have cmp : H p ≤ H (s+1) := prefixHeight_mono_before_peak hJ (by omega : l+2 < n+1) (by omega) (by omega)
    linarith
  obtain ⟨first,second⟩ := prefix_bounds_of_x1 hl gl wl deg order
  change p ≤ z+1 at first
  change p = z+1 → a ≤ b+1 at second
  by_cases late : s+2 ≤ z
  · have zcap := standard_prefix_bound hJ ws (l+2)
    change z ≤ cutoff J (l+2) at zcap
    have cmp : H (s+1) ≤ H (z-1) := prefixHeight_mono_before_peak hJ (by omega : l+2 < n+1) (by omega) (by omega)
    change (potential J w (l+3) : ℝ) = precedingHeight J (l+3) z + _ at wRank
    rw [precedingHeight, if_neg (by omega)] at wRank
    change (potential J w (l+3) : ℝ) = H (z-1) + _ at wRank
    have hZ : H (s+1) < Z := by linarith [Nat.cast_nonneg (α := ℝ) (potential J w (l+2))]
    have smaller : (Y:ℝ)/Z < H (s+2)/H (s+1) :=
      (div_le_div_of_nonneg_right right Zpos.le).trans_lt
        (div_lt_div_of_pos_left (Hpos _ le_rfl) (Hpos _ (by omega)) hZ)
    have decrease : H (s+2)/H (s+1) < H (s+1)/H s := prefixRatio_succ_lt hJ hl cap
    have base : H (s+1)/H s ≤ clippedRankRatio J l (s+1) 0 := by
      simp only [clippedRankRatio, precedingHeight, Nat.succ_ne_zero, Nat.add_one_sub_one,
        if_false, if_true, add_zero]
      apply div_le_div_of_nonneg_right _ (Hpos s (by omega)).le
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact (not_lt_of_ge (block 0 (Nat.zero_le _))) (smaller.trans (decrease.trans_le base))
  · have pEq : p=s+2 := by omega
    have zEq : z=s+1 := by omega
    have upper := second (by omega)
    have acap : a ≤ cutoff J (l+1) := standard_prefix_bound hJ gs _
    have bcap : b ≤ cutoff J (l+1) := standard_prefix_bound hJ ws _
    have bz : b ≤ z := prefix_mono w (by omega : l+1 ≤ l+2)
    have bdom : b ≤ min (s+1) (cutoff J (l+1)) := by omega
    let clipped := min (b+1) (cutoff J (l+1))
    have cmp : B a ≤ B clipped :=
      prefixHeight_mono_before_peak hJ (by omega : l+1 < n+1)
        (by dsimp [clipped]; omega) (min_le_right _ _)
    change (potential J g (l+3) : ℝ) = precedingHeight J (l+3) p + _ at gRank
    change (potential J w (l+3) : ℝ) = precedingHeight J (l+3) z + _ at wRank
    simp only [pEq,zEq,precedingHeight,Nat.succ_ne_zero,if_false,Nat.add_one_sub_one] at gRank wRank
    change (potential J g (l+2) : ℝ) < B a at gLow
    change (potential J w (l+2) : ℝ) = precedingHeight J (l+2) b + _ at wLow
    have hnum : (Y:ℝ) < H (s+1) + B clipped := by
      change (potential J g (l+3) : ℝ) = H (s+1) + _ at gRank
      linarith only [Yle,gRank,gLow,cmp]
    have hden : H s + precedingHeight J (l+2) b ≤ Z := by
      change (potential J w (l+3) : ℝ) = H s + _ at wRank
      linarith only [wRank,wLow,Zrank,Nat.cast_nonneg (α := ℝ) (potential J w (l+1))]
    have positive := add_pos_of_pos_of_nonneg (Hpos s (by omega)) (precedingHeight_nonneg J (l+2) b)
    have small : (Y:ℝ)/Z < clippedRankRatio J l (s+1) b := by
      change _ < (H (s+1)+B clipped)/(H s+precedingHeight J (l+2) b)
      exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) positive hden).trans_lt
        (div_lt_div_of_pos_right hnum positive)
    exact (not_lt_of_ge (block b bdom)) small

theorem keep_pos {m : ℕ} {J : Set (Mono m)} {i : Fin m} {e : ℕ}
    (pos : (prefixSlice J (i.val+1) e).Nonempty) : 0 < keepAt J i e := by
  dsimp only [keepAt]
  split
  · simpa using card_pos.mpr pos
  · rename_i nz
    apply Nat.sub_pos_of_lt
    by_contra! early
    have le : mirrorIndex J i e ≤ mirrorIndex J i e-1 := Nat.find_min' _ early
    omega

/-- Inequality (6.1b) excludes an actual boundary generator below
    the decoded Config II witness. The head is taken at its threshold;
    q is specified by the two height comparisons of (2.3). -/
theorem boundary_generator_excluded_of_rank_ratios {n : ℕ} {J : Set (Mono (n+1))} (hJ : SquareStaircase J)
    {i : Fin (n+1)} (hi : i.val+1 < n+1) (span : cutoff J i.val+2 ≤ cutoff J (i.val+1))
    {g : Mono (n+1)} (hg : Minimal J g) (gl : inLevel (i.val+1) g) (hp : 0 < g i)
    (hit : g i = thresholdAt J i g.deg) {eZ q : ℕ}
    (zcap : eZ ≤ cutoff J (i.val+1))
    (degrees : mirrorIndex J i g.deg = mirrorIndex J i eZ+1)
    (hq : 2 ≤ q) (cap : q ≤ cutoff J (i.val-1))
    (left : prefixHeight J i.val (q-1) < keepAt J i g.deg)
    (right : (keepAt J i g.deg : ℝ) ≤ prefixHeight J i.val q)
    (block : ∀ b ≤ min (q-1) (cutoff J (i.val-2)), clippedRankRatio J (i.val-3) (q-1) b ≤
      (keepAt J i g.deg : ℝ)/keepAt J i eZ) :
    ¬ dle (restrictTo i.val g)
      (unrankPrefix (n+1) i.val (mirrorIndex J i eZ) (keepAt J i eZ-1) + firstPower n 1) := by
  let l := i.val-3
  have deep := (t10_prefix_indices hJ hi span).1
  have e₁ : l+1=i.val-2 := by dsimp [l]; omega
  have e₂ : l+2=i.val-1 := by dsimp [l]; omega
  have e₃ : l+3=i.val := by dsimp [l]; omega
  let G := restrictTo i.val g
  have gs : G ∉ J := by
    intro bad
    have le : G ≤ g := by intro a; by_cases h : a.val < i.val <;> simp [G,restrictTo,h]
    have eq := congrFun (hg.2 G bad le) i
    simp [G,restrictTo] at eq
    omega
  have rankG := generator_boundary_rank hJ gl hg hp hit
  have same : potential J G i.val = potential J g i.val :=
    potential_congr J (fun _ h => restrict_prefix h.le g)
  rw [← same] at rankG
  have pos := (prefix_nonempty_iff_le_cutoff hJ ⟨i.val+1,hi⟩ eZ).2 zcap
  have keep := keep_pos pos
  obtain ⟨u,⟨um,ur⟩,_⟩ := unique_boundary_witness hJ i eZ pos
  obtain ⟨ud,us,ul⟩ := mem_prefixSlice.mp um
  have room := rank_lt_card ul us
  rw [rank_eq_potential hJ i.isLt.le u ul us, ur, ud] at room
  obtain ⟨wm,wr⟩ := unrankPrefix_spec hJ i.isLt room
  obtain ⟨wd,ws,wl⟩ := mem_prefixSlice.mp wm
  have gd : G.deg = mirrorIndex J i g.deg :=
    (restrict_degree _ _).trans (boundary_prefix_degree gl hit)
  apply config_two_blocked (l := l) (q := q) (Y := keepAt J i g.deg) (Z := keepAt J i eZ)
    hJ (by omega) gs ws (e₃ ▸ restrict_level i.val g) (e₃ ▸ wl)
    (gd.trans (degrees.trans (congrArg (·+1) wd.symm))) (e₃ ▸ rankG)
  · rw [e₃,wr]; omega
  · exact hq
  · rwa [e₂]
  · rwa [e₃]
  · rwa [e₃]
  · intro b hb
    exact block b (e₁ ▸ hb)

private theorem equal_exponent_path_degree {m : ℕ} {J : Set (Mono m)} {i : Fin m} {M N : Mono m}
    (path : Relation.ReflTransGen (EqualExponentStep J i) M N) :
    prefixDegree N i.val = prefixDegree M i.val := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨g,t,c,rfl,rfl,gl,tl,ht,same⟩ := step
    rw [← ih, prefix_add, prefix_add]
    rcases ht with rfl | ⟨deg,_,_⟩
    · rfl
    have a := prefix_at_successor g i
    have b := prefix_at_successor t i
    rw [prefix_full gl] at a
    rw [prefix_full tl] at b
    omega

/-- Section 6.2 on an actual Config II witness path. The old multiplier
    has one lower factor; the new head's cofactor has none. The equality
    of mirror degrees follows from the path and the two boundary hits. -/
theorem boundary_path_excluded_of_t10 {n : ℕ} {J : Set (Mono (n+1))} (hJ : SquareStaircase J)
    {i : Fin (n+1)} (hi : i.val+1 < n+1) (span : cutoff J i.val+2 ≤ cutoff J (i.val+1))
    {g t c head u : Mono (n+1)} (tail : Tail J g t) (ne : t ≠ g) (out : ¬ inLevel (i.val+1) t)
    (tailHit : t i = thresholdAt J i (prefixDegree t (i.val+1)))
    (hg : Minimal J head) (hl : inLevel (i.val+1) head) (hp : 0 < head i)
    (headHit : head i = thresholdAt J i head.deg) (headCap : head.deg ≤ cutoff J (i.val+1))
    (oldFactor : prefixDegree c i.val = 1) (newFactor : prefixDegree u i.val = 0)
    {q : ℕ} (hq : 2 ≤ q) (cap : q ≤ cutoff J (i.val-1))
    (left : prefixHeight J i.val (q-1) < keepAt J i head.deg)
    (right : (keepAt J i head.deg : ℝ) ≤ prefixHeight J i.val q)
    (check : checkT10At (n+1) ((n+1)-(i.val+1)) head.deg (prefixDegree t (i.val+1)) (q-1) = true) :
    ¬ Relation.ReflTransGen (EqualExponentStep J i) (t+c) (head+u) := by
  intro path
  let z := prefixDegree t (i.val+1)
  let t' := restrictTo (i.val+1) t
  have st := standard_of_tail_outside hJ out tail ne
  have zcap : z ≤ cutoff J (i.val+1) :=
    (prefix_nonempty_iff_le_cutoff hJ ⟨i.val+1,hi⟩ z).1
      ⟨t',mem_prefixSlice.mpr ⟨restrict_degree _ _,st,restrict_level _ _⟩⟩
  have teq : t' i = thresholdAt J i t'.deg := by simpa [t',restrictTo,restrict_degree] using tailHit
  have td := boundary_prefix_degree (restrict_level (i.val+1) t) teq
  rw [restrict_prefix (Nat.le_succ _) t, restrict_degree] at td
  have gd := boundary_prefix_degree hl headHit
  have same := equal_exponent_path_degree path
  rw [prefix_add, prefix_add, gd, td, oldFactor, newFactor, Nat.add_zero] at same
  have excl := boundary_generator_excluded_of_rank_ratios hJ hi span hg hl hp headHit zcap same hq cap
    left right (fun b hb => (checkT10At_sound hJ hi span headCap zcap (by omega : 1 ≤ q-1)
      (by omega : q-1 ≤ cutoff J (i.val-1)) check b hb).le)
  have upper := boundary_path_upper hJ tail ne out tailHit path
  have empty : restrictTo i.val u = 0 := by
    funext a
    have zero := (restrict_degree i.val u).trans newFactor
    have le : restrictTo i.val u a ≤ (restrictTo i.val u).deg :=
      single_le_sum (fun x _ => Nat.zero_le (restrictTo i.val u x)) (mem_univ a)
    exact Nat.eq_zero_of_le_zero (zero ▸ le)
  rw [restrict_add, empty, add_zero, oldFactor] at upper
  exact excl upper

end F4Support.SquareMQ
