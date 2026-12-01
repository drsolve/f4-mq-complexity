import F4Proofs.Ranks.LargeRanks
import F4Proofs.Width.VerifiedWidth
import F4Proofs.Finite.Checks.MiddleCells

namespace F4Support.SquareMQ

/-- All middle-order decreasing triggers supply the rank certificate on the
actual row; the grid includes both values of the truncated integer offset. -/
theorem middleDecreasingRanks_large {n k : ℕ} {J : Set (Mono (n+1))} (hJ : SquareStaircase J)
    (i : Fin (n+1)) (hk : 0<k) (order : i.val+1+k=n+1) (large : 5000 ≤ n+1)
    (span : cutoff J i.val+2 ≤ cutoff J (i.val+1)) {r : ℕ → ℝ} (R : MirrorRootSystem (n+1) k r)
    {p : ℝ} (P : HeightPeak (smoothHeight (n+1) k) (r 0) p) :
    MiddleDecreasingRanks J i k (mirrorRowError J i (mirrorDisplacement R hk P)) := by
  intro lower upper y z a b hy zy az cap dec one two _ _ gap hb by' trig
  let m := n+1
  let v := mirrorIndex J i y
  let D := cutoff J i.val
  let κ := mirrorRowError J i (mirrorDisplacement R hk P)
  have hi : i.val+1<m := by dsimp [m]; omega
  have pm : (0:ℝ)<m := by exact_mod_cast (by dsimp [m]; omega : 0<m)
  have mp : (5000:ℝ) ≤ m := by exact_mod_cast large
  have drop : v+2 ≤ D := configTwo_index_drop hJ i hi hy zy az cap one two hb by' trig
  have samp := actual_mirror_samples hJ i hi order span R hk P (mirrorDisplacement_strictConvex hJ i hk order span R P)
  have pk : 0 < κ z := samp.pos z (by omega) (by omega)
  have low : (1/2:ℝ) ≤ κ y := by change (1:ℝ)/2 < κ y-κ z at gap; linarith
  have cellCover : DecCell.RowCover (1/2000) (3/250) (1/2) 1 (min 3 (D-v)) := by
    rcases (by omega : min 3 (D-v)=2 ∨ min 3 (D-v)=3) with eq | eq
    · rw [eq]; exact M4bReplay.cover_2
    · rw [eq]; exact M4bReplay.cover_3
  have smallK : m ≤ 2000*k := by dsimp [m]; omega
  have largeK : 250*k ≤ 3*m := by dsimp [m]; omega
  have xlo : (1/2000:ℝ) ≤ (k:ℝ)/m := by
    apply (le_div_iff₀ pm).2
    have t : (m:ℝ) ≤ 2000*(k:ℝ) := by exact_mod_cast smallK
    linarith
  have xhi : (k:ℝ)/m ≤ 3/250 := by
    apply (div_le_iff₀ pm).2
    have t : 250*(k:ℝ) ≤ 3*(m:ℝ) := by exact_mod_cast largeK
    linarith
  obtain ⟨c,o,g,w,ok,rows,grp,lc,hc,bot,top⟩ := cellCover ((k:ℝ)/m) (κ y)
    (by push_cast; exact xlo) (by push_cast; exact xhi) (by push_cast; exact low)
    (by push_cast; exact samp.rounded y hy (by omega))
  have coeffL : (m:ℝ)*c.lo ≤ k := by linarith only [(le_div_iff₀ pm).mp lc]
  have coeffH : (k:ℝ) ≤ m*((c.hi:ℝ)-c.eps) := by linarith only [(div_le_iff₀ pm).mp hc]
  obtain ⟨deg,room,ur,peak,four⟩ := c.row_bounds rows hJ i hk order large largeK span coeffL coeffH dec drop grp
  have eps : c.eps=1/5000 := by
    simp only [DecCell.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1.2.2.2.1
  have scale : 1 ≤ (m:ℝ)*c.eps := by rw [eps]; push_cast; linarith
  have vi : 2 ≤ v := by
    have bd (d : ℕ) : mirrorIndex J i d ≤ d := Nat.find_min' _ le_rfl
    dsimp [v]; unfold thresholdAt at one two; have := bd y; have := bd z; have := bd a; omega
  apply c.sound ok hJ i hk order span R P hy zy az cap one two hb by' vi large
    (by exact_mod_cast coeffL.trans (by exact_mod_cast Nat.le_succ k : (k:ℝ) ≤ (k+1:ℕ)))
    (by exact_mod_cast (show ((k+1:ℕ):ℝ) ≤ (m:ℝ)*c.hi by push_cast; linarith only [coeffH,scale]))
    (by exact_mod_cast deg) room grp ur peak four trig gap bot top

/-- L2 in every dimension at least 5000, with only the hypotheses on the
staircase, the order, the span and the smooth objects identifying the row. -/
theorem exceptionalRanks_large {n k : ℕ} {J : Set (Mono (n+1))} (hJ : SquareStaircase J)
    (i : Fin (n+1)) (hk : 0<k) (order : i.val+1+k=n+1) (large : 5000 ≤ n+1)
    (span : cutoff J i.val+2 ≤ cutoff J (i.val+1)) {r : ℕ → ℝ} (R : MirrorRootSystem (n+1) k r)
    {p : ℝ} (P : HeightPeak (smoothHeight (n+1) k) (r 0) p) :
    ExceptionalRanks J i (mirrorRowError J i (mirrorDisplacement R hk P)) :=
  exceptionalRanks_large_of_middle hJ i hk order large span R P
    (middleDecreasingRanks_large hJ i hk order large span R P)

/-- Width in one dimension from the exceptional ranks of its actual rows. -/
theorem width_of_exceptional_ranks_at {n : ℕ} (two : 2 ≤ n+1)
    {J : Set (Mono (n+1))} (hJ : SquareStaircase J)
    (ranks : ∀ (i : Fin (n+1)) (k : ℕ) (hk : 0 < k), i.val+1+k=n+1 →
      cutoff J i.val+2 ≤ cutoff J (i.val+1) →
      ∀ {r : ℕ → ℝ} (R : MirrorRootSystem (n+1) k r) {p : ℝ}
        (P : HeightPeak (smoothHeight (n+1) k) (r 0) p),
        ExceptionalRanks J i (mirrorRowError J i (mirrorDisplacement R hk P))) (d : ℕ) :
    (reachableSlice J d).card < (n+1+1).choose 2 * 2^(n+1) := by
  by_cases hd : d<2
  · exact width_below_two two J d hd
  by_cases quad : d=2
  · subst d; exact width_quadrics J two
  by_cases over : n+3<d
  · rw [reachable_empty_beyond hJ over,Finset.card_empty]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)
  classical
  have row (i : Fin (n+1)) : ∃ κ : ℕ → ℝ, i.val+1<n+1 →
      cutoff J i.val+2 ≤ cutoff J (i.val+1) →
      MirrorSamples (cutoff J i.val) (cutoff J (i.val+1)) (thresholdAt J i) κ ∧ ExceptionalRanks J i κ := by
    by_cases hi : i.val+1<n+1
    · let k := n+1-(i.val+1)
      have hk : 0<k := by dsimp [k]; omega
      have ord : i.val+1+k=n+1 := by dsimp [k]; omega
      obtain ⟨r,R⟩ := mirrorRoots_exist (n+1) k
      obtain ⟨p,P⟩ := smoothHeight_peak R hk
      refine ⟨_,fun _ span => ⟨actual_mirror_samples hJ i hi ord span R hk P
        (mirrorDisplacement_strictConvex hJ i hk ord span R P),ranks i k hk ord span R P⟩⟩
    · exact ⟨fun _ => 0,fun yes => (hi yes).elim⟩
  choose κ rows using row
  apply width_of_reach_envelope hJ (by omega)
  intro M hr
  exact (reach_witnessEnvelope hJ rows (by omega) hr).2.2.1

/-- Conjecture 20 in all degrees for each square staircase of dimension at
least 5000, independently of any finite scan. -/
theorem width_large {m : ℕ} (hm : 5000 ≤ m) {J : Set (Mono m)} (hJ : SquareStaircase J) (d : ℕ) :
    (reachableSlice J d).card < (m+1).choose 2 * 2^m := by
  obtain _ | n := m
  · omega
  apply width_of_exceptional_ranks_at (by omega) hJ _ d
  intro i k hk ord span r R p P
  exact exceptionalRanks_large hJ i hk ord hm span R P

/-- The peak reachability bound in the asymptotic formulation of Conjecture 20,
with the explicit polynomial factor and the degree range from the manuscript. -/
theorem peakReachability_isBigO (J : (m : ℕ) → Set (Mono m))
    (hJ : ∀ m, 5000 ≤ m → SquareStaircase (J m)) :
    Asymptotics.IsBigO Filter.atTop
      (fun m : ℕ => (((Finset.Icc 3 (m+2)).sup (fun d => (reachableSlice (J m) d).card) : ℕ) : ℝ))
      (fun m : ℕ => (((m+1).choose 2 * 2^m : ℕ) : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [Filter.eventually_ge_atTop 5000] with m hm
  have bound : (Finset.Icc 3 (m+2)).sup (fun d => (reachableSlice (J m) d).card) ≤
      (m+1).choose 2 * 2^m := Finset.sup_le fun d _ => (width_large hm (hJ m hm) d).le
  have absCast (u : ℕ) : |(u:ℝ)| = (u:ℝ) := abs_of_nonneg (Nat.cast_nonneg u)
  simpa only [Real.norm_eq_abs, absCast, one_mul]
    using (Nat.cast_le (α := ℝ)).mpr bound

/-- Only scan inclusion in the finite open interval (100,5000) is
needed to extend the large-dimensional width theorem to all dimensions. -/
theorem squareMQWidth_of_finite_scan
    (finite : ∀ m, 100<m → m<5000 → ∀ t ∈ dimensionRankFailures m,
      ∃ a ∈ recordedAlerts, Sum.inr a=t) : SquareMQWidth := by
  apply squareMQWidth_of_exceptional_ranks
  intro n J _ hJ i k hk order span r R p P
  by_cases large : 5000 ≤ n+1
  · exact exceptionalRanks_large hJ i hk order large span R P
  by_cases small : n+1 ≤ 100
  · exact exceptionalRanks_through_100 hJ small i (by omega) span _
  apply exceptionalRanks_of_recorded_scan hJ i hk order span R P
  intro t row
  apply finite (n+1) (by omega) (by omega) t
  apply mem_dimensionRankFailures hJ i (by omega) span
  rwa [show n+1-(i.val+1)=k by omega]

end F4Support.SquareMQ
