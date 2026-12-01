import F4Proofs.Ranks.DecreasingKeep

namespace F4Support.SquareMQ
open Set Real

/-- A left unit increment above the height at y reflects to an interval
of length at most one before y on the concave descending branch. -/
theorem mirror_unit_le_right_drop {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (hk : 0 < k) (root : 1 ≤ r 0) {p : ℝ} (P : HeightPeak (smoothHeight m k) (r 0) p)
    (cv : StrictConvexOn ℝ (Ico 0 (r 0)) (mirrorDisplacement R hk P))
    {x y : ℝ} (x0 : 0 ≤ x) (xp : x+1 < p) (py : p ≤ y) (yr : y+1 < r 0)
    (below : smoothHeight m k y ≤ smoothHeight m k x) :
    smoothHeight m k (x+1)-smoothHeight m k x ≤ smoothHeight m k y-smoothHeight m k (y+1) := by
  let h := smoothHeight m k
  let c := mirrorDisplacement R hk P
  let a := oppositeAbscissa R hk P (x+1)
  let b := oppositeAbscissa R hk P x
  have spec {t : ℝ} (ht : 0 ≤ t) (tp : t < p) :=
    oppositeAbscissa_spec R hk P (x := t) ⟨by linarith,tp.le.trans P.interior.2.le⟩
  obtain ⟨ea,ma⟩ := spec (by linarith : 0 ≤ x+1) xp
  obtain ⟨eb,mb⟩ := spec x0 (by linarith : x < p)
  have ha : a ∈ Icc p (r 0) := by simpa [a,xp.not_ge] using ma
  have hb : b ∈ Icc p (r 0) := by simpa [b,show ¬p ≤ x by linarith] using mb
  change h a = h (x+1) at ea
  change h b = h x at eb
  have inc : h x < h (x+1) := P.rising ⟨by linarith,by linarith⟩ ⟨by linarith,xp.le⟩ (by linarith)
  have ab : a < b := by
    by_contra! ba
    have := P.falling.antitoneOn hb ha ba
    change h a ≤ h b at this
    linarith
  have byle : b ≤ y := by
    by_contra! yb
    have := P.falling ⟨py,(by linarith : y ≤ r 0)⟩ hb yb
    change h b < h y at this
    change h y ≤ h x at below
    linarith
  have pm : p ∈ Ico 0 (r 0) := ⟨by linarith,P.interior.2⟩
  have xm : x ∈ Ico 0 (r 0) := ⟨x0,by linarith [P.interior.2]⟩
  have xm' : x+1 ∈ Ico 0 (r 0) := ⟨by linarith,xp.trans P.interior.2⟩
  have s₁ := cv.convexOn.slope_mono_adjacent xm pm (show x < x+1 by linarith) xp
  have s₂ := cv.convexOn.slope_le_of_hasDerivAt xm' pm xp (mirrorDisplacement_at_peak R hk root P).2
  rw [slope_def_field] at s₂
  change (c (x+1)-c x)/(x+1-x) ≤ (c p-c (x+1))/(p-(x+1)) at s₁
  have length := s₁.trans s₂
  change ((x+1-a)-(x-b))/(x+1-x) ≤ 2 at length
  have short : b-a ≤ 1 := by rw [show x+1-x=1 by ring,div_one] at length; linarith
  have diff := (smoothHeight_contDiff m k (n := 2)).differentiable (by decide)
  have mono : StrictAntiOn (deriv h) (Ioo p (r 0)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      ((smoothHeight_contDiff m k (n := 2)).continuous_deriv (by decide)).continuousOn
    intro t ht
    have ht' := interior_subset ht
    simpa only [show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero] using
      smoothHeight_right_curvature R hk root P ht'.1.le ht'.2
  obtain ⟨u,hu,du⟩ := exists_deriv_eq_slope h ab diff.continuous.continuousOn diff.differentiableOn
  obtain ⟨v,hv,dv⟩ := exists_deriv_eq_slope h (show y < y+1 by linarith) diff.continuous.continuousOn diff.differentiableOn
  have slopes := mono (a := u) (b := v) ⟨ha.1.trans_lt hu.1,by linarith [hu.2]⟩
    ⟨py.trans_lt hv.1,hv.2.trans yr⟩ (by linarith [hu.2,hv.1])
  rw [du,dv,show y+1-y=1 by ring,div_one] at slopes
  have prod := (lt_div_iff₀ (sub_pos.mpr ab)).mp slopes
  have neg : h (y+1)-h y ≤ 0 := sub_nonpos.mpr
    (P.falling.antitoneOn ⟨py,by linarith⟩ ⟨by linarith,yr.le⟩ (by linarith))
  change h (x+1)-h x ≤ h y-h (y+1)
  linarith only [prod,mul_le_mul_of_nonpos_left short neg,ea,eb]

section
variable {m k : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J) (i : Fin m)
  (hk : 0 < k) (order : i.val+1+k=m) (span : cutoff J i.val+2 ≤ cutoff J (i.val+1))
  {r : ℕ → ℝ} (R : MirrorRootSystem m k r) {p : ℝ} (P : HeightPeak (smoothHeight m k) (r 0) p)
include hJ hk order span R P

/-- In INC the integer peak height is bounded by two adjacent differences
at the mirror. The constant is independent of dimension and of k/m. -/
theorem configTwo_inc_peak {y v n : ℕ} (hy : cutoff J i.val < y)
    (cap : y+1 ≤ cutoff J (i.val+1)) (idx : mirrorIndex J i y = v+2)
    (step : thresholdAt J i (y+1) = thresholdAt J i y+2)
    (peak : n+1 = cutoff J (i.val-1)) (inc : v+2 ≤ n)
    (room : n+1 < cutoff J i.val) :
    prefixHeight J i.val (n+1) ≤ 2*prefixHeight J i.val (v+2) := by
  let j : Fin m := ⟨i.val+1,by omega⟩
  let h := smoothHeight m k
  have agree (d : ℕ) (hd : d ≤ cutoff J (i.val+1)) : h d = prefixHeight J (i.val+1) d :=
    smoothHeight_prefix hJ order ((prefix_nonempty_iff_le_cutoff hJ j d).2 hd)
  have root := (firstRoot_cutoff R hJ j order).1
  change (cutoff J (i.val+1):ℝ) < r 0 at root
  have nm := smoothPeak_location R hJ i j.isLt order (by omega) P
  have np : (n:ℝ)+1 < p := by
    have d : (n:ℝ)+2 ≤ cutoff J i.val := by exact_mod_cast room
    linarith [nm.1]
  have py : p ≤ y := by
    have d : (cutoff J i.val:ℝ)+1 ≤ y := by exact_mod_cast hy
    linarith [nm.2]
  have top : (y:ℝ)+1 < r 0 := lt_of_le_of_lt (by exact_mod_cast cap) root
  have lower := height_at_mirror J i y
  rw [idx] at lower
  have low : prefixHeight J (i.val+1) y ≤ prefixHeight J (i.val+1) (v+2) := by
    unfold prefixHeight; exact_mod_cast lower
  have zidx : mirrorIndex J i (y+1) = v+1 := by
    have bound (t : ℕ) : mirrorIndex J i t ≤ t := Nat.find_min' _ le_rfl
    unfold thresholdAt at step
    rw [idx] at step
    have := bound (y+1); have := bound y; omega
  have zlow : prefixHeight J (i.val+1) v ≤ prefixHeight J (i.val+1) (y+1) := by
    unfold prefixHeight
    apply Nat.cast_le.mpr
    by_contra! bad
    have earlier : mirrorIndex J i (y+1) ≤ v := Nat.find_min' _ bad.le
    omega
  have before := prefixHeight_mono_before_peak hJ i.isLt inc (by omega : n ≤ cutoff J i.val)
  have below : h y ≤ h n := by rw [agree y (by omega),agree n (by omega)]; exact low.trans before
  have drop := mirror_unit_le_right_drop R hk (by linarith [Nat.cast_nonneg (α := ℝ) y]) P
    (mirrorDisplacement_strictConvex hJ i hk order span R P) (Nat.cast_nonneg n) np py top below
  change h ((n:ℝ)+1)-h n ≤ h y-h ((y:ℝ)+1) at drop
  rw [←Nat.cast_add_one,←Nat.cast_add_one,agree (n+1) (by omega),agree n (by omega),
    agree y (by omega),agree (y+1) cap] at drop
  have B (t : ℕ) (ht : t+1 ≤ cutoff J i.val) := prefixHeight_diff_before_cutoff hJ i.isLt ht
  have deep := (t10_prefix_indices hJ j.isLt span).1
  have grow := prefixHeight_mono_before_peak hJ (j := i.val-1) (by omega) (Nat.le_succ (v+1))
    (by omega : v+2 ≤ cutoff J (i.val-1))
  rw [show i.val-1+1=i.val by omega] at grow
  linarith only [B n (by omega),drop,low,zlow,B v (by omega),B (v+1) (by omega),grow]

private theorem inc_deriv_mono {v : ℕ} (before : v+2 ≤ cutoff J (i.val-1))
    (alive : v+2 ≤ cutoff J i.val) :
    MonotoneOn (deriv (smoothHeight m k)) (Icc 0 (v:ℝ)) := by
  let h := smoothHeight m k
  let j : Fin m := ⟨i.val+1,by omega⟩
  have deep := (t10_prefix_indices hJ j.isLt span).1
  obtain ⟨t,ht,_,pos,neg⟩ := smoothHeight_inflection_of_span hJ i hk order span R P
  have root := (firstRoot_cutoff R hJ j order).1
  change (cutoff J (i.val+1):ℝ) < r 0 at root
  have cap : (v:ℝ)+2 < r 0 := lt_of_le_of_lt (by exact_mod_cast (by omega : v+2 ≤ cutoff J (i.val+1))) root
  have cont : Continuous (deriv h) := (smoothHeight_contDiff m k (n := 2)).continuous_deriv (by decide)
  have diff := (smoothHeight_contDiff m k (n := 2)).differentiable (by decide)
  have vt : (v:ℝ) < t := by
    by_contra! earlier
    have dec : StrictAntiOn (deriv h) (Ioo t (r 0)) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) cont.continuousOn
      intro x hx
      simpa only [show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero] using neg x (interior_subset hx)
    have sec (u : ℝ) : ∃ a ∈ Ioo u (u+1), deriv h a = h (u+1)-h u := by
      simpa only [add_sub_cancel_left,div_one] using
        exists_deriv_eq_slope h (show u < u+1 by linarith) diff.continuous.continuousOn diff.differentiableOn
    obtain ⟨a,ha,ea⟩ := sec v
    obtain ⟨b,hb,eb⟩ := sec (v+1)
    have drop := dec (a := a) (b := b) ⟨by linarith [ha.1],by linarith [ha.2]⟩
      ⟨by linarith [hb.1],by linarith [hb.2]⟩ (by linarith [ha.2,hb.1])
    rw [ea,eb] at drop
    have asc := prefixHeight_mono_before_peak hJ (j := i.val-1) (by omega) (Nat.le_succ (v+1)) before
    rw [show i.val-1+1=i.val by omega,prefixHeight_diff_before_cutoff hJ i.isLt (by omega : v+1 ≤ cutoff J i.val),
      prefixHeight_diff_before_cutoff hJ i.isLt alive] at asc
    have agree (d : ℕ) (hd : d ≤ cutoff J (i.val+1)) : h d = prefixHeight J (i.val+1) d :=
      smoothHeight_prefix hJ order ((prefix_nonempty_iff_le_cutoff hJ j d).2 hd)
    rw [← Nat.cast_add_one,← Nat.cast_add_one,agree (v+2) (by omega),agree (v+1) (by omega),agree v (by omega)] at drop
    exact drop.not_ge asc
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) cont.continuousOn
    ((smoothHeight_contDiff m k (n := 2)).differentiable_deriv_two.differentiableOn)
  intro x hx
  have mem := interior_subset hx
  exact (by simpa only [show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero]
    using (pos x ⟨by linarith [mem.1],mem.2.trans_lt vt⟩).le)

theorem configTwo_inc_keep {y z : ℕ} (hy : cutoff J i.val < y) (zy : z=y+1)
    (cap : z ≤ cutoff J (i.val+1)) (step : thresholdAt J i z=thresholdAt J i y+2)
    (idx : 2 ≤ mirrorIndex J i y) (inc : mirrorIndex J i y+2 ≤ cutoff J (i.val-1))
    (alive : mirrorIndex J i y+2 ≤ cutoff J i.val)
    (gap : (1:ℝ)/2 < mirrorRowError J i (mirrorDisplacement R hk P) y-
      mirrorRowError J i (mirrorDisplacement R hk P) z) :
    2 < (keepAt J i y:ℝ)/keepAt J i z := by
  let h := smoothHeight m k
  let v : ℝ := mirrorIndex J i y
  let κ := mirrorRowError J i (mirrorDisplacement R hk P)
  have j : i.val+1<m := by omega
  have samples := actual_mirror_samples hJ i j order span R hk P (mirrorDisplacement_strictConvex hJ i hk order span R P)
  have py : 0 < κ y := samples.pos y hy.le (by omega)
  have pz : 0 < κ z := samples.pos z (by omega) cap
  have uy : κ y ≤ 1 := samples.rounded y hy (by omega)
  have uz : κ z ≤ 1 := samples.rounded z (by omega) cap
  have bnd (d : ℕ) : mirrorIndex J i d ≤ d := Nat.find_min' _ le_rfl
  unfold thresholdAt at step
  have adj : mirrorIndex J i z+1=mirrorIndex J i y := by have := bnd y; have := bnd z; omega
  have vr : (mirrorIndex J i z:ℝ)+1=v := by dsimp [v]; exact_mod_cast adj
  have yl := keepAt_smooth_increment hJ i hk order R P (by omega : y ≤ cutoff J (i.val+1)) (by omega : 0 < mirrorIndex J i y)
  have zl := keepAt_smooth_increment hJ i hk order R P cap (by omega : 0 < mirrorIndex J i z)
  change (keepAt J i y:ℝ)=h (v-1+κ y)-h (v-1) at yl
  change (keepAt J i z:ℝ)=h (_+κ z)-h _ at zl
  rw [show (mirrorIndex J i z:ℝ)-1=v-2 by linarith] at zl
  have diff := (smoothHeight_contDiff m k (n := 2)).differentiable (by decide)
  have sec (u : ℝ) {e : ℝ} (ep : 0 < e) := exists_deriv_eq_slope h (show u < u+e by linarith)
    diff.continuous.continuousOn diff.differentiableOn
  obtain ⟨a,ha,ea⟩ := sec (v-2) pz
  obtain ⟨b,hb,eb⟩ := sec (v-1) py
  rw [← zl,add_sub_cancel_left] at ea
  rw [← yl,add_sub_cancel_left] at eb
  have two : 2 ≤ v := by dsimp [v]; exact_mod_cast idx
  have cmp := inc_deriv_mono hJ i hk order span R P inc alive (a := a) (b := b)
    ⟨by linarith [ha.1],by linarith [ha.2]⟩ ⟨by linarith [hb.1],by linarith [hb.2]⟩ (by linarith [ha.2,hb.1])
  rw [ea,eb] at cmp
  have Z : 0 < (keepAt J i z:ℝ) := by
    exact_mod_cast keep_pos (i := i) ((prefix_nonempty_iff_le_cutoff hJ (⟨i.val+1,j⟩ : Fin m) z).2 cap)
  change 1/2 < κ y-κ z at gap
  apply (lt_div_iff₀ Z).mpr
  have cross := (div_le_div_iff₀ pz py).mp cmp
  by_contra! small
  linarith only [cross,mul_pos Z (show 0 < κ y-2*κ z by linarith),mul_le_mul_of_nonneg_right small pz.le]

end
private theorem cutoff_mono_levels {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    {a b : ℕ} (ab : a ≤ b) (bm : b < m) : cutoff J a ≤ cutoff J b := by
  apply (prefix_nonempty_iff_le_cutoff hJ ⟨b,bm⟩ _).1
  exact prefix_nonempty_up_level ab ((prefix_nonempty_iff_le_cutoff hJ ⟨a,by omega⟩ _).2 le_rfl)

/-- If the preceding cutoff lies beyond 2K+1, the coefficient recurrence
keeps the order-K row positive for at least one more degree. -/
theorem cutoff_gap_of_twice_order {m j K : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1 < m) (ord : j+1+K=m) (far : 2*K+1 < cutoff J j) :
    cutoff J j+1 ≤ cutoff J (j+1) := by
  have ordered := cutoff_mono_levels hJ (Nat.le_succ j) hj
  change cutoff J j ≤ cutoff J (j+1) at ordered
  by_contra! fail
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : cutoff J j ≠ 0)
  have endpt : cutoff J (j+1)=t+1 := by omega
  let i : Fin m := ⟨j+1,hj⟩
  have val (d : ℕ) (hd : d ≤ t+1) := signed_of_nonempty hJ ord
    ((prefix_nonempty_iff_le_cutoff hJ i d).2 (by change d ≤ cutoff J (j+1); omega))
  have empty : prefixSlice J (j+1) (t+2) = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    intro h
    have narrow := (prefix_nonempty_iff_le_cutoff hJ i _).1 h
    change t+2 ≤ cutoff J (j+1) at narrow
    omega
  have stop := signed_at_first_empty hJ ord ((prefix_nonempty_iff_le_cutoff hJ i (t+1)).2 endpt.ge) empty
  have mono := prefixHeight_mono_before_peak hJ (j := j) (by omega) (Nat.le_succ t) ht.ge
  have valA := val t (by omega)
  have valB := val (t+1) le_rfl
  have grow : signedCoeff m K t ≤ signedCoeff m K (t+1) := by
    rw [valA,valB]; unfold prefixHeight at mono; exact_mod_cast mono
  have pos : 0 < signedCoeff m K (t+1) := by
    rw [valB]; exact_mod_cast Finset.card_pos.mpr ((prefix_nonempty_iff_le_cutoff hJ i (t+1)).2 endpt.ge)
  have half := cutoff_double_le hJ (⟨j,by omega⟩ : Fin m)
  change 2*cutoff J j ≤ m at half
  have recu := signed_recurrence m K t
  nlinarith only [recu,mul_nonneg (show (0:ℤ) ≤ m+K-(t:ℤ) by omega) (sub_nonneg.mpr grow),
    mul_pos (show 0 < (t:ℤ)-2*K by omega) pos,
    mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ t+2 by positivity) stop]

/-- The entire increasing-side rank implication for M4a and M4b. All
location, height and ratio bounds are consequences of the actual row. -/
theorem configTwoCertificate_inc_large {n k y z a : ℕ} {J : Set (Mono (n+1))}
    (hJ : SquareStaircase J) (i : Fin (n+1)) (hk : 0 < k) (order : i.val+1+k=n+1)
    (large : 5000 ≤ n+1) (small : 250*k ≤ 3*(n+1))
    (span : cutoff J i.val+2 ≤ cutoff J (i.val+1)) {r : ℕ → ℝ}
    (R : MirrorRootSystem (n+1) k r) {p : ℝ} (P : HeightPeak (smoothHeight (n+1) k) (r 0) p)
    (hy : cutoff J i.val < y) (zy : z=y+1) (az : a=z+1) (cap : a ≤ cutoff J (i.val+1))
    (one : thresholdAt J i z=thresholdAt J i y+2) (two : thresholdAt J i a=thresholdAt J i z+3)
    (inc : mirrorIndex J i y+2 ≤ cutoff J (i.val-1))
    (gap : (1:ℝ)/2 < mirrorRowError J i (mirrorDisplacement R hk P) y -
      mirrorRowError J i (mirrorDisplacement R hk P) z) : ConfigTwoCertificate J i y z := by
  let m := n+1
  let K := k+1
  let j := i.val-1
  let N := cutoff J j
  let v := mirrorIndex J i y
  have hi : i.val+1 < m := by dsimp [m]; omega
  obtain ⟨deep,d₄pos⟩ := t10_prefix_indices hJ hi span
  have ji : j+1=i.val := by dsimp [j]; omega
  have ord : j+1+K=m := by dsimp [j,K,m]; omega
  have hm : 5000 ≤ m := large
  have sk : 250*k ≤ 3*m := small
  have NN := cutoff_growth_bound hJ (⟨j,by omega⟩ : Fin m) (K := K+1) (by change j+(K+1)=m; omega)
  change 2*m < 5*N+10*(K+1)+13 at NN
  have KN : 2*K+1 < N := by dsimp [K] at *; omega
  have room := cutoff_gap_of_twice_order hJ (by omega : j+1<m) ord KN
  rw [ji] at room
  change N+1 ≤ cutoff J i.val at room
  have nv : v+2 ≤ N := inc
  have bd (t : ℕ) : mirrorIndex J i t ≤ t := Nat.find_min' _ le_rfl
  have idx : 3 ≤ v := by
    unfold thresholdAt at one two
    dsimp [v]; have := bd y; have := bd z; have := bd a; omega
  have low := configTwo_inc_keep hJ i hk order span R P hy zy (by omega) one (by omega : 2 ≤ v)
    inc (by omega : v+2 ≤ cutoff J i.val) gap
  have peak : prefixHeight J i.val N ≤ 2*prefixHeight J i.val v := by
    have Npos : 0<N := by omega
    have eqN : N-1+1=N := by omega
    have eqv : v-2+2=v := by omega
    have tmp := configTwo_inc_peak hJ i hk order span R P (n := N-1) (v := v-2) hy (by omega) eqv.symm
      (by simpa only [zy] using one) eqN (by omega) (by omega)
    rwa [eqN,eqv] at tmp
  let T : ℝ := (4*(m:ℝ)-36*K-32)/9
  have mR : (5000:ℝ) ≤ m := by exact_mod_cast hm
  have kR : 250*(k:ℝ) ≤ 3*m := by exact_mod_cast sk
  have KR : (K:ℝ) = (k:ℝ)+1 := by simp [K]
  have base : (5/4:ℝ) ≤ m-(K:ℝ) := by linarith
  have bar : T*((5/4:ℝ)^2-1) ≤ ((m:ℝ)-K)*(5/4)-((m:ℝ)+K+2) := by dsimp [T]; linarith
  have prev := prefixGrowth_location (m := m) hJ (by omega : j+1<m) ord (ji ▸ room)
    (by omega : v ≤ N) (by norm_num : (1:ℝ)<5/4) base bar (ji ▸ peak) (by norm_num : (2:ℝ)<(5/4)^4)
  have vloc : T < (v:ℝ)+4 := by simpa using prev
  have raw := prefixRatio_forward_ceiling hJ hi order (by omega) (by omega : v-1 ≤ cutoff J i.val)
  have localR : prefixRatio J (i.val+1) (v-1) ≤ 4 := by
    apply raw.trans
    apply (div_le_iff₀ (by positivity)).mpr
    rw [Nat.cast_sub (by omega : 1 ≤ v),Nat.cast_one]
    change (m:ℝ)-k-((v:ℝ)-1) ≤ 4*((v:ℝ)-1+1)
    dsimp [T] at vloc
    linarith
  have samp := actual_mirror_samples hJ i hi order span R hk P (mirrorDisplacement_strictConvex hJ i hk order span R P)
  have pz := samp.pos z (by omega) (by omega)
  have half : (1:ℝ)/2 ≤ mirrorRowError J i (mirrorDisplacement R hk P) y := by linarith
  have root4 : √(4:ℝ) = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have budget := configTwo_height_budget hJ i hk order span R P hy (by omega) (by omega : 0<v)
    (by norm_num : (0:ℝ)≤6) (by norm_num : (0:ℝ)≤1/2) half (by norm_num : (1:ℝ)<4)
    (show (2:ℝ)*(4-1) ≤ 6*(4^(1/2:ℝ)-1) by rw [←Real.sqrt_eq_rpow,root4]; norm_num) localR peak
  have covered := keepAt_le_discrete_peak hJ i (by omega) (by omega : 0<v)
  obtain ⟨q,q2,qn,prev,hit,after⟩ := crossing_of_growth_budget (m := m) hJ (by omega : j+1<m) ord (ji ▸ room)
    (ji ▸ covered) (by norm_num : (1:ℝ)<5/4) base bar (ji ▸ budget) (by norm_num)
    (by norm_num : (6:ℝ)<(5/4)^9) (by dsimp [T]; linarith)
  rw [ji] at prev hit
  left
  refine ⟨q,q2,qn,prev,hit,fun b hb => ?_⟩
  have bound (d : ℕ) (hd : d ≤ N) := prefixRatio_forward_ceiling (m := m) hJ
    (by omega : j+1<m) ord (ji ▸ room) hd
  have uq : prefixRatio J i.val (q-2) ≤ 61/40 := by
    apply (ji ▸ bound (q-2) (by omega)).trans
    apply (div_le_iff₀ (by positivity)).mpr
    rw [Nat.cast_sub q2]; norm_num only [Nat.cast_ofNat]
    dsimp [T] at after
    linarith
  let d := cutoff J (i.val-3)
  have dn : d ≤ N := cutoff_mono_levels hJ (by dsimp [j]; omega : i.val-3 ≤ j) (by omega)
  have fd := cutoff_growth_bound hJ (⟨i.val-3,by omega⟩ : Fin m) (K := k+4) (by change i.val-3+(k+4)=m; omega)
  have fR : 2*(m:ℝ) < 5*d+10*((k:ℝ)+4)+13 := by exact_mod_cast fd
  have ud : prefixRatio J i.val (d-1) ≤ 17/10 := by
    apply (ji ▸ bound (d-1) (by omega)).trans
    apply (div_le_iff₀ (by positivity)).mpr
    rw [Nat.cast_sub d₄pos,Nat.cast_one]
    linarith
  apply ((t10_discrete_ceiling hJ hi span q2 qn hb uq ud).trans ?_).le
  exact lt_trans (by norm_num : (61/40:ℝ)+max ((1+1/(61/40))*(61/40-1)^2) (2*(1-1/(17/10))^2)<2) low

end F4Support.SquareMQ
