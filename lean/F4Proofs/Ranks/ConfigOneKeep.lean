import F4Proofs.Ranks.IncreasingKeep

namespace F4Support.SquareMQ
open Set

/-- Ordered outer unit slopes that decrease force the middle derivative
to dominate every derivative to the right of the later sample. -/
private theorem unimodal_slopes {f : ℝ → ℝ} {l t r c u d w : ℝ}
    (inc : MonotoneOn f (Icc l t)) (dec : AntitoneOn f (Icc t r))
    (lc : l ≤ c) (cu : c ≤ u) (ud : u ≤ d) (dw : d ≤ w) (wr : w ≤ r)
    (fall : f d < f c) : f w ≤ f u := by
  have td : t ≤ d := by
    by_contra! dt
    exact fall.not_ge (inc ⟨lc,by linarith⟩ ⟨by linarith,dt.le⟩ (cu.trans ud))
  by_cases tu : t ≤ u
  · exact dec ⟨tu,by linarith⟩ ⟨by linarith,wr⟩ (ud.trans dw)
  · exact ((dec ⟨td,by linarith⟩ ⟨td.trans dw,wr⟩ dw).trans fall.le).trans
      (inc ⟨lc,by linarith⟩ ⟨lc.trans cu,by linarith⟩ cu)

/-- Configuration I, including the exceptional rounding at the peak degree.
The result needs only the two threshold steps and the ordering of the errors. -/
theorem configOne_keep_of_steps {m k z y a : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) (hk : 0 < k) (order : i.val+1+k=m)
    (span : cutoff J i.val+2 ≤ cutoff J (i.val+1)) {r : ℕ → ℝ}
    (R : MirrorRootSystem m k r) {p : ℝ} (P : HeightPeak (smoothHeight m k) (r 0) p)
    (hz : cutoff J i.val ≤ z) (yz : y=z+1) (ay : a=y+1) (cap : a ≤ cutoff J (i.val+1))
    (first : thresholdAt J i y=thresholdAt J i z+3) (last : thresholdAt J i a=thresholdAt J i y+2)
    (gap : mirrorRowError J i (mirrorDisplacement R hk P) z < mirrorRowError J i (mirrorDisplacement R hk P) y) :
    keepAt J i z ≤ keepAt J i y := by
  let j : Fin m := ⟨i.val+1,by omega⟩
  let h := smoothHeight m k
  let v := mirrorIndex J i y
  let κ := mirrorRowError J i (mirrorDisplacement R hk P)
  have bd (d : ℕ) : mirrorIndex J i d ≤ d := Nat.find_min' _ le_rfl
  have indices : mirrorIndex J i z = v+2 ∧ mirrorIndex J i a+1=v := by
    dsimp [v]; unfold thresholdAt at first last
    have := bd z; have := bd y; have := bd a; omega
  obtain ⟨iz,ia⟩ := indices
  have vi : 1 ≤ v := by omega
  have rvi : (1:ℝ) ≤ v := by exact_mod_cast vi
  have agree (d : ℕ) (hd : d ≤ cutoff J (i.val+1)) : h d=prefixHeight J (i.val+1) d :=
    smoothHeight_prefix hJ order ((prefix_nonempty_iff_le_cutoff hJ j d).2 hd)
  have root := (firstRoot_cutoff R hJ j order).1
  change (cutoff J (i.val+1):ℝ) < r 0 at root
  have ar : (a:ℝ) < r 0 := (Nat.cast_le.mpr cap).trans_lt root
  have yr : (y:ℝ)=(z:ℝ)+1 := by exact_mod_cast yz
  have aa : (a:ℝ)=(y:ℝ)+1 := by exact_mod_cast ay
  have vr : (v:ℝ)+2 < r 0 := by
    have cmp : v+2 ≤ a := by have := bd z; omega
    exact lt_of_le_of_lt (by exact_mod_cast cmp) ar
  have samples := actual_mirror_samples hJ i j.isLt order span R hk P (mirrorDisplacement_strictConvex hJ i hk order span R P)
  have py : 0 < κ y := samples.pos y (by omega) (by omega)
  have pz : 0 < κ z := samples.pos z hz (by omega)
  have ky : κ y ≤ 1 := samples.rounded y (by omega) (by omega)
  change κ z < κ y at gap
  have right : p ≤ z := by
    rcases hz.eq_or_lt with eq | lt
    · subst z
      have opp := oppositeAbscissa_spec R hk P (x := (cutoff J i.val:ℝ)) ⟨by linarith [Nat.cast_nonneg (α := ℝ) (cutoff J i.val)],by exact (by exact_mod_cast (by omega : cutoff J i.val ≤ a) : (cutoff J i.val:ℝ) ≤ a).trans ar.le⟩
      apply (smoothMirror_endpoint R hJ i j.isLt order (by omega) P opp).2.2.mp
      dsimp only [κ,mirrorRowError,mirrorDisplacement] at gap ky
      rw [threshold_zero_before hJ i le_rfl,Nat.cast_zero] at gap
      linarith
    · have near := (smoothPeak_location R hJ i j.isLt order (by omega) P).2
      have le : (cutoff J i.val:ℝ)+1 ≤ z := by exact_mod_cast lt
      linarith
  have diff := (smoothHeight_contDiff m k (n := 2)).differentiable (by decide)
  have cont : Continuous (deriv h) := (smoothHeight_contDiff m k (n := 2)).continuous_deriv (by decide)
  have sec (x : ℝ) {e : ℝ} (pe : 0 < e) :
      ∃ c ∈ Ioo x (x+e), deriv h c = (h (x+e)-h x)/e := by
    simpa only [add_sub_cancel_left] using exists_deriv_eq_slope h (show x < x+e by linarith)
      diff.continuous.continuousOn diff.differentiableOn
  obtain ⟨t,ht,_,pos,neg⟩ := smoothHeight_inflection_of_span hJ i hk order span R P
  have inc : StrictMonoOn (deriv h) (Icc (-1) t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cont.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    simpa only [show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero] using pos x hx
  have dec : StrictAntiOn (deriv h) (Icc t (r 0)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) cont.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    simpa only [show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero] using neg x hx
  have drops : h z-h y ≤ h y-h a := by
    obtain ⟨u,hu,eu⟩ := sec z (by norm_num : (0:ℝ)<1)
    obtain ⟨w,hw,ew⟩ := sec y (by norm_num : (0:ℝ)<1)
    rw [←yr,div_one] at eu; rw [←aa,div_one] at ew
    have cmp := dec (a := u) (b := w) ⟨by linarith [hu.1,ht.2],by linarith [hu.2]⟩
      ⟨by linarith [hw.1,ht.2],by linarith [hw.2]⟩ (by linarith [hu.2,hw.1])
    linarith only [eu,ew,cmp]
  have lower (d b : ℕ) (hd : d ≤ a) (ix : mirrorIndex J i d=b+1) :
      (keepAt J i d:ℝ)=h d-h b := by
    have prior : (prefixSlice J (i.val+1) b).card < (prefixSlice J (i.val+1) d).card := by
      by_contra! late
      have cmp : mirrorIndex J i d ≤ b := Nat.find_min' _ late
      omega
    rw [agree d (by omega),agree b (by have := bd d; omega)]
    simp only [keepAt,ix,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel,prefixHeight]
    exact Nat.cast_sub prior.le
  have ly := lower y (v-1) (by omega) (by change v=v-1+1; omega)
  have lz := lower z (v+1) (by omega) iz
  rw [Nat.cast_sub vi,Nat.cast_one] at ly
  rw [Nat.cast_add_one] at lz
  have vmax : h y ≤ h v := by
    rw [agree y (by omega),agree v (by have := bd y; change mirrorIndex J i y ≤ _; omega)]
    unfold prefixHeight; exact_mod_cast height_at_mirror J i y
  have amin : h ((v:ℝ)-2) ≤ h a := by
    rcases eq_or_lt_of_le vi with eq | gt
    · rw [←eq,Nat.cast_one,show (1:ℝ)-2 = -1 by norm_num]
      have zero : h (-1)=0 := by simp [h,smoothHeight]
      rw [zero,agree a cap]; exact Nat.cast_nonneg _
    · have la := lower a (v-2) le_rfl (by omega)
      rw [Nat.cast_sub (by omega : 2 ≤ v),Nat.cast_ofNat] at la
      linarith only [la,Nat.cast_nonneg (α := ℝ) (keepAt J i a)]
  by_contra! bad
  have badR : (keepAt J i y:ℝ) < keepAt J i z := by exact_mod_cast bad
  have cmp : h ((v:ℝ)+1)-h v < h ((v:ℝ)-1)-h ((v:ℝ)-2) := by
    linarith only [vmax,amin,drops,ly,lz,badR]
  obtain ⟨c,hc,ec⟩ := sec ((v:ℝ)-2) (by norm_num : (0:ℝ)<1)
  obtain ⟨d,hd,ed⟩ := sec (v:ℝ) (by norm_num : (0:ℝ)<1)
  rw [show (v:ℝ)-2+1=v-1 by ring,div_one] at ec
  rw [div_one] at ed
  have yl := keepAt_smooth_increment hJ i hk order R P (by omega : y ≤ cutoff J (i.val+1)) vi
  have zl := keepAt_smooth_increment hJ i hk order R P (by omega : z ≤ cutoff J (i.val+1)) (by omega : 0 < mirrorIndex J i z)
  change (keepAt J i y:ℝ)=h ((v:ℝ)-1+κ y)-h ((v:ℝ)-1) at yl
  change (keepAt J i z:ℝ)=h ((mirrorIndex J i z:ℝ)-1+κ z)-h ((mirrorIndex J i z:ℝ)-1) at zl
  rw [iz,Nat.cast_add,Nat.cast_ofNat,show (v:ℝ)+2-1=v+1 by ring] at zl
  obtain ⟨u,hu,eu⟩ := sec ((v:ℝ)-1) py
  obtain ⟨w,hw,ew⟩ := sec ((v:ℝ)+1) pz
  have slopes := unimodal_slopes inc.monotoneOn dec.antitoneOn (c := c) (u := u) (d := d) (w := w)
    (by linarith [hc.1]) (by linarith [hc.2,hu.1]) (by linarith [hu.2,hd.1])
    (by linarith [hd.2,hw.1]) (by linarith [hw.2]) (by linarith only [ed,ec,cmp])
  rw [eu,ew,←yl,←zl] at slopes
  have prod := (div_le_div_iff₀ pz py).mp slopes
  linarith only [prod,mul_lt_mul_of_pos_right badR pz,mul_nonneg (Nat.cast_nonneg (α := ℝ) (keepAt J i z)) (sub_nonneg.mpr gap.le)]

end F4Support.SquareMQ
