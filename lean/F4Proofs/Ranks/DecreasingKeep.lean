import F4Proofs.Mirror.VerifiedMirror
import F4Proofs.Mirror.LeftCurvature
import F4Proofs.Ranks.RankGrowth
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

namespace F4Support.SquareMQ
open Set Real Filter Topology
open scoped ContDiff

private theorem iter_two (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
  rw [show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]

section
variable {m k : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J) (i : Fin m)
  (hk : 0 < k) (order : i.val+1+k=m) (span : cutoff J i.val+2 ≤ cutoff J (i.val+1))
  {r : ℕ → ℝ} (R : MirrorRootSystem m k r) {p : ℝ}
  (P : HeightPeak (smoothHeight m k) (r 0) p)
include hJ i hk order span R P

/-- On the concave part of the rising branch the third height derivative
is negative. The L1 zero test controls the sign of the third log derivative. -/
theorem smoothHeight_third_neg_before_peak {x : ℝ} (hx : x ∈ Ioo 0 p)
    (conc : iteratedDeriv 2 (smoothHeight m k) x < 0) :
    deriv (deriv (deriv (smoothHeight m k))) x < 0 := by
  let h := smoothHeight m k
  let G := mirrorLogHeight m k
  have xi : x ∈ Ioo (-1) (r 0) := ⟨by linarith [hx.1],hx.2.trans P.interior.2⟩
  have test := left_pole_bound_of_zero_test R hk
    (fun _ ht hz => (inflectionMargin_at_curvature_zero hJ i hk order span R ht hz).le)
    ⟨hx.1,xi.2⟩ conc
  have third := mirrorLogHeight_third R hk xi
  have neg : deriv (deriv (deriv G)) x ≤ 0 := by
    rw [show 3=2+1 by decide,iteratedDeriv_succ,iter_two] at third
    dsimp only [G]
    linarith only [third,test]
  have pos := smoothHeight_pos R hk xi.1 xi.2
  have first : 0 < deriv G x := (mirrorLogHeight_slopes R hk P xi).1 hx.2
  have curv : deriv (deriv G) x < 0 := by
    simpa only [iter_two] using mirrorLogHeight_curvature R hk xi
  have diff := ((smoothHeight_contDiff m k (n := 1)).differentiable one_ne_zero x).hasDerivAt
  have dh : 0 < deriv h x := by
    have logd : deriv G x = deriv h x / h x := (diff.log pos.ne').deriv
    exact (div_pos_iff_of_pos_right pos).mp (logd ▸ first)
  have eqn := smoothHeight_second_from_log R hk xi
  simp only [iter_two] at eqn conc
  have S : (deriv G x)^2+deriv (deriv G) x < 0 := neg_of_mul_neg_right (eqn ▸ conc) pos.le
  have ag := mirrorLogHeight_analyticAt R hk xi
  have localEq : deriv (deriv h) =ᶠ[𝓝 x] h * (deriv G ^ 2 + deriv (deriv G)) :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds xi) fun t ht => by
      change deriv (deriv h) t = h t*((deriv G t)^2+deriv (deriv G) t)
      simpa only [iter_two] using smoothHeight_second_from_log R hk ht
  have rule := (diff.mul ((ag.deriv.differentiableAt.hasDerivAt.pow 2).add
    ag.deriv.deriv.differentiableAt.hasDerivAt)).congr_of_eventuallyEq
    localEq
  change deriv (deriv (deriv h)) x < 0
  rw [rule.deriv]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  apply add_neg (mul_neg_of_pos_of_neg dh S)
  exact mul_neg_of_pos_of_neg pos (add_neg_of_neg_of_nonpos
    (mul_neg_of_pos_of_neg (mul_pos (by norm_num) first) curv) neg)

/-- Qualitative C5 on the entire positive rising branch. Before the
inflection the numerator of the derivative is positive termwise.
Afterwards it decreases to zero at the peak. -/
theorem normalizedHeightSlope_strictMono :
    StrictMonoOn (fun x => deriv (smoothHeight m k) x / (p-x)) (Ioo 0 p) := by
  let h := smoothHeight m k
  let N := fun x => deriv h x+(p-x)*deriv (deriv h) x
  have smooth : ContDiff ℝ ((1+1)+1) h := smoothHeight_contDiff m k
  have dh (x : ℝ) := (smooth.deriv'.differentiable (by decide) x).hasDerivAt
  have ddh (x : ℝ) := (smooth.deriv'.deriv'.differentiable one_ne_zero x).hasDerivAt
  obtain ⟨t,ti,zero,left,right⟩ := smoothHeight_inflection_of_span hJ i hk order span R P
  have derivN (x : ℝ) : HasDerivAt N ((p-x)*deriv (deriv (deriv h)) x) x := by
    apply ((dh x).add (((hasDerivAt_id x).const_sub p).mul (ddh x))).congr_deriv
    simp
  have down : StrictAntiOn N (Icc t p) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun x _ => (derivN x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(derivN x).deriv]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hx.2)
      (smoothHeight_third_neg_before_peak hJ i hk order span R P ⟨ti.1.trans hx.1,hx.2⟩
        (right x ⟨hx.1,hx.2.trans P.interior.2⟩))
  have endval : N p=0 := by simp [N,h,P.isLocalMax.deriv_eq_zero]
  have positive {x : ℝ} (hx : x ∈ Ioo 0 p) : 0 < N x := by
    by_cases before : x < t
    · have xi : x ∈ Ioo (-1) (r 0) := ⟨by linarith [hx.1],hx.2.trans P.interior.2⟩
      have hpos := smoothHeight_pos R hk xi.1 xi.2
      have first := (mirrorLogHeight_slopes R hk P xi).1 hx.2
      have diff := ((smoothHeight_contDiff m k (n := 1)).differentiable one_ne_zero x).hasDerivAt
      have eqn : deriv (mirrorLogHeight m k) x = deriv h x / h x := (diff.log hpos.ne').deriv
      exact add_pos ((div_pos_iff_of_pos_right hpos).mp (eqn ▸ first))
        (mul_pos (sub_pos.mpr hx.2) (by simpa only [iter_two] using left x ⟨xi.1,before⟩))
    · exact endval ▸ down ⟨le_of_not_gt before,hx.2.le⟩ ⟨ti.2.le,le_rfl⟩ hx.2
  have quotient (x : ℝ) (hx : x ∈ Ioo 0 p) :=
    (dh x).div ((hasDerivAt_id x).const_sub p) (sub_pos.mpr hx.2).ne'
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun x hx => (quotient x hx).continuousAt.continuousWithinAt)
  intro x hx
  have xi := interior_subset hx
  rw [(quotient x xi).deriv]
  apply div_pos _ (sq_pos_of_pos (sub_pos.mpr xi.2))
  have hN := positive xi
  dsimp [N] at hN
  simp only [id_eq]
  linarith only [hN]

omit span in
/-- Heights sampled at a positive mirror index give the actual keep,
including an opposite point exactly at an integer. -/
theorem keepAt_smooth_increment {d : ℕ} (hd : d ≤ cutoff J (i.val+1))
    (idx : 0 < mirrorIndex J i d) :
    let b := (mirrorIndex J i d:ℝ)-1
    let θ := mirrorRowError J i (mirrorDisplacement R hk P) d
    (keepAt J i d:ℝ) = smoothHeight m k (b+θ)-smoothHeight m k b := by
  let j : Fin m := ⟨i.val+1,by omega⟩
  let a := mirrorIndex J i d
  have ad : a ≤ d := Nat.find_min' _ le_rfl
  have cap := (firstRoot_cutoff R hJ j order).1
  have mem : (d:ℝ) ∈ Icc (-1) (r 0) :=
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) d], (Nat.cast_le.mpr hd).trans cap.le⟩
  have actual := (oppositeAbscissa_spec R hk P mem).1
  have loc : (a:ℝ)-1 + mirrorRowError J i (mirrorDisplacement R hk P) d =
      oppositeAbscissa R hk P d := by
    dsimp only [mirrorRowError,thresholdAt,mirrorDisplacement,a]
    rw [Nat.cast_sub ad]; ring
  have old : (prefixSlice J j.val (a-1)).card < (prefixSlice J j.val d).card := by
    by_contra! early
    have earlier : a ≤ a-1 := Nat.find_min' _ early
    change 0 < a at idx
    omega
  have agree (u : ℕ) (le : u ≤ cutoff J (i.val+1)) := smoothHeight_prefix hJ order
    ((prefix_nonempty_iff_le_cutoff hJ j u).2 le)
  change (keepAt J i d:ℝ) = _ - _
  rw [loc,actual,← show ((a-1:ℕ):ℝ) = (a:ℝ)-1 by change 1 ≤ a at idx; rw [Nat.cast_sub idx]; norm_num,
    agree d hd,agree (a-1) (by omega)]
  simp only [keepAt,if_neg (Nat.ne_of_gt idx)]
  exact Nat.cast_sub old.le

/-- Cauchy's mean value theorem with the quadratic primitive of p-x
compares two disjoint increments of the actual height. -/
private theorem weighted_secants {a b c d : ℝ} (za : 0 ≤ a) (ab : a < b) (bc : b ≤ c)
    (cd : c < d) (dp : d ≤ p) :
    (smoothHeight m k b-smoothHeight m k a)/((b-a)*(p-(a+b)/2)) <
    (smoothHeight m k d-smoothHeight m k c)/((d-c)*(p-(c+d)/2)) := by
  let h := smoothHeight m k
  let Q := fun t : ℝ => p*t - t^2/2
  have qd (x : ℝ) : HasDerivAt Q (p-x) x := by
    apply (((hasDerivAt_id x).const_mul p).sub (((hasDerivAt_id x).pow 2).div_const 2)).congr_deriv
    simp
  have sec {u v : ℝ} (uv : u < v) (vp : v ≤ p) :
      ∃ t ∈ Ioo u v, (h v-h u)/((v-u)*(p-(u+v)/2)) = deriv h t/(p-t) := by
    have diff := (smoothHeight_contDiff m k (n := 1)).differentiable one_ne_zero
    obtain ⟨t,ht,eqn⟩ := exists_ratio_hasDerivAt_eq_ratio_slope h (deriv h) uv
      diff.continuous.continuousOn (fun x _ => (diff x).hasDerivAt) Q (fun x => p-x)
      (continuous_iff_continuousAt.mpr fun x => (qd x).continuousAt).continuousOn (fun x _ => qd x)
    have nonzero : 0 < (v-u)*(p-(u+v)/2) := mul_pos (by linarith) (by linarith)
    refine ⟨t,ht,(div_eq_div_iff nonzero.ne' (by linarith [ht.2] : p-t ≠ 0)).mpr ?_⟩
    rw [show (v-u)*(p-(u+v)/2) = Q v-Q u by dsimp [Q]; ring,mul_comm (deriv h t)]
    exact eqn.symm
  obtain ⟨x,hx,ex⟩ := sec ab (by linarith)
  obtain ⟨z,hz,ez⟩ := sec cd dp
  rw [ex,ez]
  exact normalizedHeightSlope_strictMono hJ i hk order span R P
    ⟨za.trans_lt hx.1,by linarith [hx.2]⟩ ⟨by linarith [hz.1],hz.2.trans_le dp⟩ (by linarith [hx.2,hz.1])

/-- T3.1. Strict convexity places the continuous peak more than a half
unit to the right of D-1, including the tied integer peak case. -/
theorem smoothPeak_lower_half : (cutoff J i.val:ℝ)-1/2 < p := by
  let D : ℝ := cutoff J i.val
  let j : Fin m := ⟨i.val+1,by omega⟩
  have cutoffPos := peak_lower_of_span hJ i order ((prefix_nonempty_iff_le_cutoff hJ j _).2 span)
  have dOne : (1:ℝ) ≤ D := by dsimp [D]; exact_mod_cast (by omega : 1 ≤ cutoff J i.val)
  have near := (smoothPeak_location R hJ i j.isLt order (by omega) P).1
  have p0 : 0 < p := by change D-1 < p at near; linarith
  have cap := (firstRoot_cutoff R hJ j order).1
  have dr : D < r 0 := (show D ≤ (cutoff J j.val:ℝ) by dsimp [D,j]; exact_mod_cast
    (by omega : cutoff J i.val ≤ cutoff J (i.val+1))).trans_lt cap
  by_cases side : p < D
  · have opp := oppositeAbscissa_spec R hk P (x := D) ⟨by linarith,dr.le⟩
    have old := (smoothMirror_endpoint R hJ i j.isLt order (by omega) P opp).1
    have slope := mirrorDisplacement_peak_slope R hk P p0
      (mirrorDisplacement_strictConvex hJ i hk order span R P) side dr
    have pm : p ∈ Icc (-1) (r 0) := ⟨P.interior.1.le,P.interior.2.le⟩
    have atPeak : OppositePoint P p p := ⟨rfl,by simp [P.interior.1.le]⟩
    have fix := (smoothHeight_opposite R hk P pm).unique (oppositeAbscissa_spec R hk P pm) atPeak
    dsimp only [mirrorDisplacement] at slope
    rw [fix,sub_self,sub_zero] at slope
    change D-1 < oppositeAbscissa R hk P D at old
    change D-1/2 < p
    linarith only [(lt_div_iff₀ (sub_pos.mpr side)).mp slope,old]
  · change D-1/2 < p; linarith

/-- Lower side of M4b for adjacent actual mirrors with a two-unit threshold
step, using the exact rounding errors and no quantitative C5 constant. -/
theorem configTwo_keep_cross_mul {y z : ℕ} (hy : cutoff J i.val < y) (zy : z=y+1)
    (cap : z ≤ cutoff J (i.val+1)) (step : thresholdAt J i z=thresholdAt J i y+2)
    (idx : 2 ≤ mirrorIndex J i y) (ascending : (mirrorIndex J i y:ℝ) ≤ p) :
    let κ := mirrorRowError J i (mirrorDisplacement R hk P)
    let A := p-(mirrorIndex J i y:ℝ)
    (keepAt J i z:ℝ)*(κ y*(A+1)-(κ y)^2/2) <
      (keepAt J i y:ℝ)*(κ z*(A+2)-(κ z)^2/2) := by
  let κ := mirrorRowError J i (mirrorDisplacement R hk P)
  let v : ℝ := mirrorIndex J i y
  have bounds := actual_mirror_samples hJ i (by omega) order span R hk P (mirrorDisplacement_strictConvex hJ i hk order span R P)
  have py : 0 < κ y := bounds.pos y hy.le (by omega)
  have pz : 0 < κ z := bounds.pos z (by omega) cap
  have uy : κ y ≤ 1 := bounds.rounded y hy (by omega)
  have uz : κ z ≤ 1 := bounds.rounded z (by omega) cap
  have ad : mirrorIndex J i y ≤ y := Nat.find_min' _ le_rfl
  have bd : mirrorIndex J i z ≤ z := Nat.find_min' _ le_rfl
  have adj : mirrorIndex J i z+1=mirrorIndex J i y := by unfold thresholdAt at step; omega
  have adjR : (mirrorIndex J i z:ℝ)+1=v := by dsimp [v]; exact_mod_cast adj
  have base : (mirrorIndex J i z:ℝ)-1=v-2 := by linarith
  have two : (2:ℝ) ≤ v := by dsimp [v]; exact_mod_cast idx
  have yp := keepAt_smooth_increment hJ i hk order R P (by omega : y ≤ cutoff J (i.val+1)) (by omega : 0 < mirrorIndex J i y)
  have zp := keepAt_smooth_increment hJ i hk order R P cap (by omega : 0 < mirrorIndex J i z)
  change (keepAt J i y:ℝ) = smoothHeight m k (v-1+κ y)-smoothHeight m k (v-1) at yp
  change (keepAt J i z:ℝ) = smoothHeight m k (_+κ z)-_ at zp
  rw [base] at zp
  have sec := weighted_secants hJ i hk order span R P (a := v-2) (b := v-2+κ z)
    (c := v-1) (d := v-1+κ y) (by linarith) (by linarith) (by linarith)
    (by linarith) (by change v ≤ p at ascending; linarith)
  rw [← yp,← zp] at sec
  have posY : 0 < (v-1+κ y-(v-1))*(p-(v-1+(v-1+κ y))/2) := mul_pos (by linarith) (by change v ≤ p at ascending; linarith)
  have posZ : 0 < (v-2+κ z-(v-2))*(p-(v-2+(v-2+κ z))/2) := mul_pos (by linarith) (by change v ≤ p at ascending; linarith)
  change (keepAt J i z:ℝ)*(κ y*((p-v)+1)-(κ y)^2/2) < (keepAt J i y:ℝ)*(κ z*((p-v)+2)-(κ z)^2/2)
  linarith only [(div_lt_div_iff₀ posZ posY).mp sec]

/-- The log-height chord converts integer ratio bounds into the available
height budget at the actual keep. This uses the discrete peak of B. -/
theorem configTwo_height_budget {y : ℕ} (hy : cutoff J i.val < y)
    (cap : y ≤ cutoff J (i.val+1)) (idx : 0 < mirrorIndex J i y)
    {b U θ E : ℝ} (pE : 0 ≤ E) (pθ : 0 ≤ θ)
    (θlow : θ ≤ mirrorRowError J i (mirrorDisplacement R hk P) y)
    (one : 1 < U) (test : b*(U-1) ≤ E*(U^θ-1))
    (localRatio : prefixRatio J (i.val+1) (mirrorIndex J i y-1) ≤ U)
    (peak : prefixHeight J i.val (cutoff J (i.val-1)) ≤ b*prefixHeight J i.val (mirrorIndex J i y)) :
    prefixHeight J i.val (cutoff J (i.val-1)) ≤ E*keepAt J i y := by
  let v := mirrorIndex J i y
  let d := v-1
  let j : Fin m := ⟨i.val+1,by omega⟩
  let H := prefixHeight J j.val
  let κ := mirrorRowError J i (mirrorDisplacement R hk P) y
  let h := smoothHeight m k
  let Rv := H v/H d
  have dv : d+1=v := by dsimp [d,v]; omega
  have vcap : v ≤ cutoff J i.val := by
    apply Nat.find_min' _
    have val := prefixHeight_le_peak hJ i.isLt y
    unfold prefixHeight at val
    exact_mod_cast val
  have hv := prefixHeight_pos hJ i.isLt vcap
  have split := hilbert_prefix_difference hJ i d
  change (prefixSlice J i.val (d+1)).card = (prefixSlice J j.val (d+1)).card-(prefixSlice J j.val d).card at split
  rw [dv] at split
  have diff : prefixHeight J i.val v = H v-H d := by
    have pos := (prefix_nonempty_iff_le_cutoff hJ i v).2 vcap
    have cnt := Finset.card_pos.mpr pos
    unfold H prefixHeight
    rw [split,Nat.cast_sub (by omega)]
  have vd : v ≤ cutoff J j.val := by change v ≤ cutoff J (i.val+1); omega
  have dd : d ≤ cutoff J j.val := by omega
  have hd : 0 < H d := prefixHeight_pos hJ j.isLt dd
  have rv : 1 < Rv := (one_lt_div hd).mpr (by linarith only [hv,diff])
  have ru : Rv ≤ U := by change H (d+1)/H d ≤ U at localRatio; rwa [dv] at localRatio
  have samples := actual_mirror_samples hJ i j.isLt order span R hk P (mirrorDisplacement_strictConvex hJ i hk order span R P)
  have pk := samples.pos y hy.le cap
  have ku : κ ≤ 1 := samples.rounded y hy cap
  have dim : ((v:ℝ)-1) = d := by change _ = ((v-1:ℕ):ℝ); rw [Nat.cast_sub idx]; norm_num [v]
  have sample := keepAt_smooth_increment hJ i hk order R P cap idx
  change (keepAt J i y:ℝ)=h ((v:ℝ)-1+κ)-h ((v:ℝ)-1) at sample
  rw [dim] at sample
  have agree (u : ℕ) (le : u ≤ cutoff J j.val) : h u=H u :=
    smoothHeight_prefix hJ order ((prefix_nonempty_iff_le_cutoff hJ j u).2 le)
  have firstRoot := (firstRoot_cutoff R hJ j order).1
  have mem (u : ℕ) (le : u ≤ cutoff J j.val) : (u:ℝ) ∈ Ioo (-1) (r 0) :=
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) u],(Nat.cast_le.mpr le).trans_lt firstRoot⟩
  have chord := (smoothHeight_strictLogConcave R hk).concaveOn.2 (mem d dd) (mem v vd)
    (sub_nonneg.mpr ku) pk.le (by ring : 1-κ+κ=1)
  simp only [smul_eq_mul] at chord
  have stepR : (d:ℝ)+1=v := by exact_mod_cast dv
  rw [show (1-κ)*(d:ℝ)+κ*v=d+κ by linarith only [congrArg (fun x : ℝ => κ*x) stepR]] at chord
  change (1-κ)*log (h d)+κ*log (h v) ≤ log (h (d+κ)) at chord
  have hmid := smoothHeight_pos R hk (t := d+κ) (by linarith [(mem d dd).1])
    (by linarith [(mem v vd).2])
  rw [agree d dd,agree v vd] at chord
  have chord' : H d * Rv^κ ≤ h (d+κ) := by
    apply (log_le_log_iff (mul_pos hd (rpow_pos_of_pos (zero_lt_one.trans rv) _)) hmid).mp
    rw [log_mul hd.ne' (rpow_pos_of_pos (zero_lt_one.trans rv) _).ne',log_rpow (zero_lt_one.trans rv),
      show log Rv=log (H v)-log (H d) from log_div (prefixHeight_pos hJ j.isLt vd).ne' hd.ne']
    linarith only [chord]
  have inc := rpow_le_rpow_of_exponent_le rv.le θlow
  have neg := (Real.concaveOn_rpow pθ (θlow.trans ku)).neg.secant_mono (a := (1:ℝ)) (x := Rv) (y := U)
    (by norm_num) (by exact zero_le_one.trans rv.le) (by exact zero_le_one.trans one.le) rv.ne' one.ne' ru
  simp only [Pi.neg_apply,one_rpow,neg_sub_neg] at neg
  have secant : (U^θ-1)/(U-1) ≤ (Rv^θ-1)/(Rv-1) := by
    simpa only [← neg_div,neg_sub] using neg_le_neg neg
  have lower : b ≤ E*((Rv^θ-1)/(Rv-1)) := by
    apply le_trans (b := E*((U^θ-1)/(U-1)))
    · rw [← mul_div_assoc]; exact (le_div_iff₀ (sub_pos.mpr one)).mpr test
    · exact mul_le_mul_of_nonneg_left secant pE
  rw [← mul_div_assoc,le_div_iff₀ (sub_pos.mpr rv)] at lower
  rw [agree d dd] at sample
  have he : Rv*H d=H v := div_mul_cancel₀ _ hd.ne'
  calc
    _ ≤ b*(H v-H d) := diff ▸ peak
    _ ≤ E*((Rv^θ-1)*H d) := by
      rw [← he]; linarith only [mul_le_mul_of_nonneg_right lower hd.le]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ pE
      linarith only [chord',sample,mul_le_mul_of_nonneg_right inc hd.le]

end
/-- Comparing a rounding cell to its upper endpoint for the quadratic
primitive. The shifted intervals have lengths u and z, with z < u-1/2. -/
private theorem keep_cell_bound {A B u z t : ℝ} (AB : B ≤ A) (pB : 3/2 ≤ B)
    (pz : 0 < z) (gap : 1/2 < u-z) (ut : u ≤ t) (maxT : t ≤ 1) :
    (t*(B+1)-t^2/2)/((t-1/2)*(B+2)-(t-1/2)^2/2) ≤
      (u*(A+1)-u^2/2)/(z*(A+2)-z^2/2) := by
  let N := fun (a v : ℝ) => v*(a+1)-v^2/2
  let D := fun (a v : ℝ) => v*(a+2)-v^2/2
  have hhalf : (1:ℝ)/2 < u := by linarith
  have pd (a v : ℝ) (ha : B ≤ a) (hv : 0 < v) (lv : v ≤ 1) : 0 < D a v := by
    dsimp only [D]; rw [show v*(a+2)-v^2/2=v*(a+2-v/2) by ring]
    exact mul_pos hv (by linarith)
  have pp (a v : ℝ) (ha : B ≤ a) (hv : 0 < v) (lv : v ≤ 1) : 0 < N a v := by
    dsimp only [N]; rw [show v*(a+1)-v^2/2=v*(a+1-v/2) by ring]
    exact mul_pos hv (by linarith)
  change N B t/D B (t-1/2) ≤ N A u/D A z
  calc
    _ ≤ N B u/D B (u-1/2) := by
      apply (div_le_div_iff₀ (pd _ _ le_rfl (by linarith) (by linarith)) (pd _ _ le_rfl (by linarith) (by linarith))).mpr
      have pos : 0 ≤ (t-u)*(((B+1)/2+5/8)*((B+1)-(u+t)/2)+3/4*u*t) :=
        mul_nonneg (sub_nonneg.mpr ut) (add_nonneg (mul_nonneg (by linarith) (by linarith))
          (by apply mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)))
      dsimp [N,D]; linarith only [pos]
    _ ≤ N A u/D A (u-1/2) := by
      apply (div_le_div_iff₀ (pd _ _ le_rfl (by linarith) (by linarith)) (pd _ _ AB (by linarith) (by linarith))).mpr
      have pos : 0 ≤ (A-B)*u*(u-1/2)*(5/4) :=
        mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr AB) (by linarith)) (by linarith)) (by norm_num)
      dsimp [N,D]; linarith only [pos]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (pp _ _ AB (by linarith) (by linarith)).le (pd _ _ AB pz (by linarith))
      have pos : 0 ≤ (u-1/2-z)*(A+2-(u-1/2+z)/2) := mul_nonneg (by linarith) (by linarith)
      dsimp [D]; linarith only [pos]

/-- T9.1. The shifted two-step sum is at least five. If it ends at z,
its last step is two; otherwise both shifted steps end by y. -/
theorem configTwo_index_drop {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) (hi : i.val+1 < m) {y z a b : ℕ} {κ : ℕ → ℝ}
    (hy : cutoff J i.val < y) (zy : z=y+1) (az : a=z+1) (cap : a ≤ cutoff J (i.val+1))
    (one : thresholdAt J i z=thresholdAt J i y+2) (two : thresholdAt J i a=thresholdAt J i z+3)
    (hb : 0 < b) (by' : b ≤ y-cutoff J i.val) (trig : mirrorTrigger (thresholdAt J i) κ y a b) :
    mirrorIndex J i y+2 ≤ cutoff J i.val := by
  let D := cutoff J i.val
  let I := mirrorIndex J i
  have absolute (d : ℕ) : I d ≤ d := Nat.find_min' _ le_rfl
  have peak (d : ℕ) : I d ≤ D := by
    apply Nat.find_min' _
    have val := prefixHeight_le_peak hJ i.isLt d
    unfold prefixHeight at val
    exact_mod_cast val
  have shifted : thresholdAt J i (y-b)+5 ≤ thresholdAt J i (a-b) := by
    rcases trig with h | ⟨h,_⟩ <;> unfold chordDefect at h <;> omega
  unfold thresholdAt at shifted one two
  change y-b-I (y-b)+5 ≤ a-b-I (a-b) at shifted
  change z-I z=y-I y+2 at one
  change I y+2 ≤ D
  by_cases last : b=1
  · have lift : a-b=z := by omega
    rw [lift] at shifted
    have := peak (y-b)
    have := absolute (y-b)
    have := absolute z
    have := absolute y
    omega
  · have after : cutoff J i.val < a-b := by dsimp [D] at *; omega
    have rise := threshold_rise hJ i after (by omega : a-b ≤ y)
      ((prefix_nonempty_iff_le_cutoff hJ (⟨i.val+1,hi⟩ : Fin m) y).2 (by change y ≤ cutoff J (i.val+1); omega))
    unfold thresholdAt at rise
    change a-b-I (a-b)+2*(y-(a-b)) ≤ y-I y at rise
    have := peak (y-b)
    have := absolute (y-b)
    have := absolute (a-b)
    have := absolute y
    omega

/-- The lower endpoint used by every discrete DEC cell, now at the actual
trigger. The integer offset bound B can be chosen separately for each group. -/
theorem configTwo_keep_cell {m k y z a b : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) (hk : 0 < k) (order : i.val+1+k=m) (span : cutoff J i.val+2 ≤ cutoff J (i.val+1))
    {r : ℕ → ℝ} (R : MirrorRootSystem m k r) {p : ℝ} (P : HeightPeak (smoothHeight m k) (r 0) p)
    (hy : cutoff J i.val < y) (zy : z=y+1) (az : a=z+1) (cap : a ≤ cutoff J (i.val+1))
    (one : thresholdAt J i z=thresholdAt J i y+2) (two : thresholdAt J i a=thresholdAt J i z+3)
    (hb : 0 < b) (by' : b ≤ y-cutoff J i.val) (idx : 2 ≤ mirrorIndex J i y)
    {t : ℝ}
    (maxT : t ≤ 1) :
    let κ := mirrorRowError J i (mirrorDisplacement R hk P)
    mirrorTrigger (thresholdAt J i) κ y a b → (1:ℝ)/2 < κ y-κ z → κ y ≤ t →
    let s := min 3 (cutoff J i.val-mirrorIndex J i y)
    let B : ℝ := s-1/2
    (t*(B+1)-t^2/2)/((t-1/2)*(B+2)-(t-1/2)^2/2) < (keepAt J i y:ℝ)/keepAt J i z := by
  intro κ trig gap ut s B
  let I := mirrorIndex J i y
  let A := p-I
  have hi : i.val+1<m := by omega
  have drop := configTwo_index_drop hJ i hi hy zy az cap one two hb by' trig
  have lo : 2 ≤ s := by dsimp [s]; omega
  have group : s ≤ cutoff J i.val-mirrorIndex J i y := min_le_right ..
  have enough : (I:ℝ)+s ≤ cutoff J i.val := by
    dsimp [I]; exact_mod_cast (by omega : mirrorIndex J i y+s ≤ cutoff J i.val)
  have above := smoothPeak_lower_half hJ i hk order span R P
  have AB : B ≤ A := by dsimp [B,A]; linarith only [enough,above]
  have pB : 3/2 ≤ B := by
    have h : (2:ℝ) ≤ s := by exact_mod_cast lo
    dsimp [B]; linarith
  have ascending : (I:ℝ) ≤ p := by dsimp [A] at AB; linarith
  have cross := configTwo_keep_cross_mul hJ i hk order span R P hy zy (by omega) one idx ascending
  change (keepAt J i z:ℝ)*(κ y*(A+1)-(κ y)^2/2) < (keepAt J i y:ℝ)*(κ z*(A+2)-(κ z)^2/2) at cross
  have samples := actual_mirror_samples hJ i hi order span R hk P (mirrorDisplacement_strictConvex hJ i hk order span R P)
  have pz : 0 < κ z := samples.pos z (by omega) (by omega)
  have Z : 0 < (keepAt J i z:ℝ) := by
    exact_mod_cast keep_pos (i := i) ((prefix_nonempty_iff_le_cutoff hJ (⟨i.val+1,hi⟩ : Fin m) z).2 (by change z ≤ cutoff J (i.val+1); omega))
  refine (keep_cell_bound AB pB pz gap ut maxT).trans_lt ((div_lt_div_iff₀ ?_ Z).mpr ?_)
  · rw [show κ z*(A+2)-(κ z)^2/2=κ z*(A+2-κ z/2) by ring]
    exact mul_pos pz (by linarith)
  · linarith only [cross]

/-- A positive-index keep is covered by the integer peak of the preceding
row, so the location certificate can construct its first crossing. -/
theorem keepAt_le_discrete_peak {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) (positiveLevel : 0 < i.val) {y : ℕ} (idx : 0 < mirrorIndex J i y) :
    (keepAt J i y:ℝ) ≤ prefixHeight J i.val (cutoff J (i.val-1)) := by
  let v := mirrorIndex J i y
  have step : v-1+1=v := by dsimp [v]; omega
  have split := hilbert_prefix_difference hJ i (v-1)
  change (prefixSlice J i.val (v-1+1)).card = _ at split
  rw [step] at split
  have top : keepAt J i y ≤ (prefixSlice J i.val v).card := by
    rw [split]
    simp only [keepAt,if_neg (Nat.ne_of_gt idx)]
    exact Nat.sub_le_sub_right (height_at_mirror J i y) _
  have peak := prefixHeight_le_peak hJ (by omega : i.val-1 < m) v
  rw [show i.val-1+1=i.val by omega] at peak
  exact (by unfold prefixHeight; exact_mod_cast top : (keepAt J i y:ℝ) ≤ prefixHeight J i.val v).trans peak

/-- Compose the actual DEC lower bound with the first crossing and both
integer-ratio ceilings. No analytic rank comparison is assumed. -/
theorem configTwoCertificate_of_dec_cell {n k y z a b : ℕ} {J : Set (Mono (n+1))}
    (hJ : SquareStaircase J) (i : Fin (n+1)) (hk : 0 < k) (order : i.val+1+k=n+1)
    (span : cutoff J i.val+2 ≤ cutoff J (i.val+1)) {r : ℕ → ℝ}
    (R : MirrorRootSystem (n+1) k r) {p : ℝ} (P : HeightPeak (smoothHeight (n+1) k) (r 0) p)
    (hy : cutoff J i.val < y) (zy : z=y+1) (az : a=z+1) (cap : a ≤ cutoff J (i.val+1))
    (one : thresholdAt J i z=thresholdAt J i y+2) (two : thresholdAt J i a=thresholdAt J i z+3)
    (hb : 0 < b) (by' : b ≤ y-cutoff J i.val) (idx : 2 ≤ mirrorIndex J i y)
    {t θ U factor W : ℝ} {E V : ℚ} (maxT : t ≤ 1) (pθ : 0 ≤ θ) (pU : 1 < U)
    (factor_test : factor*(U-1) ≤ (E:ℝ)*(U^θ-1))
    (localRatio : prefixRatio J (i.val+1) (mirrorIndex J i y-1) ≤ U)
    (peak : prefixHeight J i.val (cutoff J (i.val-1)) ≤ factor*prefixHeight J i.val (mirrorIndex J i y))
    (room : cutoff J (i.val-1)+1 ≤ cutoff J i.val)
    (c : GrowthCrossingCertificate (n+1) (k+1) (cutoff J (i.val-1)) E V)
    (fourth : prefixRatio J i.val (cutoff J (i.val-3)-1) ≤ W) :
    let κ := mirrorRowError J i (mirrorDisplacement R hk P)
    mirrorTrigger (thresholdAt J i) κ y a b → (1:ℝ)/2 < κ y-κ z → θ ≤ κ y → κ y ≤ t →
    let B : ℝ := (min 3 (cutoff J i.val-mirrorIndex J i y):ℕ)-1/2
    (V:ℝ)+max ((1+1/(V:ℝ))*((V:ℝ)-1)^2) (2*(1-1/W)^2) ≤
      (t*(B+1)-t^2/2)/((t-1/2)*(B+2)-(t-1/2)^2/2) → ConfigTwoCertificate J i y z := by
  intro κ trig gap θlow ut B numeric
  have low := configTwo_keep_cell hJ i hk order span R P hy zy az cap one two hb by' idx maxT trig gap ut
  have hi : i.val+1<n+1 := by omega
  have deep := (t10_prefix_indices hJ hi span).1
  have below := keepAt_le_discrete_peak hJ i (by omega) (by omega : 0 < mirrorIndex J i y)
  have budget := configTwo_height_budget hJ i hk order span R P hy (by omega : y ≤ cutoff J (i.val+1))
    (by omega) (by exact_mod_cast c.budget_nonneg : 0 ≤ (E:ℝ)) pθ θlow pU factor_test localRatio peak
  have eqn : i.val-1+1=i.val := by omega
  obtain ⟨q,q2,qn,prev,hit,uq⟩ := c.sound (j := i.val-1) hJ (by omega) (by omega)
    (eqn ▸ room) (eqn ▸ below) (eqn ▸ budget)
  rw [eqn] at prev hit uq
  left
  refine ⟨q,q2,qn,prev,hit,fun j hj => ?_⟩
  exact ((t10_discrete_ceiling hJ (by omega) span q2 qn hj uq fourth).trans_le numeric).le.trans low.le

end F4Support.SquareMQ
