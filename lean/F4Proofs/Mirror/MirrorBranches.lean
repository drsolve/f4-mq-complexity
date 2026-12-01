import F4Proofs.Mirror.MirrorRoots
import F4Proofs.Mirror.MirrorIndex
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace F4Support.SquareMQ
open Polynomial Set Finset Real

private theorem logGamma_affine {s : Set ℝ} (hs : Convex ℝ s) (u v : ℝ)
    (pos : ∀ x ∈ s, 0 < u*x+v) : ConvexOn ℝ s (fun x => log (Gamma (u*x+v))) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab => ?_⟩
  have h := convexOn_log_Gamma.2 (pos x hx) (pos y hy) ha hb hab
  simp only [smul_eq_mul,Function.comp_apply] at h ⊢
  rwa [show a*(u*x+v)+b*(u*y+v)=u*(a*x+b*y)+v by linear_combination v*hab] at h

/-- Strict log-concavity on the entire first positive branch follows
from the real root factors and log-convexity of each Gamma denominator. -/
theorem smoothHeight_strictLogConcave {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (hk : 0 < k) : StrictConcaveOn ℝ (Ioo (-1) (r 0)) (fun x => log (smoothHeight m k x)) := by
  let I := Ioo (-1) (r 0)
  let f (i : ℕ) (x : ℝ) := 1-x*(r i)⁻¹
  have pos (i : ℕ) (ik : i < k) (x : ℝ) (hx : x ∈ I) : 0 < f i x := by
    have lt : x < r i := by
      rcases Nat.eq_zero_or_pos i with rfl | nonzero
      · exact hx.2
      · linarith [hx.2,R.separated 0 i nonzero ik]
    dsimp [f]; rw [← div_eq_mul_inv]
    exact sub_pos.mpr ((div_lt_one (R.pos i ik)).mpr lt)
  have term (i : ℕ) (ik : i < k) : StrictConcaveOn ℝ I (fun x => log (f i x)) := by
    refine ⟨convex_Ioo _ _,fun x hx y hy xy a b ha hb hab => ?_⟩
    have inj : f i x ≠ f i y := by
      intro h
      apply xy
      exact mul_right_cancel₀ (inv_ne_zero (R.pos i ik).ne') (by dsimp [f] at h; linarith)
    have h := strictConcaveOn_log_Ioi.2 (pos i ik x hx) (pos i ik y hy) inj ha hb hab
    simp only [smul_eq_mul] at h ⊢
    rwa [show a*f i x+b*f i y=f i (a*x+b*y) by dsimp [f]; linear_combination hab] at h
  have sums (a : ℕ) (ha : a+1 ≤ k) :
      StrictConcaveOn ℝ I (fun x => ∑ i ∈ range (a+1), log (f i x)) := by
    induction a with
    | zero => simpa using term 0 hk
    | succ a ih => simpa only [sum_range_succ (n := a+1),Pi.add_def] using
        (ih (by omega)).add (term (a+1) (by omega))
  have terms := sums (k-1) (by omega)
  rw [show k-1+1=k by omega] at terms
  let C₀ : ℝ := m.factorial * (krawtchoukFactor m k).eval 0
  have cpos : 0 < C₀ := mul_pos (by positivity) (krawtchoukFactor_zero_pos m k)
  have first : ConvexOn ℝ I (fun x => log (Gamma (x+1))) :=
    by simpa using logGamma_affine (s := I) (convex_Ioo _ _) 1 1
         (fun x hx => by have := hx.1; simp; linarith)
  have last : ConvexOn ℝ I (fun x => log (Gamma ((m:ℝ)+k+1-x))) := by
    simpa only [neg_one_mul,neg_add_eq_sub] using
      logGamma_affine (s := I) (convex_Ioo _ _) (-1) ((m:ℝ)+k+1)
        (fun x hx => by have := hx.2; linarith [R.below 0 hk])
  apply (((terms.add_const (log C₀)).sub_convexOn first).sub_convexOn last).congr
  intro x hx
  have eval := congrArg (Polynomial.eval x) R.factor
  simp only [normalizedRootProduct,eval_mul,eval_prod,eval_C,eval_sub,eval_X,eval_one] at eval
  have h (i) (hi : i ∈ range k) := pos i (mem_range.mp hi) x hx
  have g₁ := Gamma_pos_of_pos (show 0 < x+1 by linarith [hx.1])
  have g₂ := Gamma_pos_of_pos (show 0 < (m:ℝ)+k+1-x by linarith [hx.2,R.below 0 hk])
  have prodPos := prod_pos h
  have ident : smoothHeight m k x = C₀*(∏ i ∈ range k, f i x)*(Gamma (x+1))⁻¹*
      (Gamma ((m:ℝ)+k+1-x))⁻¹ := by unfold smoothHeight; rw [eval]; dsimp only [C₀,f]; ring
  dsimp only [Pi.sub_apply,Pi.add_apply]
  rw [ident,log_mul (by positivity) (inv_ne_zero g₂.ne'),log_mul (by positivity) (inv_ne_zero g₁.ne'),
    log_mul cpos.ne' prodPos.ne', log_prod (fun i hi => (h i hi).ne'), log_inv,log_inv]
  ring

theorem smoothHeight_continuousOn {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (hk : 0 < k) : ContinuousOn (smoothHeight m k) (Icc (-1) (r 0)) := by
  intro x hx
  have gc (y : ℝ) (hy : 0 < y) : ContinuousAt Gamma y :=
    (Real.differentiableAt_Gamma (fun a => by have := Nat.cast_nonneg (α := ℝ) a; linarith)).continuousAt
  have g₁ := gc (x+1+1) (by linarith [hx.1])
  have g₂ := gc ((m:ℝ)+k+1-x) (by linarith [hx.2,R.below 0 hk])
  have g₁' := Gamma_pos_of_pos (show 0 < x+1+1 by linarith [hx.1])
  have g₂' := Gamma_pos_of_pos (show 0 < (m:ℝ)+k+1-x by linarith [hx.2,R.below 0 hk])
  have trans : ContinuousAt (fun t : ℝ => Gamma (t+1+1)) x := g₁.comp (f := fun t : ℝ => t+1+1) (x := x) (by fun_prop)
  have refl : ContinuousAt (fun t : ℝ => Gamma ((m:ℝ)+k+1-t)) x := g₂.comp (f := fun t : ℝ => (m:ℝ)+k+1-t) (x := x) (by fun_prop)
  unfold smoothHeight
  have extend : (fun t : ℝ => (Gamma (t+1))⁻¹) =
      fun t => (t+1)*(Gamma (t+1+1))⁻¹ := funext (fun t => inv_gamma_step (t+1))
  change ContinuousWithinAt (fun t : ℝ => m.factorial * (krawtchoukFactor m k).eval t *
    (fun u : ℝ => (Gamma (u+1))⁻¹) t * (Gamma ((m:ℝ)+k+1-t))⁻¹) _ x
  rw [extend]
  exact ((continuousAt_const.mul (krawtchoukFactor m k).continuousAt).mul
    ((continuousAt_id.add continuousAt_const).mul (trans.inv₀ g₁'.ne')) |>.mul
      (refl.inv₀ g₂'.ne')).continuousWithinAt

/-- Both closed branches include the peak and the zero-height endpoint. -/
structure HeightPeak (h : ℝ → ℝ) (endpt peak : ℝ) : Prop where
  interior : peak ∈ Ioo (-1) endpt
  rising : StrictMonoOn h (Icc (-1) peak)
  falling : StrictAntiOn h (Icc peak endpt)

theorem smoothHeight_peak {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r) (hk : 0 < k) :
    ∃ peak, HeightPeak (smoothHeight m k) (r 0) peak := by
  let h := smoothHeight m k
  let I := Ioo (-1) (r 0)
  have root := R.pos 0 hk
  have left : h (-1)=0 := by simp [h,smoothHeight]
  have right : h (r 0)=0 := by simp [h,smoothHeight,R.roots 0 hk]
  have pos (x : ℝ) (hx : x ∈ I) : 0 < h x := smoothHeight_pos R hk hx.1 hx.2
  have conc := smoothHeight_strictLogConcave R hk
  obtain ⟨p,pm,maxp⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith : -1 ≤ r 0))
    (smoothHeight_continuousOn R hk)
  have maxH (x : ℝ) (hx : x ∈ Icc (-1) (r 0)) : h x ≤ h p := maxp hx
  have hp := (pos 0 ⟨by norm_num,root⟩).trans_le (maxH 0 ⟨by norm_num,root.le⟩)
  have pi : p ∈ I := ⟨lt_of_le_of_ne pm.1 (by rintro rfl; linarith),
    lt_of_le_of_ne pm.2 (by rintro rfl; linarith)⟩
  have maxLog : IsMaxOn (fun x => log (h x)) I p :=
    fun x hx => log_le_log (pos x hx) (maxH x ⟨hx.1.le,hx.2.le⟩)
  have strict (x : ℝ) (hx : x ∈ I) (ne : x ≠ p) : log (h x) < log (h p) := by
    apply lt_of_le_of_ne (maxLog hx)
    intro eq
    exact ne (conc.eq_of_isMaxOn (fun y hy => (maxLog hy).trans_eq eq.symm) maxLog hx pi)
  refine ⟨p,⟨pi,?_,?_⟩⟩
  · intro x hx y hy xy
    have yi : y ∈ I := ⟨hx.1.trans_lt xy,hy.2.trans_lt pi.2⟩
    rcases hx.1.eq_or_lt with rfl | xl
    · change h (-1) < h y; rw [left]; exact pos _ yi
    have xi : x ∈ I := ⟨xl,xy.trans yi.2⟩
    rcases hy.2.eq_or_lt with rfl | yp
    · exact (log_lt_log_iff (pos _ xi) hp).mp (strict _ xi xy.ne)
    have ord := conc.concaveOn.strictMonoOn pi yp (strict _ yi yp.ne)
    exact (log_lt_log_iff (pos _ xi) (pos _ yi)).mp (ord ⟨xi,xy.le⟩ ⟨yi,show y ≤ y from le_rfl⟩ xy)
  · intro x hx y hy xy
    have xi : x ∈ I := ⟨pi.1.trans_le hx.1,xy.trans_le hy.2⟩
    rcases hy.2.eq_or_lt with rfl | yr
    · change h (r 0) < h x; rw [right]; exact pos _ xi
    have yi : y ∈ I := ⟨xi.1.trans xy,yr⟩
    rcases hx.1.eq_or_lt with rfl | px
    · exact (log_lt_log_iff (pos _ yi) hp).mp (strict _ yi xy.ne')
    have ord := conc.concaveOn.strictAntiOn pi px (strict _ xi px.ne')
    exact (log_lt_log_iff (pos _ yi) (pos _ xi)).mp (ord ⟨xi,show x ≤ x from le_rfl⟩ ⟨yi,xy.le⟩ xy)



/-- The opposite branch is selected by the side of the peak, including
the peak itself where the unique equal-height point is the peak. -/
def OppositePoint {h : ℝ → ℝ} {endpt peak : ℝ} (_ : HeightPeak h endpt peak) (x u : ℝ) : Prop :=
  h u = h x ∧ (if peak ≤ x then u ∈ Icc (-1) peak else u ∈ Icc peak endpt)

theorem HeightPeak.opposite_unique {h : ℝ → ℝ} {endpt peak : ℝ} (P : HeightPeak h endpt peak)
    (cont : ContinuousOn h (Icc (-1) endpt)) (zeros : h (-1) = h endpt)
    {x : ℝ} (hx : x ∈ Icc (-1) endpt) : ∃! u, OppositePoint P x u := by
  obtain ⟨lp,pr⟩ := P.interior
  by_cases right : peak ≤ x
  · have xr : x ∈ Icc peak endpt := ⟨right,hx.2⟩
    have lower := P.falling.antitoneOn xr (right_mem_Icc.mpr pr.le) hx.2
    have upper := P.falling.antitoneOn (left_mem_Icc.mpr pr.le) xr right
    obtain ⟨u,hu,eq⟩ := intermediate_value_Icc lp.le (cont.mono (Icc_subset_Icc_right pr.le))
      (show h x ∈ Set.Icc _ _ from ⟨zeros ▸ lower,upper⟩)
    refine ⟨u,⟨eq,by simpa [right] using hu⟩,?_⟩
    rintro v ⟨veq,vm⟩
    exact P.rising.injOn (by simpa [right] using vm) hu (veq.trans eq.symm)
  · have xl : x ∈ Icc (-1) peak := ⟨hx.1,(lt_of_not_ge right).le⟩
    have lower := P.rising.monotoneOn (left_mem_Icc.mpr lp.le) xl hx.1
    have upper := P.rising.monotoneOn xl (right_mem_Icc.mpr lp.le) xl.2
    obtain ⟨u,hu,eq⟩ := intermediate_value_Icc' pr.le (cont.mono (Icc_subset_Icc_left lp.le))
      (show h x ∈ Set.Icc _ _ from ⟨zeros ▸ lower,upper⟩)
    refine ⟨u,⟨eq,by simpa [right] using hu⟩,?_⟩
    rintro v ⟨veq,vm⟩
    exact P.falling.injOn (by simpa [right] using vm) hu (veq.trans eq.symm)

theorem smoothHeight_opposite {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r) (hk : 0 < k)
    {p : ℝ} (P : HeightPeak (smoothHeight m k) (r 0) p) {x : ℝ} (hx : x ∈ Icc (-1) (r 0)) :
    ∃! u, OppositePoint P x u :=
  P.opposite_unique (smoothHeight_continuousOn R hk) (by simp [smoothHeight,R.roots 0 hk]) hx

/-- The two comparisons defining the integer peak, expressed on the
continuous row. At D=0 the left neighbour has height zero. -/
private theorem peak_neighbors {m k : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) (hi : i.val+1<m) (order : i.val+1+k=m)
    (span : cutoff J i.val+1 ≤ cutoff J (i.val+1)) :
    let D : ℝ := cutoff J i.val
    smoothHeight m k (D-1) < smoothHeight m k D ∧ smoothHeight m k (D+1) ≤ smoothHeight m k D := by
  let D := cutoff J i.val
  have sample (t : ℕ) (ht : t ≤ D+1) := smoothHeight_prefix hJ order
    ((prefix_nonempty_iff_le_cutoff hJ ⟨i.val+1,hi⟩ t).2 (ht.trans span))
  change smoothHeight m k ((D:ℝ)-1) < smoothHeight m k D ∧ _
  constructor
  · by_cases zero : D=0
    · rw [zero]
      simp [smoothHeight, krawtchoukFactor_zero_pos, Nat.factorial_pos,
        Real.Gamma_pos_of_pos (show 0 < (m:ℝ)+k+1 by positivity)]
    have hd : D-1+1=D := by omega
    have split := hilbert_prefix_difference hJ i (D-1)
    rw [hd] at split
    have nonempty := card_pos.mpr ((prefix_nonempty_iff_le_cutoff hJ i D).2 le_rfl)
    have inc : (prefixSlice J (i.val+1) (D-1)).card < (prefixSlice J (i.val+1) D).card := by omega
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ D),sample (D-1) (by omega),sample D (by omega)]
    exact_mod_cast inc
  · have empty : prefixSlice J i.val (D+1)=∅ := not_nonempty_iff_eq_empty.mp
      (fun h => Nat.not_succ_le_self D ((prefix_nonempty_iff_le_cutoff hJ i (D+1)).mp h))
    have split := hilbert_prefix_difference hJ i D
    rw [empty,Finset.card_empty] at split
    change smoothHeight m k ((D:ℝ)+1) ≤ smoothHeight m k D
    rw [← Nat.cast_add_one,sample (D+1) le_rfl,sample D (by omega)]
    exact_mod_cast Nat.sub_eq_zero_iff_le.mp split.symm

/-- The integer peak D lies less than one unit from the smooth peak. -/
theorem smoothPeak_location {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    {J : Set (Mono m)} (hJ : SquareStaircase J) (i : Fin m) (hi : i.val+1<m)
    (order : i.val+1+k=m) (span : cutoff J i.val+1 ≤ cutoff J (i.val+1)) {p : ℝ}
    (P : HeightPeak (smoothHeight m k) (r 0) p) :
    (cutoff J i.val : ℝ)-1 < p ∧ p < (cutoff J i.val : ℝ)+1 := by
  let D : ℝ := cutoff J i.val
  obtain ⟨inc,dec⟩ := peak_neighbors hJ i hi order span
  have cap := (firstRoot_cutoff R hJ ⟨i.val+1,hi⟩ order).1
  have room : D+1 < r 0 := lt_of_le_of_lt (by dsimp [D]; exact_mod_cast span) cap
  have nonneg : 0 ≤ D := Nat.cast_nonneg _
  constructor
  · by_contra! earlier
    exact inc.asymm (P.falling (a := D-1) (b := D) ⟨earlier,by linarith⟩
      ⟨by change p ≤ D-1 at earlier; linarith,by linarith⟩ (by linarith))
  · by_contra! later
    exact (not_lt_of_ge dec) (P.rising (a := D) (b := D+1)
      ⟨by linarith,by change D+1 ≤ p at later; linarith⟩ ⟨by linarith,later⟩ (by linarith))

/-- Rounding the equal-height point recovers the exact integer threshold.
If its lower neighbour is -1 the positive height excludes that endpoint. -/
theorem smoothMirror_floor {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    {J : Set (Mono m)} (hJ : SquareStaircase J) (i : Fin m) (hi : i.val+1<m)
    (order : i.val+1+k=m) {d : ℕ} (hd : cutoff J i.val < d) (cap : d ≤ cutoff J (i.val+1))
    {p u : ℝ} (P : HeightPeak (smoothHeight m k) (r 0) p) (opp : OppositePoint P d u) :
    ⌊(d:ℝ)-u⌋ = (thresholdAt J i d : ℤ) := by
  have hk : 0 < k := by omega
  have endpt := (firstRoot_cutoff R hJ ⟨i.val+1,hi⟩ order).1
  change (cutoff J (i.val+1) : ℝ) < r 0 at endpt
  have dend : (d:ℝ) < r 0 := (Nat.cast_le.mpr cap).trans_lt endpt
  have near := (smoothPeak_location R hJ i hi order (by omega) P).2
  have pd : p < d := near.trans_le (by exact_mod_cast hd)
  obtain ⟨equal,side⟩ := opp
  rw [if_pos pd.le] at side
  let q := mirrorIndex J i d
  have qd : q ≤ d := Nat.find_min' _ le_rfl
  have sample (t : ℕ) (ht : t ≤ d) := smoothHeight_prefix hJ order
    ((prefix_nonempty_iff_le_cutoff hJ ⟨i.val+1,hi⟩ t).2 (ht.trans cap))
  have left : u ≤ q := by
    by_contra! early
    have less := P.rising (a := (q:ℝ)) (b := u)
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) q],early.le.trans side.2⟩ side early
    rw [equal,sample q qd,sample d le_rfl] at less
    exact (not_lt_of_ge (height_at_mirror J i d)) (by exact_mod_cast less)
  have right : (q:ℝ)-1 < u := by
    by_cases zero : q=0
    · have pos := smoothHeight_pos R hk (t := d) (by linarith [Nat.cast_nonneg (α := ℝ) d]) dend
      have ne : u ≠ -1 := by
        rintro rfl
        rw [show smoothHeight m k (-1)=0 by simp [smoothHeight]] at equal
        exact pos.ne' equal.symm
      simpa [zero] using lt_of_le_of_ne side.1 ne.symm
    let a := q-1
    have aq : a < q := by dsimp [a]; omega
    have ad : (a:ℝ) < d := by exact_mod_cast aq.trans_le qd
    have lt : (prefixSlice J (i.val+1) a).card < (prefixSlice J (i.val+1) d).card := by
      by_contra! ge
      exact (not_le_of_gt aq) (Nat.find_min' _ ge)
    have below : smoothHeight m k a < smoothHeight m k d := by
      rw [sample a (by omega),sample d le_rfl]; exact_mod_cast lt
    have ap : (a:ℝ) < p := by
      by_contra! le
      exact below.asymm (P.falling ⟨le,ad.le.trans dend.le⟩ ⟨pd.le,dend.le⟩ ad)
    have au : (a:ℝ) < u := by
      by_contra! le
      have cmp := P.rising.monotoneOn side ⟨side.1.trans le,ap.le⟩ le
      rw [equal] at cmp
      exact (not_lt_of_ge cmp) below
    simpa only [a,Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one] using au
  apply Int.floor_eq_iff.mpr
  change ((↑(d-q) : ℤ):ℝ) ≤ (d:ℝ)-u ∧ (d:ℝ)-u < ((↑(d-q) : ℤ):ℝ)+1
  rw [Int.cast_natCast,Nat.cast_sub qd]
  constructor <;> linarith

/-- The zero-offset exception in L1. The error is 1+u-D here since
the integer threshold vanishes. Equality at the right neighbour is allowed. -/
theorem smoothMirror_endpoint {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    {J : Set (Mono m)} (hJ : SquareStaircase J) (i : Fin m) (hi : i.val+1<m)
    (order : i.val+1+k=m) (span : cutoff J i.val+1 ≤ cutoff J (i.val+1))
    {p u : ℝ} (P : HeightPeak (smoothHeight m k) (r 0) p)
    (opp : OppositePoint P (cutoff J i.val) u) :
    let D : ℝ := cutoff J i.val
    D-1 < u ∧ u ≤ D+1 ∧ (u ≤ D ↔ p ≤ D) := by
  let D : ℝ := cutoff J i.val
  obtain ⟨inc,dec⟩ := peak_neighbors hJ i hi order span
  obtain ⟨lower,upper⟩ := smoothPeak_location R hJ i hi order span P
  change D-1 < p at lower
  change p < D+1 at upper
  have room := (firstRoot_cutoff R hJ ⟨i.val+1,hi⟩ order).1
  have endpt : D+1 < r 0 := lt_of_le_of_lt (by dsimp [D]; exact_mod_cast span) room
  have nonneg : 0 ≤ D := Nat.cast_nonneg _
  obtain ⟨equal,side⟩ := opp
  change _ = smoothHeight m k D at equal
  change D-1 < u ∧ u ≤ D+1 ∧ (u ≤ D ↔ p ≤ D)
  by_cases right : p ≤ D
  · rw [if_pos right] at side
    have uD := side.2.trans right
    refine ⟨?_,by linarith,iff_of_true uD right⟩
    by_contra! small
    have cmp := P.rising.monotoneOn side ⟨by change -1 ≤ D-1; linarith,lower.le⟩ small
    exact (not_lt_of_ge (equal ▸ cmp)) inc
  · rw [if_neg right] at side
    have Du := (lt_of_not_ge right).trans_le side.1
    refine ⟨by linarith,?_,iff_of_false Du.not_ge right⟩
    by_contra! large
    have cmp := P.falling (a := D+1) ⟨upper.le,endpt.le⟩ side large
    exact (not_lt_of_ge dec) (equal ▸ cmp)

end F4Support.SquareMQ
