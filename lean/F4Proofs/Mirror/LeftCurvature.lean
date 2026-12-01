import F4Proofs.Mirror.MirrorInflection

namespace F4Support.SquareMQ
open Real Set Filter Topology
open scoped ContDiff

section
variable {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r) (hk : 0 < k)
  {p : ℝ} (P : HeightPeak (smoothHeight m k) (r 0) p)
include R hk P

/-- C1. Between the left endpoint and the peak the derivative is
positive and strictly log-concave. -/
theorem smoothHeight_deriv_strictLogConcave :
    StrictConcaveOn ℝ (Ioo (-1) p) (fun x => log (deriv (smoothHeight m k) x)) := by
  let G := mirrorLogHeight m k
  let h := smoothHeight m k
  let F := fun t => log (deriv h t)
  have interiorRow {x : ℝ} (hx : x ∈ Ioo (-1) p) : x ∈ Ioo (-1) (r 0) :=
    ⟨hx.1,hx.2.trans P.interior.2⟩
  have first {x : ℝ} (hx : x ∈ Ioo (-1) p) :
      F x = G x + log (deriv G x) := by
    have pos := smoothHeight_pos R hk hx.1 (interiorRow hx).2
    have dp := (mirrorLogHeight_slopes R hk P (interiorRow hx)).1 hx.2
    have eqn : deriv G x = deriv h x / h x :=
      (((smoothHeight_contDiff m k (n := 1)).differentiable one_ne_zero x).hasDerivAt.log pos.ne').deriv
    have prod := (eq_div_iff pos.ne').mp eqn
    dsimp only [F]; rw [← prod,log_mul dp.ne' pos.ne']; dsimp only [G,mirrorLogHeight,h]; ring
  have derivF {x : ℝ} (hx : x ∈ Ioo (-1) p) :
      HasDerivAt F (deriv G x + deriv (deriv G) x / deriv G x) x := by
    have ag := mirrorLogHeight_analyticAt R hk (interiorRow hx)
    have dp := (mirrorLogHeight_slopes R hk P (interiorRow hx)).1 hx.2
    apply (ag.differentiableAt.hasDerivAt.add (ag.deriv.differentiableAt.hasDerivAt.log dp.ne')).congr_of_eventuallyEq
    exact Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) fun _ ht => first ht
  apply strictConcaveOn_of_deriv2_neg' (convex_Ioo _ _) (fun x hx => (derivF hx).continuousAt.continuousWithinAt)
  intro x hx
  have ag := mirrorLogHeight_analyticAt R hk (interiorRow hx)
  have dp := (mirrorLogHeight_slopes R hk P (interiorRow hx)).1 hx.2
  have d₂ := ag.deriv.differentiableAt.hasDerivAt
  have d₃ := ag.deriv.deriv.differentiableAt.hasDerivAt
  have second := (d₂.add (d₃.div d₂ dp.ne')).congr_of_eventuallyEq
    (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) fun _ ht => (derivF ht).deriv)
  change deriv (deriv F) x < 0
  rw [second.deriv]
  let D := deriv G x
  let M := -deriv (deriv G) x
  let W := deriv (deriv (deriv G)) x
  have pD : 0 < D := dp
  have pM : 0 < M := by
    simpa only [M,G,show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero] using
      neg_pos.mpr (mirrorLogHeight_curvature R hk (interiorRow hx))
  have up : W < 2*M*√M := by
    simpa only [W,M,G,show 3=2+1 by decide,show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero]
      using mirrorLogHeight_third_upper R hk (interiorRow hx)
  change deriv (deriv G) x+(W*D-deriv (deriv G) x*deriv (deriv G) x)/D^2 < 0
  rw [show deriv (deriv G) x = -M from (neg_neg _).symm]
  rw [add_comm,← sub_eq_add_neg,sub_neg]
  apply (div_lt_iff₀ (sq_pos_of_pos pD)).mpr
  have sq := mul_nonneg pM.le (sq_nonneg (D-√M))
  have eqn := congrArg (fun y : ℝ => M*y) (sq_sqrt pM.le)
  nlinarith only [mul_lt_mul_of_pos_right up pD,sq,eqn]

/-- C1. A row that is convex at zero has exactly one left inflection.
The assertions on either side include the entire interval up to the
first root. The positive-curvature test below supplies the premise on
every eligible row. -/
theorem smoothHeight_inflection_signs (root : 1 ≤ r 0) (peak : 0 < p)
    (initial : 0 < iteratedDeriv 2 (smoothHeight m k) 0) :
    ∃ t ∈ Ioo 0 p, iteratedDeriv 2 (smoothHeight m k) t = 0 ∧
      (∀ x ∈ Ioo (-1) t, 0 < iteratedDeriv 2 (smoothHeight m k) x) ∧
      ∀ x ∈ Ioo t (r 0), iteratedDeriv 2 (smoothHeight m k) x < 0 := by
  let h := smoothHeight m k
  let H := iteratedDeriv 2 h
  have hp : H p < 0 := smoothHeight_right_curvature R hk root P le_rfl P.interior.2
  have cont : Continuous H := (smoothHeight_contDiff m k (n := 2)).continuous_iteratedDeriv 2 le_rfl
  obtain ⟨t,ht,zero⟩ := intermediate_value_Ioo' peak.le cont.continuousOn
    (show 0 ∈ Ioo (H p) (H 0) from ⟨hp,initial⟩)
  have factor {x : ℝ} (hx : x ∈ Ioo (-1) p) :
      ∃ c > 0, H x = c*inflectionMargin m k x := by
    have xi : x ∈ Ioo (-1) (r 0) := ⟨hx.1,hx.2.trans P.interior.2⟩
    have pos := smoothHeight_pos R hk xi.1 xi.2
    have dp := (mirrorLogHeight_slopes R hk P xi).1 hx.2
    have pM := neg_pos.mpr (mirrorLogHeight_curvature R hk xi)
    refine ⟨h x*(deriv (mirrorLogHeight m k) x+√(-iteratedDeriv 2 (mirrorLogHeight m k) x)),
      mul_pos pos (add_pos dp (sqrt_pos_of_pos pM)),?_⟩
    dsimp only [H,h,inflectionMargin]
    rw [smoothHeight_second_from_log R hk xi,mul_assoc]
    congr 1
    nlinarith only [sq_sqrt pM.le]
  have left : t ∈ Ioo (-1) p := ⟨by linarith [ht.1],ht.2⟩
  have ti : t ∈ Ioo (-1) (r 0) := ⟨left.1,ht.2.trans P.interior.2⟩
  obtain ⟨c,hc,eqn⟩ := factor left
  have margin : inflectionMargin m k t=0 := (mul_eq_zero.mp (eqn.symm.trans zero)).resolve_left hc.ne'
  refine ⟨t,ht,zero,?_,?_⟩
  · intro x hx
    obtain ⟨d,hd,hx'⟩ := factor ⟨hx.1,hx.2.trans ht.2⟩
    change 0 < H x
    rw [hx']; apply mul_pos hd
    exact margin ▸ inflectionMargin_strictAnti R hk ⟨hx.1,hx.2.trans ti.2⟩ ti hx.2
  · intro x hx
    by_cases xp : x < p
    · obtain ⟨d,hd,hx'⟩ := factor ⟨left.1.trans hx.1,xp⟩
      change H x < 0
      rw [hx']; apply mul_neg_of_pos_of_neg hd
      exact margin ▸ inflectionMargin_strictAnti R hk ti ⟨left.1.trans hx.1,hx.2⟩ hx.1
    · exact smoothHeight_right_curvature R hk root P (le_of_not_gt xp) hx.2

end

theorem smoothHeight_inflection_of_span {m k : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) (hk : 0 < k) (order : i.val+1+k=m)
    (span : cutoff J i.val+2 ≤ cutoff J (i.val+1)) {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    {p : ℝ} (P : HeightPeak (smoothHeight m k) (r 0) p) :
    ∃ t ∈ Ioo 0 p, iteratedDeriv 2 (smoothHeight m k) t = 0 ∧
      (∀ x ∈ Ioo (-1) t, 0 < iteratedDeriv 2 (smoothHeight m k) x) ∧
      ∀ x ∈ Ioo t (r 0), iteratedDeriv 2 (smoothHeight m k) x < 0 := by
  let j : Fin m := ⟨i.val+1,by omega⟩
  have cap := (firstRoot_cutoff R hJ j order).1
  have peak := peak_lower_of_span hJ i order ((prefix_nonempty_iff_le_cutoff hJ j _).mpr span)
  have old : (1:ℝ) ≤ cutoff J i.val := by exact_mod_cast (by omega : 1 ≤ cutoff J i.val)
  have large : 2*(k:ℝ)+3 ≤ r 0 := le_trans (b := (cutoff J j.val:ℝ))
    (by exact_mod_cast (by dsimp [j]; omega : 2*k+3 ≤ cutoff J j.val)) cap.le
  obtain ⟨seven,one,_,_⟩ := mirror_span_regimes hJ i j.isLt order span
  have dim : 14 ≤ m := by by_cases eq : k=1; exact one eq; omega
  have near := (smoothPeak_location R hJ i j.isLt order (by omega) P).1
  apply smoothHeight_inflection_signs R hk P (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith only [old,near])
  exact smoothHeight_negative_left_curvature R hk dim large ⟨by norm_num,le_rfl⟩

end F4Support.SquareMQ
