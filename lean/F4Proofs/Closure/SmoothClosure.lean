import F4Proofs.Mirror.MirrorBranches
import F4Proofs.Closure.WitnessClosure

namespace F4Support.SquareMQ
open Set

noncomputable def oppositeAbscissa {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (hk : 0 < k) {p : ℝ} (P : HeightPeak (smoothHeight m k) (r 0) p) (x : ℝ) : ℝ :=
  if hx : x ∈ Icc (-1) (r 0) then (smoothHeight_opposite R hk P hx).exists.choose else x

noncomputable def mirrorDisplacement {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (hk : 0 < k) {p : ℝ} (P : HeightPeak (smoothHeight m k) (r 0) p) (x : ℝ) :=
  x-oppositeAbscissa R hk P x

theorem oppositeAbscissa_spec {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (hk : 0 < k) {p : ℝ} (P : HeightPeak (smoothHeight m k) (r 0) p)
    {x : ℝ} (hx : x ∈ Icc (-1) (r 0)) : OppositePoint P x (oppositeAbscissa R hk P x) := by
  rw [oppositeAbscissa,dif_pos hx]
  exact (smoothHeight_opposite R hk P hx).exists.choose_spec

/-- Strict convexity and the exchange of the two equal-height points
give the needed secant bound directly. Bracket a height attained between
0 and the peak and again between the peak and a. -/
theorem mirrorDisplacement_peak_slope {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (hk : 0 < k) {p : ℝ} (P : HeightPeak (smoothHeight m k) (r 0) p) (p0 : 0 < p)
    (cv : StrictConvexOn ℝ (Ico 0 (r 0)) (mirrorDisplacement R hk P))
    {a : ℝ} (pa : p < a) (aR : a < r 0) :
    2 < (mirrorDisplacement R hk P a-mirrorDisplacement R hk P p)/(a-p) := by
  let h := smoothHeight m k
  let c := mirrorDisplacement R hk P
  have pm : p ∈ Icc (-1) (r 0) := ⟨P.interior.1.le,P.interior.2.le⟩
  have H₀ : h 0 < h p := P.rising ⟨by norm_num,p0.le⟩ ⟨P.interior.1.le,le_rfl⟩ p0
  have Hₐ : h a < h p := P.falling ⟨le_rfl,P.interior.2.le⟩ ⟨pa.le,aR.le⟩ pa
  obtain ⟨height,low,high⟩ := exists_between (max_lt H₀ Hₐ)
  have cont := smoothHeight_continuousOn R hk
  obtain ⟨v,⟨pv,va⟩,vval⟩ := intermediate_value_Ioo' pa.le
    (cont.mono (Icc_subset_Icc P.interior.1.le aR.le))
    (show height ∈ Ioo (h a) (h p) from ⟨(le_max_right _ _).trans_lt low,high⟩)
  obtain ⟨u,⟨zu,up⟩,uval⟩ := intermediate_value_Ioo p0.le
    (cont.mono (Icc_subset_Icc (by norm_num : (-1:ℝ) ≤ 0) P.interior.2.le))
    (show height ∈ Ioo (h 0) (h p) from ⟨(le_max_left _ _).trans_lt low,high⟩)
  have uL : u ∈ Icc (-1) p := ⟨by linarith,up.le⟩
  have vR : v ∈ Icc p (r 0) := ⟨pv.le,(va.trans aR).le⟩
  have mirror {x y : ℝ} (mem : x ∈ Icc (-1) (r 0)) (w : OppositePoint P x y) : c x=x-y :=
    congrArg (x-·) ((smoothHeight_opposite R hk P mem).unique (oppositeAbscissa_spec R hk P mem) w)
  have cp : c p=0 := by
    rw [mirror pm (y := p) ⟨rfl, by simp [P.interior.1.le]⟩,sub_self]
  have cu : c u=u-v := mirror ⟨uL.1,up.le.trans pm.2⟩
    ⟨vval.trans uval.symm,by simpa [up.not_ge] using vR⟩
  have cv' : c v=v-u := mirror ⟨pm.1.trans pv.le,vR.2⟩
    ⟨uval.trans vval.symm,by simpa [pv.le] using uL⟩
  have slope := cv.slope_strict_mono_adjacent (x := u) (z := v)
    ⟨zu.le,up.trans P.interior.2⟩ ⟨p0.le.trans pv.le,va.trans aR⟩ up pv
  change (c p-c u)/(p-u) < (c v-c p)/(v-p) at slope
  rw [cp,cu,cv',sub_zero,zero_sub,neg_sub] at slope
  have dist : v-p < p-u := by
    have cmp := (div_lt_div_iff₀ (sub_pos.mpr up) (sub_pos.mpr pv)).mp slope
    exact lt_of_mul_lt_mul_left cmp (by linarith)
  have two : 2 < (c v-c p)/(v-p) := (lt_div_iff₀ (sub_pos.mpr pv)).mpr (by rw [cp,cv']; linarith)
  exact two.trans (cv.secant_strict_mono_aux2 ⟨p0.le,P.interior.2⟩ ⟨p0.le.trans pa.le,aR⟩ pv va)

noncomputable def mirrorRowError {m : ℕ} (J : Set (Mono m)) (i : Fin m) (c : ℝ → ℝ)
    (d : ℕ) : ℝ := (thresholdAt J i d : ℝ)+1-c d

/-- On the actual Hilbert row the root location, integer agreement,
rounding (including D), and branch comparison are unconditional. Only
strict convexity of the displacement is used here as an analytic input. -/
theorem actual_mirror_samples {m k : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) (hi : i.val+1<m) (order : i.val+1+k=m)
    (span : cutoff J i.val+2 ≤ cutoff J (i.val+1)) {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (hk : 0 < k) {p : ℝ} (P : HeightPeak (smoothHeight m k) (r 0) p)
    (cv : StrictConvexOn ℝ (Ico 0 (r 0)) (mirrorDisplacement R hk P)) :
    MirrorSamples (cutoff J i.val) (cutoff J (i.val+1)) (thresholdAt J i)
      (mirrorRowError J i (mirrorDisplacement R hk P)) := by
  let D := cutoff J i.val
  let E := cutoff J (i.val+1)
  let c := mirrorDisplacement R hk P
  have cap := (firstRoot_cutoff R hJ ⟨i.val+1,hi⟩ order).1
  change (E:ℝ) < r 0 at cap
  have near := smoothPeak_location R hJ i hi order (by omega) P
  have large := peak_lower_of_span hJ i order ((prefix_nonempty_iff_le_cutoff hJ ⟨i.val+1,hi⟩ _).2 span)
  have p0 : 0 < p := by
    have : (1:ℝ) ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by dsimp [D]; omega)
    change (D:ℝ)-1 < p ∧ _ at near
    linarith [near.1]
  have mem (d : ℕ) (hd : d ≤ E) : (d:ℝ) ∈ Icc (-1) (r 0) :=
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) d],(Nat.cast_le.mpr hd).trans cap.le⟩
  apply MirrorSamples.of_convex cv ⟨p0.le,P.interior.2⟩
    (fun _ ha pa => mirrorDisplacement_peak_slope R hk P p0 cv pa ha.2) near.2
  · exact fun d _ hd => ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr hd).trans_lt cap⟩
  · intro d _ _; unfold mirrorSample mirrorRowError; ring
  · intro d hd he
    exact smoothMirror_floor R hJ i hi order hd he P (oppositeAbscissa_spec R hk P (mem d he))
  · have endpt := smoothMirror_endpoint R hJ i hi order (by omega) P
      (oppositeAbscissa_spec R hk P (mem D (by dsimp [D,E]; omega)))
    dsimp only at endpt
    dsimp only [mirrorRowError,mirrorDisplacement]
    rw [threshold_zero_before hJ i le_rfl,Nat.cast_zero,zero_add]
    change 0 < 1-((D:ℝ)-_) ∧ (1-((D:ℝ)-_) ≤ 1 → p ≤ D)
    constructor
    · linarith [endpt.1]
    · intro err; apply endpt.2.2.mp; linarith

/-- Remaining analytic obligations on the actual polynomial-Gamma row. -/
def SmoothRowBounds {n : ℕ} (J : Set (Mono (n+1))) (i : Fin (n+1)) (k : ℕ) (hk : 0 < k) : Prop :=
  ∀ {r : ℕ → ℝ} (R : MirrorRootSystem (n+1) k r) {p : ℝ}
    (P : HeightPeak (smoothHeight (n+1) k) (r 0) p),
    let c := mirrorDisplacement R hk P
    StrictConvexOn ℝ (Ico 0 (r 0)) c ∧ ExceptionalRanks J i (mirrorRowError J i c)

/-- The strict width theorem from displacement convexity and the two rank
inequalities on long rows. All row heights, branches and errors here come
from the actual interpolation of the given staircase. -/
theorem squareMQWidth_of_smooth_row_bounds
    (bounds : ∀ (n : ℕ) (J : Set (Mono (n+1))), 2 ≤ n+1 → SquareStaircase J →
      ∀ (i : Fin (n+1)) (k : ℕ) (hk : 0 < k), i.val+1+k=n+1 →
        cutoff J i.val+2 ≤ cutoff J (i.val+1) → SmoothRowBounds J i k hk) : SquareMQWidth := by
  apply squareMQWidth_of_mirror_and_ranks
  intro n J hn hJ
  classical
  have row (i : Fin (n+1)) : ∃ κ : ℕ → ℝ, i.val+1 < n+1 →
      cutoff J i.val+2 ≤ cutoff J (i.val+1) →
      MirrorSamples (cutoff J i.val) (cutoff J (i.val+1)) (thresholdAt J i) κ ∧
      ExceptionalRanks J i κ := by
    by_cases hi : i.val+1 < n+1
    · let k := n+1-(i.val+1)
      have hk : 0 < k := by dsimp [k]; omega
      have order : i.val+1+k=n+1 := by dsimp [k]; omega
      obtain ⟨r,R⟩ := mirrorRoots_exist (n+1) k
      obtain ⟨p,P⟩ := smoothHeight_peak R hk
      refine ⟨mirrorRowError J i (mirrorDisplacement R hk P),fun _ span => ?_⟩
      obtain ⟨cv,rank⟩ := bounds n J hn hJ i k hk order span R P
      exact ⟨actual_mirror_samples hJ i hi order span R hk P cv,rank⟩
    · exact ⟨fun _ => 0,fun h => (hi h).elim⟩
  choose κ hκ using row
  exact ⟨κ,hκ⟩

end F4Support.SquareMQ
