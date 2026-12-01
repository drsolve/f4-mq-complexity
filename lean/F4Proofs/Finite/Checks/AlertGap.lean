import F4Proofs.Finite.Checks.RankScan100
import F4Proofs.Mirror.VerifiedMirror

namespace F4Support.SquareMQ
open Real Set

/-- Two integer power comparisons for the positions of the equal-height
points. The first uses the chord over the current unit interval, the
second extends the secant from the previous unit interval. -/
def checkMirrorGap (m k y z N U V : ℕ) : Bool :=
  let row := hilbertRow m k
  let h := fun e => row[e]?.getD 0
  let a := (rowBoundary row y).1
  let b := (rowBoundary row z).1
  decide (0 < N ∧ U ≤ N ∧ 2*U ≤ N+2*V ∧ 1 ≤ a ∧ 2 ≤ b ∧
    h (a-1) < h a ∧ h (b-2) < h (b-1) ∧
    h y^N ≤ h (a-1)^(N-U)*h a^U ∧ h (b-1)^(N+V) ≤ h z^N*h (b-2)^V)

private theorem log_chords {S : Set ℝ} {F : ℝ → ℝ} (conc : ConcaveOn ℝ S F)
    {a b u v : ℝ} (a₀ : a-1 ∈ S) (a₁ : a ∈ S) (b₂ : b-2 ∈ S) (vS : v ∈ S)
    (lu : a-1 ≤ u) (ua : u ≤ a) (bv : b-1 < v) :
    F (a-1)+(u-(a-1))*(F a-F (a-1)) ≤ F u ∧
    F v ≤ F (b-1)+(v-(b-1))*(F (b-1)-F (b-2)) := by
  have up := conc.2 a₀ a₁ (sub_nonneg.mpr ua) (sub_nonneg.mpr lu) (by ring : a-u+(u-(a-1))=1)
  simp only [smul_eq_mul] at up
  rw [show (a-u)*(a-1)+(u-(a-1))*a=u by ring] at up
  have down := conc.slope_anti_adjacent b₂ vS (by linarith : b-2 < b-1) bv
  rw [show b-1-(b-2)=1 by ring,div_one,div_le_iff₀ (sub_pos.mpr bv)] at down
  constructor <;> linarith

/-- The integer comparisons give the claimed half-unit gap on the
actual staircase, including equality at an integer mirror. -/
theorem mirrorGap_of_check {m k : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J) (i : Fin m)
    (hk : 0 < k) (order : i.val+1+k=m) {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    {p : ℝ} (P : HeightPeak (smoothHeight m k) (r 0) p) {y z N U V : ℕ}
    (hy : cutoff J i.val < y) (cy : y ≤ cutoff J (i.val+1))
    (hz : cutoff J i.val < z) (cz : z ≤ cutoff J (i.val+1)) (checked : checkMirrorGap m k y z N U V = true) :
    let κ := mirrorRowError J i (mirrorDisplacement R hk P)
    κ y-κ z ≤ 1/2 := by
  let j : Fin m := ⟨i.val+1,by omega⟩
  let E := cutoff J j.val
  let H := fun e : ℕ => (hilbertRow m k)[e]?.getD 0
  let G := mirrorLogHeight m k
  let κ := mirrorRowError J i (mirrorDisplacement R hk P)
  let a := mirrorIndex J i y
  let b := mirrorIndex J i z
  have boundary (d : ℕ) (cap : d ≤ E) : (rowBoundary (hilbertRow m k) d).1=mirrorIndex J i d := by
    have hb := congrArg Prod.fst (hilbertBoundary_correct hJ i j.isLt d cap)
    simpa only [hilbertBoundary,show m-(i.val+1)=k by omega] using hb
  simp only [checkMirrorGap,boundary y cy,boundary z cz,decide_eq_true_eq] at checked
  obtain ⟨pN,leN,half,pa,pb,incA,incB,upper,lower⟩ := checked
  change H (a-1) < H a at incA
  change H (b-2) < H (b-1) at incB
  change H y^N ≤ H (a-1)^(N-U)*H a^U at upper
  change H (b-1)^(N+V) ≤ H z^N*H (b-2)^V at lower
  change 1 ≤ a at pa
  change 2 ≤ b at pb
  have ae : a ≤ E := le_trans (Nat.find_min' _ le_rfl) cy
  have be : b ≤ E := le_trans (Nat.find_min' _ le_rfl) cz
  have cap := (firstRoot_cutoff R hJ j order).1
  have member (d : ℕ) (hd : d ≤ E) : (d:ℝ) ∈ Ioo (-1) (r 0) :=
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) d],(Nat.cast_le.mpr hd).trans_lt cap⟩
  have agree (d : ℕ) (hd : d ≤ E) : (H d:ℝ)=smoothHeight m k d := by
    have alive := (prefix_nonempty_iff_le_cutoff hJ j d).mpr hd
    rw [smoothHeight_prefix hJ order alive]
    have rows := hilbertRow_correct hJ j k order
    simp [H,rows,show d < cutoff J j.val+1 by dsimp [E] at hd; omega]
    rfl
  have pos (d : ℕ) (hd : d ≤ E) : 0 < (H d:ℝ) := by
    rw [agree d hd]
    exact smoothHeight_pos R hk (member d hd).1 (member d hd).2
  have logH (d : ℕ) (hd : d ≤ E) : log (H d:ℝ)=G d := by rw [agree d hd]; rfl
  let opp := oppositeAbscissa R hk P
  have sample (d : ℕ) (first : cutoff J i.val < d) (hd : d ≤ E) :
      G (opp d)=G d ∧ (mirrorIndex J i d:ℝ)-1 < opp d ∧
        opp d ≤ (mirrorIndex J i d:ℝ) ∧ κ d=opp d-((mirrorIndex J i d:ℝ)-1) := by
    have actual := oppositeAbscissa_spec R hk P (Ioo_subset_Icc_self (member d hd))
    have floor := smoothMirror_floor R hJ i j.isLt order first hd P actual
    have mem := Int.floor_eq_iff.mp floor
    have idx : mirrorIndex J i d ≤ d := Nat.find_min' _ le_rfl
    simp only [thresholdAt,Nat.cast_sub idx,Int.cast_sub,Int.cast_natCast] at mem
    change _ ≤ (d:ℝ)-opp d ∧ (d:ℝ)-opp d < _ at mem
    refine ⟨congrArg log actual.1,by linarith only [mem.2],by linarith only [mem.1],?_⟩
    dsimp only [κ,mirrorRowError,thresholdAt,mirrorDisplacement,opp]
    rw [Nat.cast_sub idx]; ring
  obtain ⟨ey,ay,ya,ky⟩ := sample y hy cy
  obtain ⟨ez,bz,zb,kz⟩ := sample z hz cz
  change (a:ℝ)-1 < opp y at ay
  change opp y ≤ (a:ℝ) at ya
  change (b:ℝ)-1 < opp z at bz
  change opp z ≤ (b:ℝ) at zb
  have a₁ : ((a-1:ℕ):ℝ)=a-1 := by rw [Nat.cast_sub pa]; norm_num
  have b₁ : ((b-1:ℕ):ℝ)=b-1 := by rw [Nat.cast_sub (by omega : 1 ≤ b)]; norm_num
  have b₂ : ((b-2:ℕ):ℝ)=b-2 := by rw [Nat.cast_sub pb]; norm_num
  have aS := member (a-1) (by omega)
  have bS := member (b-2) (by omega)
  rw [a₁] at aS; rw [b₂] at bS
  have zS : opp z ∈ Ioo (-1) (r 0) := ⟨by linarith [Nat.cast_nonneg (α := ℝ) b],zb.trans_lt (member b be).2⟩
  have chords := log_chords (smoothHeight_strictLogConcave R hk).concaveOn aS (member a ae) bS zS ay.le ya bz
  change G ((a:ℝ)-1)+(opp y-(a-1))*(G a-G (a-1)) ≤ G (opp y) ∧
    G (opp z) ≤ G ((b:ℝ)-1)+(opp z-(b-1))*(G (b-1)-G (b-2)) at chords
  change κ y=opp y-((a:ℝ)-1) at ky
  change κ z=opp z-((b:ℝ)-1) at kz
  rw [← ky,← kz,ey,ez,← a₁,← b₁,← b₂] at chords
  have increasing {d e : ℕ} (hd : d ≤ E) (he : e ≤ E) (h : H d < H e) : G d < G e := by
    rw [← logH d hd,← logH e he]; exact log_lt_log (pos d hd) (by exact_mod_cast h)
  have prN : (0:ℝ) < N := by exact_mod_cast pN
  have au : (N:ℝ)*κ y ≤ U := by
    have up : (H y:ℝ)^N ≤ (H (a-1):ℝ)^(N-U)*(H a:ℝ)^U := by exact_mod_cast upper
    have logs := log_le_log (pow_pos (pos y cy) N) up
    rw [log_mul (pow_pos (pos _ (by omega)) _).ne' (pow_pos (pos _ ae) _).ne',
      log_pow,log_pow,log_pow,logH _ cy,logH _ (by omega),logH _ ae,Nat.cast_sub leN] at logs
    apply (le_of_mul_le_mul_right · (sub_pos.mpr (increasing (by omega) ae incA)))
    linarith only [mul_le_mul_of_nonneg_left chords.1 prN.le,logs]
  have bv : (V:ℝ) ≤ N*κ z := by
    have low : (H (b-1):ℝ)^(N+V) ≤ (H z:ℝ)^N*(H (b-2):ℝ)^V := by exact_mod_cast lower
    have logs := log_le_log (pow_pos (pos _ (by omega)) _) low
    rw [log_mul (pow_pos (pos z cz) _).ne' (pow_pos (pos _ (by omega)) _).ne',
      log_pow,log_pow,log_pow,logH _ (by omega),logH _ cz,logH _ (by omega),Nat.cast_add] at logs
    apply (le_of_mul_le_mul_right · (sub_pos.mpr (increasing (by omega) (by omega) incB)))
    linarith only [mul_le_mul_of_nonneg_left chords.2 prN.le,logs]
  change κ y-κ z ≤ 1/2
  apply (le_of_mul_le_mul_left · prN)
  have h : 2*(U:ℝ) ≤ N+2*(V:ℝ) := by exact_mod_cast half
  linarith only [au,bv,h]

/-- All four surviving alerts admit brackets with denominator sixteen.
At dimension 882 use 15/16 and 7/16, otherwise 1 and 1/2. -/
private def checkAlertMirrorGap (alert : T10Alert) : Bool :=
  let D := (hilbertRow alert.m (alert.k+1)).length-1
  let U := if alert.m=882 then 15 else 16
  checkMirrorGap alert.m alert.k (D+(alert.A-2)) (D+(alert.A-1)) 16 U (U-8)

set_option maxRecDepth 65536 in
theorem remainingBoundaryAlerts_chords : remainingBoundaryAlerts.all checkAlertMirrorGap = true := by
  rw [remainingBoundaryAlerts_eq]
  decide +kernel

/-- For the actual displacement, completeness of the recorded list
discharges L2. All four failures of the full exponent test contradict
the strict half-unit trigger via the checked log-height chords. -/
theorem exceptionalRanks_of_recorded_scan {n k : ℕ} {J : Set (Mono (n+1))} (hJ : SquareStaircase J)
    (i : Fin (n+1)) (hk : 0 < k) (order : i.val+1+k=n+1)
    (span : cutoff J i.val+2 ≤ cutoff J (i.val+1)) {r : ℕ → ℝ} (R : MirrorRootSystem (n+1) k r)
    {p : ℝ} (P : HeightPeak (smoothHeight (n+1) k) (r 0) p)
    (covered : ∀ s ∈ rankRowFailures (n+1) k, ∃ a ∈ recordedAlerts, Sum.inr a=s) :
    ExceptionalRanks J i (mirrorRowError J i (mirrorDisplacement R hk P)) := by
  have hi : i.val+1 < n+1 := by omega
  apply exceptionalRanks_of_rankScan hJ i hi span
  · intro A mem
    rw [show n+1-(i.val+1)=k by omega] at mem
    obtain ⟨_,_,eq⟩ := covered _ mem
    cases eq
  · intro y z a b q hy zy az cap _ _ _ _ gap _ _ _ mem
    rw [show n+1-(i.val+1)=k by omega] at mem
    obtain ⟨alert,hA,eq⟩ := covered _ mem
    obtain rfl := Sum.inr.inj eq
    let D := cutoff J i.val
    have len : (hilbertRow (n+1) (k+1)).length-1=D := by
      rw [hilbertRow_correct hJ i (k+1) (by omega)]
      simp [D]
    have yy : D+(a-D-2)=y := by dsimp [D]; omega
    have zz : D+(a-D-1)=z := by dsimp [D]; omega
    by_cases hit : checkAlertBoundary ⟨n+1,k,a-D,q,cutoff J (i.val-3)⟩ = true
    · right
      simpa only [checkAlertBoundary,Nat.add_one_sub_one,len,
        show n+1-k-1=i.val by omega,yy,zz] using hit
    · have survives : ⟨n+1,k,a-D,q,cutoff J (i.val-3)⟩ ∈ remainingBoundaryAlerts :=
        List.mem_filter.mpr ⟨hA,by simpa only [Bool.not_eq_true'] using Bool.eq_false_iff.mpr hit⟩
      have check := List.all_eq_true.mp remainingBoundaryAlerts_chords _ survives
      dsimp only [checkAlertMirrorGap] at check
      change checkMirrorGap (n+1) k (_+(a-D-2)) (_+(a-D-1)) 16 _ _ = true at check
      rw [len,yy,zz] at check
      exact (gap.not_ge (mirrorGap_of_check hJ i hk order R P hy (by omega) (by omega) (by omega) check)).elim

/-- Width from an integer-only completeness certificate for the rest of
the finite scan, and the large-dimensional comparisons of Section 6. -/
theorem squareMQWidth_of_scan_and_large_ranks
    (finite : ∀ m, 100 < m → m ≤ 5000 →
      ∀ s ∈ dimensionRankFailures m, ∃ a ∈ recordedAlerts, Sum.inr a=s)
    (large : ∀ (n : ℕ) (J : Set (Mono (n+1))), 5000 < n+1 → SquareStaircase J →
      ∀ (i : Fin (n+1)) (k : ℕ) (hk : 0 < k), i.val+1+k=n+1 →
        cutoff J i.val+2 ≤ cutoff J (i.val+1) →
        ∀ {r : ℕ → ℝ} (R : MirrorRootSystem (n+1) k r) {p : ℝ}
          (P : HeightPeak (smoothHeight (n+1) k) (r 0) p),
          ExceptionalRanks J i (mirrorRowError J i (mirrorDisplacement R hk P))) : SquareMQWidth := by
  apply squareMQWidth_of_exceptional_ranks
  intro n J _ hJ i k hk order span r R p P
  by_cases small : n+1 ≤ 100
  · exact exceptionalRanks_through_100 hJ small i (by omega) span _
  by_cases stop : n+1 ≤ 5000
  · apply exceptionalRanks_of_recorded_scan hJ i hk order span R P
    intro s row
    apply finite (n+1) (by omega) stop s
    apply mem_dimensionRankFailures hJ i (by omega) span
    rwa [show n+1-(i.val+1)=k by omega]
  exact large n J (by omega) hJ i k hk order span R P

end F4Support.SquareMQ
