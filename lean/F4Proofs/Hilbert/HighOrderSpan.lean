import F4Proofs.Ranks.RankGrowth
import F4Proofs.Hilbert.SpanRegimes
import F4Proofs.Hilbert.CutoffLocation

namespace F4Support.SquareMQ

/-- Upper iteration of the signed ratio recurrence on an interval of
scaled degrees. The degree dependence is affine in the reciprocal. -/
private def upperStep (ρ lo hi w : ℚ) : ℚ :=
  let b := 1-ρ-(1+ρ)/w
  1/w + max (b/lo) (b/hi)

private def upperRun (ρ lo hi : ℚ) (w : ℚ) : ℕ → ℚ
  | 0 => w
  | s+1 => if 0<w then upperRun ρ lo hi (upperStep ρ lo hi w) s else 0

private theorem upperStep_sound {m K t r r' : ℝ} {ρ lo hi w : ℚ}
    (pm : 0<m) (pr : 0<r) (below : r ≤ w) (pl : 0<lo) (low : m*lo ≤ t)
    (high : t ≤ m*hi) (small : m*ρ ≤ K) (fac : 0 ≤ m+K+2-t)
    (recurrence : t*r'+(m+K+2-t)/r=m-K) : r' ≤ upperStep ρ lo hi w := by
  have posw : 0 < (w:ℝ) := pr.trans_le below
  have poslo : 0 < (lo:ℝ) := by exact_mod_cast pl
  have pt := (mul_pos pm poslo).trans_le low
  have poshi := pos_of_mul_pos_right (pt.trans_le high) pm.le
  let b : ℝ := 1-ρ-(1+ρ)/w
  let U := max (b/lo) (b/hi)
  have left : b ≤ (lo:ℝ)*U := by
    have e := (div_le_iff₀ poslo).mp (le_max_left (b/lo) (b/hi))
    simpa only [mul_comm (lo:ℝ)] using e
  have right : b ≤ (hi:ℝ)*U := by
    have e := (div_le_iff₀ poshi).mp (le_max_right (b/lo) (b/hi))
    simpa only [mul_comm (hi:ℝ)] using e
  have deg : m*b ≤ t*U := by
    rcases le_total 0 U with sign | sign
    · linarith only [mul_le_mul_of_nonneg_left left pm.le,mul_le_mul_of_nonneg_right low sign]
    · linarith only [mul_le_mul_of_nonneg_left right pm.le,mul_le_mul_of_nonpos_right high sign]
  have inv := div_le_div_of_nonneg_left fac pr below
  have rho : m*b = m-m*ρ-(m+m*ρ)/w := by dsimp [b]; ring
  have ord := div_le_div_of_nonneg_right (by linarith only [small] : m+m*ρ ≤ m+K+2) posw.le
  rw [rho] at deg
  have decomp : (m+K+2)/w-(m+K+2-t)/w=t*(1/w) := by ring
  have cmp : r' ≤ 1/(w:ℝ)+U := (le_of_mul_le_mul_left (by
    linarith only [recurrence,deg,small,inv,ord,decomp] : t*r' ≤ t*(1/(w:ℝ)+U)) pt)
  simpa [upperStep,U,b] using cmp

private theorem positive_run_upper {m j K : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1<m) (ord : j+1+K=m) {ρ lo hi : ℚ}
    (small : (m:ℝ)*ρ ≤ K) (pl : 0<lo) {d s : ℕ} {w : ℚ}
    (alive : d+s+1 ≤ cutoff J (j+1)) (low : (m:ℝ)*lo ≤ (d:ℝ)+2)
    (high : (d:ℝ)+s+1 ≤ m*hi) (base : prefixRatio J (j+1) d ≤ w) :
    prefixRatio J (j+1) (d+s) ≤ upperRun ρ lo hi w s := by
  induction s generalizing d w with
  | zero => simpa [upperRun] using base
  | succ s ih =>
    have pos : 0<prefixRatio J (j+1) d := div_pos (prefixHeight_pos hJ hj (by omega)) (prefixHeight_pos hJ hj (by omega))
    have pw : 0<w := by exact_mod_cast pos.trans_le base
    have t := prefixRatio_recurrence_before_cutoff hJ hj ord (by omega : d+2 ≤ cutoff J (j+1))
    have half := cutoff_double_le hJ (⟨j+1,hj⟩ : Fin m)
    change 2*cutoff J (j+1) ≤ m at half
    have dm : (d:ℝ) ≤ m := by exact_mod_cast (by omega : d ≤ m)
    push_cast at high
    have next := upperStep_sound (m := (m:ℝ)) (K := K) (t := (d:ℝ)+2)
      (by exact_mod_cast (by omega : 0<m)) pos base pl low (by linarith [Nat.cast_nonneg (α := ℝ) s])
      small (by linarith [Nat.cast_nonneg (α := ℝ) K]) (by simpa using t)
    rw [upperRun,if_pos pw,show d+(s+1)=d+1+s by omega]
    exact ih (by omega) (by push_cast; linarith) (by push_cast; linarith) next

/-- Uniform gap for earlier levels once the enclosing cutoff has been
located. Here the scaled degree ceiling applies through the full row. -/
def spanAfterTest (r h : ℚ) (g : ℕ) : Bool := decide (upperRun r (1/10) h 1 g ≤ 0)

theorem gap_of_spanAfterTest {m j K : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1<m) (ord : j+1+K=m) {r h : ℚ} {g : ℕ} (low : (m:ℝ)*r ≤ K)
    (start : (m:ℝ)/10 ≤ cutoff J j) (stop : (cutoff J (j+1):ℝ) ≤ m*h)
    (checked : spanAfterTest r h g=true) : cutoff J (j+1) ≤ cutoff J j+g := by
  by_contra! long
  let D := cutoff J j
  have alive : D+g+1 ≤ cutoff J (j+1) := by dsimp [D]; omega
  have lim : (D:ℝ)+g+1 ≤ cutoff J (j+1) := by exact_mod_cast alive
  have bound := positive_run_upper hJ hj ord low (by norm_num : (0:ℚ)<1/10)
    (hi := h) (w := 1) (d := D) (s := g) alive
    (by change (m:ℝ)*((1/10:ℚ):ℝ) ≤ (D:ℝ)+2; push_cast; dsimp [D]; linarith)
    (lim.trans stop) (by simpa [D] using prefixRatio_at_peak_le_one hJ hj (by omega))
  have test : upperRun r (1/10) h 1 g ≤ 0 := of_decide_eq_true checked
  have impossible : prefixRatio J (j+1) (D+g) ≤ 0 := bound.trans (by exact_mod_cast test)
  exact (div_pos (prefixHeight_pos hJ hj alive) (prefixHeight_pos hJ hj (by omega))).not_ge impossible

/-- A row of order at least m/2000 has at most 35 positive degrees
after its integer peak. Every positive degree is at most m/2. -/
theorem middle_order_gap {m j K : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1<m) (ord : j+1+K=m) (hm : 5000 ≤ m) (lower : m ≤ 2000*K)
    (regime : 7*K ≤ m) : cutoff J (j+1) ≤ cutoff J j+35 := by
  let D := cutoff J j
  by_contra! long
  have gd := cutoff_growth_bound hJ (⟨j,by omega⟩ : Fin m) (K := K+1) (by change j+(K+1)=m; omega)
  change 2*m < 5*D+10*(K+1)+13 at gd
  have tenth : m ≤ 10*D := by omega
  have half := cutoff_double_le hJ (⟨j+1,hj⟩ : Fin m)
  change 2*cutoff J (j+1) ≤ m at half
  have loc : 2*(D+36) ≤ m := by dsimp [D]; omega
  have ltR := (Nat.cast_le (α := ℝ)).mpr lower
  have loR := (Nat.cast_le (α := ℝ)).mpr tenth
  have hiR := (Nat.cast_le (α := ℝ)).mpr loc
  push_cast at ltR loR hiR
  have bound := positive_run_upper hJ hj ord (ρ := 1/2000) (by push_cast; linarith)
    (by norm_num : (0:ℚ)<1/10) (hi := 1/2) (w := 1) (d := D) (s := 35)
    (by dsimp [D]; omega) (by push_cast; linarith) (by push_cast; linarith)
    (by simpa [D] using prefixRatio_at_peak_le_one hJ hj (by omega))
  have test : upperRun (1/2000) (1/10) (1/2) 1 35 ≤ 0 := by decide +kernel
  have impossible : prefixRatio J (j+1) (D+35) ≤ 0 := bound.trans (by exact_mod_cast test)
  exact (div_pos (prefixHeight_pos hJ hj (by dsimp [D]; omega : D+35+1 ≤ cutoff J (j+1)))
    (prefixHeight_pos hJ hj (by dsimp [D]; omega : D+35 ≤ cutoff J (j+1)))).not_ge impossible

private structure SpanRecord where
  ρ : ℚ
  degree : ℚ
  window : ℕ
  steps : ℕ

private def SpanRecord.start (c : SpanRecord) := c.degree-(c.window+2)/5000

private def SpanRecord.check (c : SpanRecord) : Bool :=
  decide (1/4 ≤ c.start ∧ upperRun c.ρ c.start (51/100) 4 c.window ≤ 1 ∧
    upperRun c.ρ (1/10) (c.degree+(c.steps+1)/5000) 1 c.steps ≤ 0)

private theorem SpanRecord.sound (c : SpanRecord) (ok : c.check = true)
    {m k : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J) (i : Fin m)
    (hi : i.val+1<m) (ord : i.val+1+k=m) (hm : 5000 ≤ m)
    (lower : (m:ℝ)*c.ρ ≤ k) (span : cutoff J i.val+2 ≤ cutoff J (i.val+1))
    (regime : 7*k ≤ m) :
    ((cutoff J i.val:ℝ) < m*c.degree) ∧ cutoff J (i.val+1) ≤ cutoff J i.val+c.steps := by
  let D := cutoff J i.val
  have mR : (5000:ℝ) ≤ m := by exact_mod_cast hm
  have cap : 2*(D:ℝ) ≤ m := by exact_mod_cast cutoff_double_le hJ i
  have reach : D+1 ≤ cutoff J (i.val+1) := by dsimp [D]; omega
  have check : 1/4 ≤ c.start ∧ _ := of_decide_eq_true ok
  obtain ⟨init,test,post⟩ := check
  have pStart : 0<(c.start:ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℚ)<1/4) init
  have mpos : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have overhead : (c.window:ℝ)+2 ≤ m*((c.window+2:ℚ)/5000) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_right mR (by positivity : (0:ℝ) ≤ ((c.window:ℝ)+2)/5000)]
  have Dtop : (D:ℝ) < m*c.degree := by
    by_contra! above
    have startEq : (c.start:ℝ)=c.degree-((c.window:ℝ)+2)/5000 := by simp [SpanRecord.start]
    have iq : ((1/4:ℚ):ℝ) ≤ c.start := by exact_mod_cast init
    push_cast at iq
    have quarter := mul_le_mul_of_nonneg_left iq mpos
    rw [startEq] at quarter
    push_cast at overhead
    have avail : c.window+1 ≤ D := by
      exact_mod_cast (by linarith only [quarter,above,overhead,mR] : (c.window:ℝ)+1 ≤ D)
    let d := D-(c.window+1)
    have eqn : d+c.window+1=D := by dsimp [d]; omega
    have dr : (d:ℝ)+c.window+1=D := by exact_mod_cast eqn
    have raw := prefixRatio_forward_ceiling hJ hi ord reach (by omega : d ≤ D)
    have seed : prefixRatio J (i.val+1) d ≤ 4 := raw.trans ((div_le_iff₀ (by positivity)).mpr
      (by linarith only [above,dr,quarter,overhead,Nat.cast_nonneg (α := ℝ) k,mR]))
    have bound := positive_run_upper hJ hi ord lower (by exact_mod_cast pStart : 0<c.start) (d := d) (s := c.window)
      (by omega) (by rw [startEq]; linarith only [above,overhead,dr]) (hi := 51/100)
      (by push_cast; linarith only [cap,dr,mR]) seed
    have up : prefixRatio J (i.val+1) (d+c.window) ≤ 1 := bound.trans (by exact_mod_cast test)
    exact (prefixRatio_gt_one_before_peak hJ hi (by change d+c.window+1 ≤ D; omega)).not_ge up
  refine ⟨Dtop,?_⟩
  by_contra! long
  have raw := cutoff_growth_bound hJ i (K := k+1) (by omega)
  have gd : 2*(m:ℝ)<5*D+10*((k:ℝ)+1)+13 := by exact_mod_cast raw
  have reg : 7*(k:ℝ) ≤ m := by exact_mod_cast regime
  have more : (c.steps:ℝ)+1 ≤ m*(((c.steps:ℚ)+1)/5000) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_right mR (by positivity : (0:ℝ)≤((c.steps:ℝ)+1)/5000)]
  have bound := positive_run_upper hJ hi ord lower (by norm_num : (0:ℚ)<1/10)
    (d := D) (s := c.steps) (w := 1) (by dsimp [D]; omega) (by push_cast; linarith only [reg,gd,mR])
    (hi := c.degree+(c.steps+1)/5000) (by push_cast at more ⊢; linarith only [more,Dtop])
    (by simpa only [Rat.cast_one,D] using prefixRatio_at_peak_le_one hJ hi (by omega))
  have final : prefixRatio J (i.val+1) (D+c.steps) ≤ 0 := bound.trans (by exact_mod_cast post)
  exact (div_pos (prefixHeight_pos hJ hi (by dsimp [D]; omega : D+c.steps+1 ≤ cutoff J (i.val+1)))
    (prefixHeight_pos hJ hi (by dsimp [D]; omega : D+c.steps ≤ cutoff J (i.val+1)))).not_ge final

private def m5Records : List SpanRecord := [⟨3/250,83/200,25,5⟩,⟨3/200,403/1000,24,4⟩,
  ⟨3/125,377/1000,19,3⟩,⟨9/200,1/3,14,2⟩]

private theorem m5Records_checked : m5Records.all SpanRecord.check = true := by decide +kernel

/-- All four M5 global span cutoffs, including their shared endpoints. -/
theorem high_order_span_bounds {m k : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) (hk : 0<k) (ord : i.val+1+k=m) (hm : 5000 ≤ m)
    (span : cutoff J i.val+2 ≤ cutoff J (i.val+1)) :
    (3*m ≤ 250*k → cutoff J (i.val+1) ≤ cutoff J i.val+5) ∧
    (3*m ≤ 200*k → cutoff J (i.val+1) ≤ cutoff J i.val+4) ∧
    (3*m ≤ 125*k → cutoff J (i.val+1) ≤ cutoff J i.val+3) ∧
    (9*m ≤ 200*k → cutoff J (i.val+1) ≤ cutoff J i.val+2) := by
  have hi : i.val+1<m := by omega
  have seven := (mirror_span_regimes hJ i hi ord span).1
  have useRec (j : Fin 4) : ∀ (lower : (m:ℝ)*(m5Records[j.val]'(by change j.val<4; omega)).ρ ≤ k),
      cutoff J (i.val+1) ≤ cutoff J i.val+(m5Records[j.val]'(by change j.val<4; omega)).steps := by
    intro lower
    exact (SpanRecord.sound _ (List.all_eq_true.mp m5Records_checked _ (List.getElem_mem ..)) hJ i hi ord hm lower span seven).2
  refine ⟨fun h => useRec 0 ?_,fun h => useRec 1 ?_,fun h => useRec 2 ?_,fun h => useRec 3 ?_⟩
  all_goals
    norm_num [m5Records]
    have hh := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at hh
    linarith only [hh]

/-- The discrete peak lies below the first M5 degree ceiling. -/
theorem high_order_degree_bound {m k : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) (hk : 0<k) (ord : i.val+1+k=m) (hm : 5000 ≤ m)
    (span : cutoff J i.val+2 ≤ cutoff J (i.val+1)) (large : 3*m ≤ 250*k) :
    (cutoff J i.val:ℝ) < m*(83/200:ℝ) := by
  have hi : i.val+1<m := by omega
  let c := m5Records[0]
  have test : c.check=true := List.all_eq_true.mp m5Records_checked _ (List.getElem_mem ..)
  have small : (m:ℝ)*c.ρ ≤ k := by
    have h := (Nat.cast_le (α := ℝ)).mpr large
    push_cast at h
    change (m:ℝ)*((3/250:ℚ):ℝ) ≤ k
    push_cast
    linarith
  simpa [c,m5Records] using (SpanRecord.sound c test hJ i hi ord hm small span
    (mirror_span_regimes hJ i hi ord span).1).1

end F4Support.SquareMQ
