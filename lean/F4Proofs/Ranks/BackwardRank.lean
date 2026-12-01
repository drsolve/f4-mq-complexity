import F4Proofs.Ranks.RankGrowth
import Mathlib.Data.Rat.Floor

namespace F4Support.SquareMQ

/-- A backward ratio step. Bounds are checked at both endpoints of the
scaled degree interval, so the sign of the degree coefficient is unrestricted. -/
def backResidual (ρ ε t x u : ℝ) : ℝ := 1+ρ+2*ε-t-(1-ρ-t*x)*u

private theorem backResidual_nonpos {ρ ε t l h x u : ℝ} (lo : l ≤ t) (hi : t ≤ h)
    (left : backResidual ρ ε l x u ≤ 0) (right : backResidual ρ ε h x u ≤ 0) :
    backResidual ρ ε t x u ≤ 0 := by
  unfold backResidual at *
  rcases le_total 0 (x*u-1) with sign | sign
  · linarith only [right,mul_le_mul_of_nonneg_right hi sign]
  · linarith only [left,mul_le_mul_of_nonpos_right lo sign]

private theorem backResidual_nonneg {ρ ε t l h x u : ℝ} (lo : l ≤ t) (hi : t ≤ h)
    (left : 0 ≤ backResidual ρ ε l x u) (right : 0 ≤ backResidual ρ ε h x u) :
    0 ≤ backResidual ρ ε t x u := by
  unfold backResidual at *
  rcases le_total 0 (x*u-1) with sign | sign
  · linarith only [left,mul_le_mul_of_nonneg_right lo sign]
  · linarith only [right,mul_le_mul_of_nonpos_right hi sign]

/-- The denominator of the backward recurrence is positive throughout the
nonempty row, including the step immediately before its last positive degree. -/
private theorem back_eq {m j K d : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1<m) (ord : j+1+K=m) (alive : d+2 ≤ cutoff J (j+1)) :
    let x := prefixRatio J (j+1) (d+1)
    let u := prefixRatio J (j+1) d
    let ρ := (K:ℝ)/m
    let τ := ((d:ℝ)+2)/m
    (0 < 1-ρ-τ*x) ∧ (1-ρ-τ*x)*u = 1+ρ+2*(1/(m:ℝ))-τ := by
  dsimp only
  have pos : 0<prefixRatio J (j+1) d := div_pos (prefixHeight_pos hJ hj (by omega)) (prefixHeight_pos hJ hj (by omega))
  have eqratio := prefixRatio_recurrence_before_cutoff hJ hj ord alive
  have rec' := (eq_div_iff pos.ne').mp (show (m:ℝ)-K-((d:ℝ)+2)*prefixRatio J (j+1) (d+1)=
    ((m:ℝ)+K-d)/prefixRatio J (j+1) d by linarith only [eqratio])
  have pm : (0:ℝ)<m := by exact_mod_cast (by omega : 0<m)
  have eqn : (1-(K:ℝ)/m-((d:ℝ)+2)/m*prefixRatio J (j+1) (d+1))*prefixRatio J (j+1) d =
      1+(K:ℝ)/m+2*(1/(m:ℝ))-((d:ℝ)+2)/m := by
    field_simp; linarith only [rec']
  have raw := cutoff_double_le hJ (⟨j+1,hj⟩ : Fin m)
  change 2*cutoff J (j+1) ≤ m at raw
  have dm : (d:ℝ)<m := by exact_mod_cast (by omega : d<m)
  have rhs : 0 < 1+(K:ℝ)/m+2*(1/(m:ℝ))-((d:ℝ)+2)/m := by
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) K]
  exact ⟨pos_of_mul_pos_left (eqn ▸ rhs) pos.le,eqn⟩

private theorem backResidual_mono {ρ R ε e t x X u : ℝ} (hr : ρ ≤ R) (he : ε ≤ e)
    (hx : x ≤ X) (pt : 0 ≤ t) (pu : 0 ≤ u) :
    backResidual ρ ε t x u ≤ backResidual R e t X u := by
  unfold backResidual
  have c := mul_le_mul_of_nonneg_left hx pt
  linarith only [hr,he,mul_le_mul_of_nonneg_right (show 1-R-t*X ≤ 1-ρ-t*x by linarith) pu]

theorem prefixRatio_backward_upper {m j K d : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1<m) (ord : j+1+K=m) (alive : d+2 ≤ cutoff J (j+1))
    {R e l h x u : ℝ} (hr : (K:ℝ)/m ≤ R) (he : 1/(m:ℝ) ≤ e)
    (lo : l ≤ ((d:ℝ)+2)/m) (hi : ((d:ℝ)+2)/m ≤ h)
    (seed : prefixRatio J (j+1) (d+1) ≤ x) (pu : 0 ≤ u)
    (a : backResidual R e l x u ≤ 0) (b : backResidual R e h x u ≤ 0) :
    prefixRatio J (j+1) d ≤ u := by
  obtain ⟨pos,eqn⟩ := back_eq hJ hj ord alive
  have bound := (backResidual_mono hr he seed (by positivity) pu).trans (backResidual_nonpos lo hi a b)
  unfold backResidual at bound
  exact le_of_mul_le_mul_left (by linarith only [eqn,bound]) pos

theorem prefixRatio_backward_lower {m j K d : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1<m) (ord : j+1+K=m) (alive : d+2 ≤ cutoff J (j+1))
    {r l h x u : ℝ} (hr : r ≤ (K:ℝ)/m)
    (lo : l ≤ ((d:ℝ)+2)/m) (hi : ((d:ℝ)+2)/m ≤ h)
    (seed : x ≤ prefixRatio J (j+1) (d+1)) (pu : 0 ≤ u)
    (a : 0 ≤ backResidual r 0 l x u) (b : 0 ≤ backResidual r 0 h x u) :
    u ≤ prefixRatio J (j+1) d := by
  obtain ⟨pos,eqn⟩ := back_eq hJ hj ord alive
  have bound := (backResidual_nonneg lo hi a b).trans (backResidual_mono hr
    (by positivity : 0 ≤ 1/(m:ℝ)) seed (by positivity) pu)
  unfold backResidual at bound
  exact le_of_mul_le_mul_left (by linarith only [eqn,bound]) pos

/-- The top and bottom paths start at the integer peak (ratio at most
one) and just before the cutoff (ratio at least zero), respectively. -/
def backUpper (R e t : ℚ) : ℕ → ℚ
  | 0 => 1
  | n+1 => (⌈2^44*((1+R+2*e-t)/(1-R-t*backUpper R e t n))⌉:ℚ)/2^44

def backLower (r t : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => (⌊2^44*min 1 ((1+r-t)/(1-r-t*backLower r t n))⌋:ℚ)/2^44

def backPoly (ρ ε t x u : ℚ) : ℚ := 1+ρ+2*ε-t-(1-ρ-t*x)*u

def upperPathCheck (R e h U : ℚ) (n : ℕ) : Bool :=
  decide (1 ≤ U) && (List.range n).all (fun i =>
    let x := backUpper R e h i
    let u := backUpper R e h (i+1)
    decide (0 ≤ u ∧ u ≤ U ∧ backPoly R e 0 x u ≤ 0 ∧ backPoly R e h x u ≤ 0))

def lowerPathCheck (r h : ℚ) (n : ℕ) : Bool :=
  (List.range n).all (fun i =>
    let x := backLower r h i
    let u := backLower r h (i+1)
    decide (0 < u ∧ u ≤ 1 ∧ 0 ≤ backPoly r 0 0 x u ∧ 0 ≤ backPoly r 0 h x u))

private theorem cast_backPoly (r e h x u : ℚ) :
    ((backPoly r e h x u:ℚ):ℝ)=backResidual r e h x u := by simp [backPoly,backResidual]

theorem backward_upper_path {m j K P d n : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1<m) (ord : j+1+K=m) (alive : P+1 ≤ cutoff J (j+1))
    (seed : prefixRatio J (j+1) P ≤ 1) (dp : d ≤ P) (dist : P ≤ d+n)
    {R e h U : ℚ} (high : (K:ℝ)/m ≤ R) (eps : 1/(m:ℝ) ≤ e) (deg : ((P:ℝ)+1)/m ≤ h)
    (checked : upperPathCheck R e h U n=true) : prefixRatio J (j+1) d ≤ U := by
  simp only [upperPathCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at checked
  have run (s : ℕ) (t : ℕ) (eq : t+s=P) (le : s ≤ n) : prefixRatio J (j+1) t ≤ backUpper R e h s := by
    induction s generalizing t with
    | zero => simpa [backUpper,←eq] using seed
    | succ s ih =>
      have step := checked.2 s (List.mem_range.mpr (by omega))
      obtain ⟨pu,_,a,b⟩ := step
      apply prefixRatio_backward_upper hJ hj ord (by omega) high eps (l := (0:ℚ)) (by push_cast; positivity)
        (hi := le_trans (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : t+2 ≤ P+1)) (by positivity)) deg)
        (ih (t+1) (by omega) (by omega)) (by exact_mod_cast pu)
      · simpa only [cast_backPoly,Rat.cast_zero] using (show ((backPoly R e 0 _ _:ℚ):ℝ) ≤ 0 by exact_mod_cast a)
      · rw [←cast_backPoly]; exact_mod_cast b
  have le := run (P-d) d (by omega) (by omega)
  rcases eqn : P-d with _ | s
  · rw [eqn] at le; exact le.trans (by exact_mod_cast checked.1)
  · rw [eqn] at le
    have step := checked.2 s (List.mem_range.mpr (by omega))
    exact le.trans (by exact_mod_cast step.2.1)

theorem backward_lower_path {m j K D n : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1<m) (ord : j+1+K=m) (alive : D ≤ cutoff J (j+1))
    {r h : ℚ} (low : (r:ℝ) ≤ (K:ℝ)/m) (deg : (D:ℝ)/m ≤ h)
    (checked : lowerPathCheck r h n=true) {s t : ℕ} (eq : t+1+s=D) (le : s ≤ n) :
    (backLower r h s:ℝ) ≤ prefixRatio J (j+1) t := by
  simp only [lowerPathCheck,List.all_eq_true] at checked
  induction s generalizing t with
  | zero => simp only [backLower,Rat.cast_zero]; unfold prefixRatio prefixHeight; positivity
  | succ s ih =>
    have step := of_decide_eq_true (checked s (List.mem_range.mpr (by omega)))
    obtain ⟨pu,_,a,b⟩ := step
    apply prefixRatio_backward_lower hJ hj ord (by omega) low (l := (0:ℚ)) (by push_cast; positivity)
      (hi := le_trans (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : t+2 ≤ D)) (by positivity)) deg)
      (ih (t := t+1) (by omega) (by omega)) (by exact_mod_cast pu.le)
    · simpa only [Rat.cast_zero,cast_backPoly] using (show 0 ≤ ((backPoly r 0 0 _ _:ℚ):ℝ) by exact_mod_cast a)
    · simpa only [Rat.cast_zero,cast_backPoly] using (show 0 ≤ ((backPoly r 0 h _ _:ℚ):ℝ) by exact_mod_cast b)

def lowProduct (r h : ℚ) (s : ℕ) : ℕ → ℚ
  | 0 => 1
  | n+1 => if s ≤ n then backLower r h n * lowProduct r h s n else lowProduct r h s n

/-- Telescope the R11 lower path over the actual interval from N to v.
Extra factors from the larger certified interval lie between zero and one. -/
theorem peak_le_of_lower_path {m j K D N v g s : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1<m) (ord : j+1+K=m) (alive : D ≤ cutoff J (j+1)) (nv : N ≤ v)
    (offset : v+s ≤ D) (gap : D ≤ N+g) {r h A : ℚ}
    (lo : (r:ℝ) ≤ (K:ℝ)/m) (deg : (D:ℝ)/m ≤ h) (ok : lowerPathCheck r h g=true)
    (pA : 0 ≤ A) (prod : 1 ≤ A*lowProduct r h s g) :
    prefixHeight J (j+1) N ≤ A*prefixHeight J (j+1) v := by
  have range (u : ℕ) (hu : u ≤ g) : 0 ≤ backLower r h u ∧ backLower r h u ≤ 1 := by
    cases u with
    | zero => norm_num [backLower]
    | succ u =>
      have test := of_decide_eq_true (List.all_eq_true.mp ok u (List.mem_range.mpr (by omega)))
      exact ⟨test.1.le,test.2.1⟩
  have nonneg (u : ℕ) (hu : u ≤ g) : 0 ≤ lowProduct r h s u := by
    induction u with
    | zero => simp [lowProduct]
    | succ u ih => simp only [lowProduct]; split <;> first | exact ih (by omega) | exact mul_nonneg (range _ (by omega)).1 (ih (by omega))
  have anti {u z : ℕ} (uz : u ≤ z) (zg : z ≤ g) : lowProduct r h s z ≤ lowProduct r h s u := by
    induction z with
    | zero => have := Nat.eq_zero_of_le_zero uz; subst u; rfl
    | succ z ih =>
      rcases Nat.eq_or_lt_of_le uz with eq | lt
      · rw [eq]
      · apply le_trans _ (ih (by omega) (by omega))
        simp only [lowProduct]; split
        · exact mul_le_of_le_one_left (nonneg _ (by omega)) (range _ (by omega)).2
        · exact le_rfl
  let B := prefixHeight J (j+1)
  have run (z t : ℕ) (zz : z ≤ g) (eq : t+z=D) (tv : t ≤ v) :
      (lowProduct r h s z:ℝ)*B t ≤ B v := by
    by_cases same : t=v
    · rw [same]
      have one := anti (u := 0) (Nat.zero_le z) zz
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by exact_mod_cast one)
    induction z generalizing t with
    | zero => omega
    | succ z ih =>
      have start : s ≤ z := by omega
      have lt := backward_lower_path hJ hj ord alive lo deg ok (by omega : t+1+z=D) (by omega)
      change (backLower r h z:ℝ) ≤ B (t+1)/B t at lt
      have step := (le_div_iff₀ (prefixHeight_pos hJ hj (by omega : t ≤ cutoff J (j+1)))).mp lt
      have next : (lowProduct r h s z:ℝ)*B (t+1) ≤ B v := by
        by_cases eqv : t+1=v
        · rw [eqv]
          exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by exact_mod_cast anti (Nat.zero_le z) (by omega))
        · exact ih (t := t+1) (zz := by omega) (eq := by omega) (tv := by omega) (same := eqv)
      simp only [lowProduct,if_pos start,Rat.cast_mul]
      linarith only [next,mul_le_mul_of_nonneg_left step (by exact_mod_cast nonneg z (by omega) : (0:ℝ)≤lowProduct r h s z)]
  have atN := run (D-N) N (by omega) (by omega) nv
  have cmp := anti (u := D-N) (z := g) (by omega) le_rfl
  have total : (1:ℝ) ≤ (A:ℝ)*lowProduct r h s (D-N) := by
    exact_mod_cast prod.trans (mul_le_mul_of_nonneg_left cmp pA)
  change B N ≤ (A:ℝ)*B v
  calc B N ≤ ((A:ℝ)*lowProduct r h s (D-N))*B N := le_mul_of_one_le_left (Nat.cast_nonneg _) total
       _ = (A:ℝ)*((lowProduct r h s (D-N):ℝ)*B N) := mul_assoc ..
       _ ≤ (A:ℝ)*B v := mul_le_mul_of_nonneg_left atN (by exact_mod_cast pA)

end F4Support.SquareMQ
