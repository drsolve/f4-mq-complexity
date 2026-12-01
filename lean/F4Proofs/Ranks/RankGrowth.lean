import F4Proofs.Ranks.OneStepBound

namespace F4Support.SquareMQ

/-- Forward ratio certificate. The scaled numerator must be nonnegative
before replacing the true degree by its upper bound. -/
def checkGrowthChain (a b cap v : ℚ) : List ℚ → Bool
  | [] => true
  | w :: ws =>
    decide (0 ≤ a*(1-1/v)-b ∧ 1 < w ∧ w ≤ 1/v+(a*(1-1/v)-b)/cap) &&
      checkGrowthChain a b cap w ws

private theorem chain_prod_pos {a b cap v : ℚ} {ws : List ℚ}
    (ok : checkGrowthChain a b cap v ws = true) : 0 < ws.prod := by
  induction ws generalizing v with
  | nil => simp
  | cons z zs ih =>
    simp only [checkGrowthChain,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact mul_pos (lt_trans zero_lt_one ok.1.2.1) (ih ok.2)

private theorem forward_lower {m K t x v a b cap r : ℝ}
    (hm : 0 < m) (ht : 0 < t) (fac : 0 ≤ m+K+2-t)
    (recurrence : t*r+(m+K+2-t)/x=m-K)
    (one : 1 ≤ v) (vx : v ≤ x) (A : m*a ≤ m+K+2) (B : 2*(K+1) ≤ m*b)
    (T : t ≤ m*cap) (num : 0 ≤ a*(1-1/v)-b) :
    1/v+(a*(1-1/v)-b)/cap ≤ r := by
  have pv : 0 < v := lt_of_lt_of_le zero_lt_one one
  have cv : 0 < cap := pos_of_mul_pos_right (ht.trans_le T) hm.le
  have inv := div_le_div_of_nonneg_left fac pv vx
  have h1 : 0 ≤ 1-1/v := sub_nonneg.mpr ((div_le_one pv).mpr one)
  have shift := mul_le_mul_of_nonneg_right A h1
  have scale := mul_le_mul_of_nonneg_right T (div_nonneg num cv.le)
  have cancel : cap*((a*(1-1/v)-b)/cap)=a*(1-1/v)-b := mul_div_cancel₀ _ cv.ne'
  have unit : t*(1/v)+(m+K+2)*(1-1/v)-2*(K+1) = m-K-(m+K+2-t)/v := by ring
  apply (le_of_mul_le_mul_left · ht)
  rw [mul_add]
  calc
    t*(1/v)+t*((a*(1-1/v)-b)/cap) ≤ t*(1/v)+m*(a*(1-1/v)-b) := by
      rw [mul_assoc,cancel] at scale
      linarith only [scale]
    _ ≤ t*(1/v)+(m+K+2)*(1-1/v)-2*(K+1) := by linarith only [shift,B]
    _ ≤ t*r := by linarith only [unit,inv,recurrence]

theorem prefixRatio_recurrence_before_cutoff {m j K d : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1 < m) (ord : j+1+K=m) (alive : d+2 ≤ cutoff J (j+1)) :
    ((d:ℝ)+2)*prefixRatio J (j+1) (d+1) + ((m:ℝ)+K-d)/prefixRatio J (j+1) d = m-K := by
  have eqn := hilbert_ratio_recurrence hJ ord
    ((prefix_nonempty_iff_le_cutoff hJ (⟨j+1,hj⟩ : Fin m) _).2 alive)
  simpa only [prefixRatio,prefixHeight,div_div_eq_mul_div,mul_div_assoc] using eqn

private theorem ratio_zero {m j K : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1 < m) (ord : j+1+K=m) (alive : 1 ≤ cutoff J (j+1)) :
    prefixRatio J (j+1) 0 = (m:ℝ)-K := by
  have val (d : ℕ) (hd : d ≤ cutoff J (j+1)) := signed_of_nonempty hJ ord
    ((prefix_nonempty_iff_le_cutoff hJ (⟨j+1,hj⟩ : Fin m) _).2 hd)
  have z := val 0 (by omega)
  have o := val 1 alive
  rw [signed_one] at o
  rw [signed_zero] at z
  unfold prefixRatio prefixHeight
  have zz : ((prefixSlice J (j+1) 0).card:ℝ)=1 := by exact_mod_cast z.symm
  rw [zz,div_one]
  exact_mod_cast o.symm

theorem prefixRatio_at_peak_le_one {m j : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1 < m) (room : cutoff J j ≤ cutoff J (j+1)) :
    prefixRatio J (j+1) (cutoff J j) ≤ 1 := by
  let n := cutoff J j
  have empty : prefixSlice J j (n+1) = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hn =>
    Nat.not_succ_le_self n ((prefix_nonempty_iff_le_cutoff hJ ⟨j,by omega⟩ _).1 hn)
  have diff := hilbert_prefix_difference hJ (⟨j,by omega⟩ : Fin m) n
  change (prefixSlice J j (n+1)).card = _ at diff
  rw [empty,Finset.card_empty] at diff
  apply (div_le_one (prefixHeight_pos hJ hj room)).mpr
  unfold prefixHeight
  exact_mod_cast Nat.sub_eq_zero_iff_le.mp diff.symm

section
variable {m j K : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
  (hj : j+1 < m) (ord : j+1+K=m)
  (room : cutoff J j+1 ≤ cutoff J (j+1))
  {a b cap : ℚ} (A : (m:ℝ)*a ≤ m+K+2) (B : 2*((K:ℝ)+1) ≤ m*b)
  (T : (cutoff J j:ℝ)+1 ≤ m*cap)
include hJ hj ord room A B T

omit T in
private theorem growth_step_at {d : ℕ} (before : d < cutoff J j) {v w : ℚ}
    (degree : (d:ℝ)+2 ≤ m*cap) (one : 1 ≤ v) (lower : (v:ℝ) ≤ prefixRatio J (j+1) d)
    (num : 0 ≤ a*(1-1/v)-b) (inc : 1 < w) (step : w ≤ 1/v+(a*(1-1/v)-b)/cap) :
    d+1 < cutoff J j ∧ (w:ℝ) ≤ prefixRatio J (j+1) (d+1) := by
  have eqn := prefixRatio_recurrence_before_cutoff hJ hj ord (by omega : d+2 ≤ cutoff J (j+1))
  have half := cutoff_double_le hJ (⟨j,by omega⟩ : Fin m)
  change 2*cutoff J j ≤ m at half
  have fac : (d:ℝ) ≤ m := by exact_mod_cast (by omega : d ≤ m)
  have low := forward_lower (m := (m:ℝ)) (K := (K:ℝ)) (t := (d:ℝ)+2)
    (by exact_mod_cast (by omega : 0 < m)) (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) K])
    (by simpa only [show (m:ℝ)+K+2-(d+2)=m+K-d by ring] using eqn)
    (by exact_mod_cast one) lower A B degree (by exact_mod_cast num)
  have bound := le_trans (by exact_mod_cast step : (w:ℝ) ≤ _) low
  refine ⟨?_,bound⟩
  by_contra! past
  have peak : d+1=cutoff J j := by omega
  rw [peak] at bound
  exact (not_lt_of_ge (prefixRatio_at_peak_le_one hJ hj (by omega)))
    ((by exact_mod_cast inc : (1:ℝ) < w).trans_le bound)

private theorem growth_step {d : ℕ} (before : d < cutoff J j) {v w : ℚ}
    (one : 1 ≤ v) (lower : (v:ℝ) ≤ prefixRatio J (j+1) d)
    (num : 0 ≤ a*(1-1/v)-b) (inc : 1 < w) (step : w ≤ 1/v+(a*(1-1/v)-b)/cap) :
    d+1 < cutoff J j ∧ (w:ℝ) ≤ prefixRatio J (j+1) (d+1) := by
  apply growth_step_at hJ hj ord room A B before _ one lower num inc step
  exact le_trans (by exact_mod_cast (by omega : d+2 ≤ cutoff J j+1) : (d:ℝ)+2 ≤ (cutoff J j:ℝ)+1) T

private theorem growth_product {d : ℕ} {v : ℚ} {ws : List ℚ}
    (before : d < cutoff J j) (one : 1 ≤ v) (lower : (v:ℝ) ≤ prefixRatio J (j+1) d)
    (ok : checkGrowthChain a b cap v ws = true) :
    (ws.prod:ℝ)*prefixHeight J (j+1) (d+1) ≤ prefixHeight J (j+1) (cutoff J j) := by
  induction ws generalizing d v with
  | nil => simpa using prefixHeight_mono_before_peak hJ (by omega : j < m) (by omega : d+1 ≤ cutoff J j) le_rfl
  | cons w ws ih =>
    simp only [checkGrowthChain,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨num,inc,step⟩,tail⟩ := ok
    obtain ⟨bef,bound⟩ := growth_step hJ hj ord room A B T before one lower num inc step
    have height := (le_div_iff₀ (prefixHeight_pos hJ hj (by omega : d+1 ≤ cutoff J (j+1)))).mp bound
    have next := ih bef inc.le bound tail
    have positive := (chain_prod_pos tail).le
    simp only [List.prod_cons,Rat.cast_mul]
    rw [mul_comm (w:ℝ),mul_assoc]
    exact (mul_le_mul_of_nonneg_left height (by exact_mod_cast positive)).trans next

/-- A candidate ratio forces too much growth before the discrete peak.
The first successor ratio is skipped in the product because the input
height is at d+2, whereas the tested ratio is at d. -/
theorem prefixRatio_lt_of_growth {d : ℕ} {v w : ℚ} {ws : List ℚ}
    (before : d < cutoff J j) (one : 1 ≤ v)
    (ok : checkGrowthChain a b cap v (w::ws) = true)
    (excess : prefixHeight J (j+1) (cutoff J j) < (ws.prod:ℝ)*prefixHeight J (j+1) (d+2)) :
    prefixRatio J (j+1) d < v := by
  by_contra! lower
  simp only [checkGrowthChain,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨bef,bound⟩ := growth_step hJ hj ord room A B T before one lower ok.1.1 ok.1.2.1 ok.1.2.2
  exact excess.not_ge (growth_product hJ hj ord room A B T bef ok.1.2.1.le bound ok.2)

end
/-- A variable degree ceiling increases by ε at each forward step. -/
def checkLocalGrowth (a b ε cap v : ℚ) : List ℚ → Bool
  | [] => true
  | w :: ws => decide (0 ≤ a*(1-1/v)-b ∧ 1 < w ∧ w ≤ 1/v+(a*(1-1/v)-b)/cap) &&
      checkLocalGrowth a b ε (cap+ε) w ws

private theorem checkedLocal_prod_pos {a b ε cap v : ℚ} {xs : List ℚ}
    (ok : checkLocalGrowth a b ε cap v xs = true) : 0 < xs.prod := by
  induction xs generalizing v cap with
  | nil => simp
  | cons w ws ih =>
    simp only [checkLocalGrowth,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact mul_pos (zero_lt_one.trans ok.1.2.1) (ih ok.2)

private theorem local_growth_product {m j K : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1 < m) (ord : j+1+K=m) (room : cutoff J j+1 ≤ cutoff J (j+1))
    {a b ε : ℚ} (A : (m:ℝ)*a ≤ m+K+2) (B : 2*((K:ℝ)+1) ≤ m*b) (scale : 1 ≤ (m:ℝ)*ε)
    {d : ℕ} {v cap : ℚ} {ws : List ℚ} (before : d < cutoff J j) (one : 1 ≤ v)
    (degree : (d:ℝ)+2 ≤ m*cap) (lower : (v:ℝ) ≤ prefixRatio J (j+1) d)
    (checked : checkLocalGrowth a b ε cap v ws = true) :
    (ws.prod:ℝ)*prefixHeight J (j+1) (d+1) ≤ prefixHeight J (j+1) (cutoff J j) := by
  induction ws generalizing d v cap with
  | nil => simpa using prefixHeight_mono_before_peak hJ (by omega : j < m) (by omega : d+1 ≤ cutoff J j) le_rfl
  | cons w ws ih =>
    simp only [checkLocalGrowth,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨num,inc,step⟩,tail⟩ := checked
    obtain ⟨bef,bound⟩ := growth_step_at hJ hj ord room A B before degree one lower num inc step
    have next := ih bef inc.le (by push_cast; linarith only [degree,scale]) bound tail
    have height := (le_div_iff₀ (prefixHeight_pos hJ hj (by omega : d+1 ≤ cutoff J (j+1)))).mp bound
    have pos : (0:ℝ) ≤ ws.prod := by exact_mod_cast (checkedLocal_prod_pos tail).le
    simp only [List.prod_cons,Rat.cast_mul]
    rw [mul_comm (w:ℝ),mul_assoc]
    exact (mul_le_mul_of_nonneg_left height pos).trans next

theorem prefixRatio_lt_of_local_growth {m j K : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1 < m) (ord : j+1+K=m) (room : cutoff J j+1 ≤ cutoff J (j+1))
    {a b ε : ℚ} (A : (m:ℝ)*a ≤ m+K+2) (B : 2*((K:ℝ)+1) ≤ m*b) (scale : 1 ≤ (m:ℝ)*ε)
    {d : ℕ} {v cap w : ℚ} {ws : List ℚ} (before : d < cutoff J j) (one : 1 ≤ v)
    (degree : (d:ℝ)+2 ≤ m*cap) (ok : checkLocalGrowth a b ε cap v (w::ws) = true)
    (excess : prefixHeight J (j+1) (cutoff J j) < (ws.prod:ℝ)*prefixHeight J (j+1) (d+2)) :
    prefixRatio J (j+1) d < v := by
  by_contra! lower
  simp only [checkLocalGrowth,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨bef,bound⟩ := growth_step_at hJ hj ord room A B before degree one lower ok.1.1 ok.1.2.1 ok.1.2.2
  exact excess.not_ge (local_growth_product hJ hj ord room A B scale bef ok.1.2.1.le
    (by push_cast; linarith only [degree,scale]) bound ok.2)

/-- A constant lower barrier for the forward recurrence on the rising row.
The polynomial test includes the step at the proposed last index. -/
private theorem barrier_ratio {m j K : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1 < m) (ord : j+1+K=m) (room : cutoff J j+1 ≤ cutoff J (j+1))
    {w T : ℝ} (one : 1 < w) (base : w ≤ (m:ℝ)-K)
    (barrier : T*(w^2-1) ≤ ((m:ℝ)-K)*w-((m:ℝ)+K+2))
    {t : ℕ} (tp : t ≤ cutoff J j) (endpt : (t:ℝ)+1 ≤ T) :
    w ≤ prefixRatio J (j+1) t := by
  induction t with
  | zero => rwa [ratio_zero hJ hj ord (by omega)]
  | succ d ih =>
    push_cast at endpt
    have lower := ih (by omega) (by linarith)
    have eqn := prefixRatio_recurrence_before_cutoff hJ hj ord (by omega : d+2 ≤ cutoff J (j+1))
    have half := cutoff_double_le hJ (⟨j,by omega⟩ : Fin m)
    change 2*cutoff J j ≤ m at half
    have dm : (d:ℝ) ≤ m := by exact_mod_cast (by omega : d ≤ m)
    have pos := zero_lt_one.trans one
    have num : 0 ≤ (m:ℝ)+K-d := by linarith [Nat.cast_nonneg (α := ℝ) K]
    have cmp := div_le_div_of_nonneg_left num pos lower
    have sq : 0 ≤ w^2-1 := by nlinarith
    have test := (mul_le_mul_of_nonneg_right (by linarith only [endpt] : (d:ℝ)+2 ≤ T) sq).trans barrier
    have linear : ((d:ℝ)+2)*w + ((m:ℝ)+K-d)/w ≤ m-K := by
      have h := (div_le_iff₀ pos).mpr (show (m:ℝ)+K-d ≤ ((m-K)-((d:ℝ)+2)*w)*w by
        linarith only [test])
      linarith only [h]
    exact (le_of_mul_le_mul_left (by linarith only [cmp,eqn,linear])
      (by positivity : 0 < (d:ℝ)+2))

/-- A barrier greater than one cannot hold at the integer peak. -/
theorem cutoff_after_barrier {m j K : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1 < m) (ord : j+1+K=m) (room : cutoff J j+1 ≤ cutoff J (j+1))
    {w T : ℝ} (one : 1 < w) (base : w ≤ (m:ℝ)-K)
    (barrier : T*(w^2-1) ≤ ((m:ℝ)-K)*w-((m:ℝ)+K+2)) :
    T < (cutoff J j:ℝ)+1 := by
  by_contra! early
  exact one.not_ge ((barrier_ratio hJ hj ord room one base barrier le_rfl early).trans
    (prefixRatio_at_peak_le_one hJ hj (by omega)))

/-- Locate an actual crossing before taking either preceding ratio. A block
of h ratios above w would exceed the available peak-height budget. -/
theorem prefixGrowth_location {m j K : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1 < m) (ord : j+1+K=m) (room : cutoff J j+1 ≤ cutoff J (j+1))
    {q h : ℕ} (qp : q ≤ cutoff J j) {w T E : ℝ} (one : 1 < w)
    (base : w ≤ (m:ℝ)-K) (barrier : T*(w^2-1) ≤ ((m:ℝ)-K)*w-((m:ℝ)+K+2))
    (budget : prefixHeight J (j+1) (cutoff J j) ≤ E*prefixHeight J (j+1) q)
    (gain : E < w^h) : T < (q:ℝ)+h := by
  by_contra! tooEarly
  have walk (s : ℕ) (len : s ≤ h) : q+s ≤ cutoff J j ∧
      w^s*prefixHeight J (j+1) q ≤ prefixHeight J (j+1) (q+s) := by
    induction s with
    | zero => simpa using qp
    | succ s ih =>
      obtain ⟨cap,old⟩ := ih (by omega)
      have bound : ((q+s:ℕ):ℝ)+1 ≤ T := by
        push_cast
        have sl : (s:ℝ)+1 ≤ h := by exact_mod_cast len
        linarith
      have lower := barrier_ratio hJ hj ord room one base barrier cap bound
      have before : q+s < cutoff J j := by
        apply lt_of_le_of_ne cap
        rintro eq
        rw [eq] at lower
        exact one.not_ge (lower.trans (prefixRatio_at_peak_le_one hJ hj (by omega)))
      have growth := (le_div_iff₀ (prefixHeight_pos hJ hj (by omega : q+s ≤ cutoff J (j+1)))).mp lower
      refine ⟨by omega,?_⟩
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left old (zero_lt_one.trans one).le).trans growth
  obtain ⟨cap,high⟩ := walk h le_rfl
  have peak := prefixHeight_mono_before_peak hJ (by omega : j < m) cap le_rfl
  exact (mul_lt_mul_of_pos_right gain (prefixHeight_pos hJ hj (by omega : q ≤ cutoff J (j+1)))).not_ge
    (high.trans (peak.trans budget))

/-- The crossing is constructed from the actual keep. The barrier excludes
degrees zero and one before either preceding ratio is used. -/
theorem crossing_of_growth_budget {m j K : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1 < m) (ord : j+1+K=m) (room : cutoff J j+1 ≤ cutoff J (j+1))
    {Y : ℕ} (cap : (Y:ℝ) ≤ prefixHeight J (j+1) (cutoff J j))
    {h : ℕ} {w T E : ℝ} (one : 1 < w) (base : w ≤ (m:ℝ)-K)
    (barrier : T*(w^2-1) ≤ ((m:ℝ)-K)*w-((m:ℝ)+K+2))
    (budget : prefixHeight J (j+1) (cutoff J j) ≤ E*Y) (nonneg : 0 ≤ E)
    (gain : E < w^h) (loc : (h:ℝ)+1 ≤ T) :
    ∃ q, 2 ≤ q ∧ q ≤ cutoff J j ∧ prefixHeight J (j+1) (q-1) < Y ∧
      (Y:ℝ) ≤ prefixHeight J (j+1) q ∧ T < (q:ℝ)+h := by
  classical
  have existsQ : ∃ q, (Y:ℝ) ≤ prefixHeight J (j+1) q := ⟨_,cap⟩
  let q := Nat.find existsQ
  have yq : (Y:ℝ) ≤ prefixHeight J (j+1) q := Nat.find_spec existsQ
  have peak : q ≤ cutoff J j := Nat.find_min' existsQ cap
  have after := prefixGrowth_location hJ hj ord room peak one base barrier
    (budget.trans (mul_le_mul_of_nonneg_left yq nonneg)) gain
  have first : (1:ℝ) < q := by linarith only [loc,after]
  have live : 1 < q := by exact_mod_cast first
  refine ⟨q,by omega,peak,?_,yq,after⟩
  exact lt_of_not_ge (Nat.find_min existsQ (by change q-1 < q; omega))

/-- T2.1 for the actual ratios at and before the integer peak. -/
theorem prefixRatio_forward_ceiling {m j K : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1 < m) (ord : j+1+K=m) (room : cutoff J j+1 ≤ cutoff J (j+1))
    {d : ℕ} (cap : d ≤ cutoff J j) :
    prefixRatio J (j+1) d ≤ ((m:ℝ)-K-d)/(d+1) := by
  induction d with
  | zero => simp [ratio_zero hJ hj ord (by omega)]
  | succ d ih =>
    have old := ih (by omega)
    have dp : 0 < prefixRatio J (j+1) d := div_pos
      (prefixHeight_pos hJ hj (by omega)) (prefixHeight_pos hJ hj (by omega))
    have eqn := prefixRatio_recurrence_before_cutoff hJ hj ord (by omega : d+2 ≤ cutoff J (j+1))
    have step := (le_div_iff₀ (by positivity : 0 < (d:ℝ)+1)).mp old
    have reciprocal : (d:ℝ)+1 ≤ ((m:ℝ)+K-d)/prefixRatio J (j+1) d := by
      apply (le_div_iff₀ dp).mpr
      linarith only [step,Nat.cast_nonneg (α := ℝ) K,mul_comm (prefixRatio J (j+1) d) ((d:ℝ)+1)]
    push_cast
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [reciprocal,eqn,mul_comm (prefixRatio J (j+1) (d+1)) ((d:ℝ)+1+1)]

/-- The two routes used by bisection certify the ceiling at the same
crossing: either the initial forward bound, or a successful growth trial. -/
theorem growth_crossing_ratio {m j K : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1 < m) (ord : j+1+K=m) (room : cutoff J j+1 ≤ cutoff J (j+1))
    {Y : ℕ} (capY : (Y:ℝ) ≤ prefixHeight J (j+1) (cutoff J j))
    {h : ℕ} {w T E : ℝ} (one : 1 < w) (base : w ≤ (m:ℝ)-K)
    (barrier : T*(w^2-1) ≤ ((m:ℝ)-K)*w-((m:ℝ)+K+2))
    (budget : prefixHeight J (j+1) (cutoff J j) ≤ E*Y) (nonneg : 0 ≤ E)
    (gain : E < w^h) (loc : (h:ℝ)+2 ≤ T)
    {a b cap V : ℚ} (vpos : 1 ≤ V) (A : (m:ℝ)*a ≤ m+K+2)
    (B : 2*((K:ℝ)+1) ≤ m*b) (limit : (cutoff J j:ℝ)+1 ≤ m*cap)
    (checked : (m:ℝ)-K-(T-h-2) ≤ V*(T-h-2+1) ∨
      ∃ x xs, checkGrowthChain a b cap V (x::xs) = true ∧ E < (xs.prod:ℝ)) :
    ∃ q, 2 ≤ q ∧ q ≤ cutoff J j ∧ prefixHeight J (j+1) (q-1) < Y ∧
      (Y:ℝ) ≤ prefixHeight J (j+1) q ∧ prefixRatio J (j+1) (q-2) ≤ V := by
  obtain ⟨q,q2,qn,prev,hit,after⟩ := crossing_of_growth_budget hJ hj ord room capY
    one base barrier budget nonneg gain (by linarith)
  refine ⟨q,q2,qn,prev,hit,?_⟩
  rcases checked with initial | ⟨x,xs,chain,excess⟩
  · apply (prefixRatio_forward_ceiling hJ hj ord room (d := q-2) (by omega)).trans
    apply (div_le_iff₀ (by positivity)).mpr
    rw [Nat.cast_sub q2]; push_cast
    have vnonneg : (0:ℝ) ≤ V := by exact_mod_cast (by linarith : (0:ℚ) ≤ V)
    have up := mul_le_mul_of_nonneg_left (by linarith only [after] : T-h-2+1 ≤ (q:ℝ)-2+1) vnonneg
    linarith only [initial,up,after]
  · apply (prefixRatio_lt_of_growth hJ hj ord room A B limit (by omega : q-2 < cutoff J j) vpos chain ?_).le
    rw [show q-2+2=q by omega]
    exact (budget.trans (mul_le_mul_of_nonneg_left hit nonneg)).trans_lt
      (mul_lt_mul_of_pos_right excess (prefixHeight_pos hJ hj (by omega)))

/-- Arithmetic evidence for locating a crossing and bounding its preceding
ratio. Parameters may be instantiated uniformly on a rational cell. -/
structure GrowthCrossingCertificate (m K n : ℕ) (E V : ℚ) where
  steps : ℕ
  barrierRatio : ℚ
  location : ℚ
  a : ℚ
  b : ℚ
  cap : ℚ
  one : 1 < barrierRatio
  initial : barrierRatio ≤ (m:ℚ)-K
  barrier : location*(barrierRatio^2-1) ≤ ((m:ℚ)-K)*barrierRatio-((m:ℚ)+K+2)
  gain : E < barrierRatio^steps
  located : (steps:ℚ)+2 ≤ location
  budget_nonneg : 0 ≤ E
  ceiling : 1 ≤ V
  lower_a : (m:ℚ)*a ≤ m+K+2
  upper_b : 2*((K:ℚ)+1) ≤ m*b
  last : (n:ℚ)+1 ≤ m*cap
  check : (m:ℚ)-K-(location-steps-2) ≤ V*(location-steps-2+1) ∨
    ∃ x xs, checkGrowthChain a b cap V (x::xs) = true ∧ E < xs.prod

/-- Transfer a scaled rational cell to every integer dimension in it.
The same proposed barrier and ratio chain work throughout the cell. -/
def GrowthCrossingCertificate.of_scaled {m K n h : ℕ} {E V w τ loc D lo hi ε : ℚ}
    (pm : 0 < (m:ℚ)) (scale : 1 ≤ (m:ℚ)*ε)
    (Klo : m*lo ≤ (K:ℚ)) (Khi : (K:ℚ) ≤ m*hi) (peak : (n:ℚ) ≤ m*D)
    (pw : 1 < w) (initial : w ≤ (m:ℚ)-K)
    (barrier : τ*(w^2-1) ≤ (1-hi)*w-(1+hi+2*ε)) (gain : E < w^h)
    (shift : loc ≤ τ-(h+3)*ε) (ploc : 0 ≤ loc) (pE : 0 ≤ E) (pV : 1 ≤ V)
    (checked : 1-lo-loc ≤ V*loc ∨ ∃ x xs,
      checkGrowthChain (1+lo) (2*(hi+ε)) (D+ε) V (x::xs) = true ∧ E < xs.prod) :
    GrowthCrossingCertificate m K n E V := by
  have hscale := mul_le_mul_of_nonneg_left scale (by positivity : (0:ℚ) ≤ h+3)
  have location : (m:ℚ)*loc ≤ m*τ-h-2 := by
    linarith only [mul_le_mul_of_nonneg_left shift pm.le,hscale]
  refine ⟨h,w,m*τ,1+lo,2*(hi+ε),D+ε,pw,initial,?_,gain,?_,pE,pV,?_,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left barrier pm.le,Khi,scale,
      mul_le_mul_of_nonneg_right Khi (zero_lt_one.trans pw).le]
  · linarith only [location,mul_nonneg pm.le ploc]
  · linarith only [Klo]
  · linarith only [Khi,scale]
  · linarith only [peak,scale]
  · rcases checked with raw | chain
    · left
      have Vpos := zero_le_one.trans pV
      linarith only [mul_le_mul_of_nonneg_left raw pm.le,Klo,location,
        mul_le_mul_of_nonneg_left location Vpos,Vpos]
    · exact Or.inr chain

theorem GrowthCrossingCertificate.sound {m j K : ℕ} {J : Set (Mono m)} {E V : ℚ}
    (c : GrowthCrossingCertificate m K (cutoff J j) E V) (hJ : SquareStaircase J)
    (hj : j+1 < m) (ord : j+1+K=m) (room : cutoff J j+1 ≤ cutoff J (j+1))
    {Y : ℕ} (capY : (Y:ℝ) ≤ prefixHeight J (j+1) (cutoff J j))
    (budget : prefixHeight J (j+1) (cutoff J j) ≤ (E:ℝ)*Y) :
    ∃ q, 2 ≤ q ∧ q ≤ cutoff J j ∧ prefixHeight J (j+1) (q-1) < Y ∧
      (Y:ℝ) ≤ prefixHeight J (j+1) q ∧ prefixRatio J (j+1) (q-2) ≤ V := by
  apply growth_crossing_ratio hJ hj ord room capY (w := (c.barrierRatio:ℝ))
    (T := (c.location:ℝ)) (h := c.steps) (a := c.a) (b := c.b) (cap := c.cap)
    (by exact_mod_cast c.one) (by exact_mod_cast c.initial) (by exact_mod_cast c.barrier) budget
    (by exact_mod_cast c.budget_nonneg) (by exact_mod_cast c.gain) (by exact_mod_cast c.located)
    c.ceiling (by exact_mod_cast c.lower_a) (by exact_mod_cast c.upper_b) (by exact_mod_cast c.last)
  rcases c.check with initial | ⟨x,xs,chain,gain⟩
  · left; exact_mod_cast initial
  · right; exact ⟨x,xs,chain,by exact_mod_cast gain⟩

end F4Support.SquareMQ
