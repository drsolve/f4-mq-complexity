import F4Proofs.Ranks.DecreasingKeep

namespace F4Support.SquareMQ
open Real

/-- A rational record for the discrete decreasing-side proof. The last
list is empty when the location bound already certifies V. -/
structure DecCell where
  lo : ℚ
  hi : ℚ
  eps : ℚ
  D : ℚ
  w : ℚ
  h : ℕ
  V : ℚ
  W : ℚ
  E : ℚ
  U : ℚ
  factor : ℚ
  power : ℚ
  num : ℕ
  den : ℕ
  t : ℚ
  s : ℕ
  chain : List ℚ

def DecCell.barrierLocation (c : DecCell) : ℚ :=
  ((1-c.hi)*c.w-(1+c.hi+2*c.eps))/(c.w^2-1)

def DecCell.degreeLower (c : DecCell) : ℚ :=
  c.barrierLocation-(c.h+3)*c.eps

def DecCell.rankCeiling (c : DecCell) : ℚ :=
  c.V+max ((1+1/c.V)*(c.V-1)^2) (2*(1-1/c.W)^2)

def DecCell.keepNumerator (c : DecCell) : ℚ :=
  c.t*((c.s:ℚ)-1/2+1)-c.t^2/2

def DecCell.keepDenominator (c : DecCell) : ℚ :=
  (c.t-1/2)*((c.s:ℚ)-1/2+2)-(c.t-1/2)^2/2

def DecCell.check (c : DecCell) : Bool :=
  decide (0 ≤ c.lo ∧ c.lo ≤ c.hi ∧ c.hi < 1 ∧ c.eps = 1/5000 ∧ 1 < c.w ∧ c.w ≤ 2 ∧
    c.barrierLocation*(c.w^2-1) ≤ (1-c.hi)*c.w-(1+c.hi+2*c.eps) ∧
    1/5 < c.degreeLower ∧ c.E < c.w^c.h ∧ 0 < c.E ∧ 1 < c.U ∧
    1 < c.power ∧ 0 < c.den ∧ c.num ≤ c.den ∧ c.power^c.den ≤ c.U^c.num ∧
    c.factor*(c.U-1) ≤ c.E*(c.power-1) ∧ 1 ≤ c.V ∧ 1 ≤ c.W ∧ c.t ≤ 1 ∧
    0 < c.keepDenominator ∧ (1006/1000)*c.rankCeiling*c.keepDenominator < c.keepNumerator) &&
  match c.chain with
  | [] => decide (1-c.lo-c.degreeLower ≤ c.V*c.degreeLower)
  | x::xs => checkGrowthChain (1+c.lo) (2*(c.hi+c.eps)) (c.D+c.eps) c.V (x::xs) &&
      decide (c.E < xs.prod)

/-- Every accepted record supplies the crossing, the power enclosure, and
the final comparison for arbitrary dimensions satisfying its row bounds. -/
theorem DecCell.sound (c : DecCell) (ok : c.check = true)
    {n k y z a b : ℕ} {J : Set (Mono (n+1))} (hJ : SquareStaircase J)
    (i : Fin (n+1)) (hk : 0 < k) (order : i.val+1+k=n+1)
    (span : cutoff J i.val+2 ≤ cutoff J (i.val+1)) {r : ℕ → ℝ}
    (R : MirrorRootSystem (n+1) k r) {p : ℝ} (P : HeightPeak (smoothHeight (n+1) k) (r 0) p)
    (hy : cutoff J i.val < y) (zy : z=y+1) (az : a=z+1) (cap : a ≤ cutoff J (i.val+1))
    (one : thresholdAt J i z=thresholdAt J i y+2) (two : thresholdAt J i a=thresholdAt J i z+3)
    (hb : 0 < b) (by' : b ≤ y-cutoff J i.val) (idx : 2 ≤ mirrorIndex J i y)
    (large : 5000 ≤ n+1) (loK : (n+1:ℕ)*c.lo ≤ (k+1:ℕ))
    (hiK : ((k+1:ℕ):ℚ) ≤ (n+1:ℕ)*c.hi)
    (degree : ((cutoff J (i.val-1)):ℚ) ≤ (n+1:ℕ)*c.D)
    (room : cutoff J (i.val-1)+1 ≤ cutoff J i.val)
    (group : c.s = min 3 (cutoff J i.val-mirrorIndex J i y))
    (localRatio : prefixRatio J (i.val+1) (mirrorIndex J i y-1) ≤ c.U)
    (peak : prefixHeight J i.val (cutoff J (i.val-1)) ≤ c.factor*prefixHeight J i.val (mirrorIndex J i y))
    (fourth : prefixRatio J i.val (cutoff J (i.val-3)-1) ≤ c.W) :
    let κ := mirrorRowError J i (mirrorDisplacement R hk P)
    mirrorTrigger (thresholdAt J i) κ y a b → (1:ℝ)/2 < κ y-κ z →
    (c.num:ℝ)/c.den ≤ κ y → κ y ≤ c.t → ConfigTwoCertificate J i y z := by
  simp only [DecCell.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨_,_,_,eps,pw,top,barrier,located,gain,pE,pU,pow1,den,_,root,height,pV,pW,t1,pos,rank⟩,check⟩ := ok
  have initial : c.w ≤ ((n+1:ℕ):ℚ)-(k+1:ℕ) := by
    have deep := (t10_prefix_indices hJ (i := i) (by omega) span).1
    have diff : (k+1:ℕ)+2 ≤ n+1 := by omega
    have qq : ((k+1:ℕ):ℚ)+2 ≤ (n+1:ℕ) := by exact_mod_cast diff
    linarith
  have cert : GrowthCrossingCertificate (n+1) (k+1) (cutoff J (i.val-1)) c.E c.V := by
    apply GrowthCrossingCertificate.of_scaled (w := c.w) (h := c.h) (lo := c.lo) (hi := c.hi)
      (D := c.D) (ε := c.eps) (τ := c.barrierLocation) (loc := c.degreeLower)
      (by positivity) (by rw [eps]; have big : (5000:ℚ) ≤ (n+1:ℕ) := by exact_mod_cast large
                          linarith) loK hiK degree pw initial barrier gain le_rfl
      (by linarith only [located]) pE.le pV
    cases eqn : c.chain with
    | nil => left; simpa only [eqn,decide_eq_true_eq] using check
    | cons x xs =>
      simp only [eqn,Bool.and_eq_true,decide_eq_true_eq] at check
      exact Or.inr ⟨x,xs,check⟩
  let θ : ℝ := c.num/c.den
  have ratio : (c.power:ℝ) ≤ (c.U:ℝ)^θ := by
    have dp : (c.den:ℝ) ≠ 0 := by exact_mod_cast den.ne'
    have up : 0 < (c.U:ℝ) := by exact_mod_cast zero_lt_one.trans pU
    have powerPos : 0 < (c.power:ℝ) := by exact_mod_cast zero_lt_one.trans pow1
    have e : ((c.U:ℝ)^θ)^c.den = (c.U:ℝ)^c.num := by
      rw [← rpow_natCast,← rpow_mul up.le,show θ*(c.den:ℝ)=c.num by dsimp [θ]; field_simp, rpow_natCast]
    by_contra! bad
    have bad' := pow_lt_pow_left₀ bad (rpow_pos_of_pos up θ).le den.ne'
    rw [e] at bad'
    exact bad'.not_ge (by exact_mod_cast root)
  have factor : (c.factor:ℝ)*((c.U:ℝ)-1) ≤ (c.E:ℝ)*((c.U:ℝ)^θ-1) := by
    exact (by exact_mod_cast height : (c.factor:ℝ)*(c.U-1) ≤ c.E*(c.power-1)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ratio _) (by exact_mod_cast pE.le))
  intro κ trig gap θlow ut
  apply configTwoCertificate_of_dec_cell hJ i hk order span R P hy zy az cap one two hb by' idx
    (by exact_mod_cast t1) (θ := θ) (by dsimp [θ]; positivity) (by exact_mod_cast pU)
    factor localRatio peak room cert fourth trig gap θlow ut
  have nonneg : 0 ≤ c.rankCeiling := by
    dsimp [DecCell.rankCeiling]
    have := zero_le_one.trans pV
    exact add_nonneg this ((by positivity : 0 ≤ 2*(1-1/c.W)^2).trans (le_max_right ..))
  have cmp : c.rankCeiling ≤ c.keepNumerator/c.keepDenominator := by
    apply (le_div_iff₀ pos).mpr
    nlinarith only [rank,mul_nonneg nonneg pos.le]
  have castCmp : (c.rankCeiling:ℝ) ≤ ((c.keepNumerator / c.keepDenominator : ℚ):ℝ) :=
    by exact_mod_cast cmp
  dsimp [DecCell.rankCeiling,DecCell.keepNumerator,DecCell.keepDenominator] at castCmp
  push_cast at castCmp
  rw [← group]
  exact castCmp

/-- Closed rectangles in the original coordinates k/m and the rounding error. -/
inductive DecCell.Covered : ℚ → ℚ → ℚ → ℚ → ℕ → Prop
  | cell (c : DecCell) (accepted : c.check = true) :
      Covered c.lo (c.hi-c.eps) (c.num/c.den) c.t c.s
  | parameter {a b d l u s} : Covered a b l u s → Covered b d l u s → Covered a d l u s
  | rounding {a b l t u s} : Covered a b l t s → Covered a b t u s → Covered a b l u s

theorem DecCell.Covered.of_endpoints (c : DecCell) (ok : c.check = true) {a b l u : ℚ} {s : ℕ}
    (ends : c.lo = a ∧ c.hi-c.eps = b ∧ (c.num:ℚ)/c.den = l ∧ c.t = u ∧ c.s = s) :
    DecCell.Covered a b l u s := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ends
  exact .cell c ok

theorem DecCell.Covered.select {a b l u : ℚ} {s : ℕ} (cover : DecCell.Covered a b l u s)
    (ρ θ : ℝ) (aρ : (a:ℝ) ≤ ρ) (ρb : ρ ≤ b) (lθ : (l:ℝ) ≤ θ) (θu : θ ≤ u) :
    ∃ c : DecCell, c.check = true ∧ c.s = s ∧ (c.lo:ℝ) ≤ ρ ∧ ρ ≤ (c.hi:ℝ)-c.eps ∧
        (c.num:ℝ)/c.den ≤ θ ∧ θ ≤ c.t := by
  induction cover with
  | cell c ok =>
    push_cast at lθ
    exact ⟨c,ok,rfl,aρ,by exact_mod_cast ρb,lθ,θu⟩
  | @parameter a mid d l u s _ _ left right =>
    rcases le_total ρ (mid:ℝ) with hm | hm
    · exact left aρ hm lθ θu
    · exact right hm ρb lθ θu
  | @rounding a b l mid u s _ _ left right =>
    rcases le_total θ (mid:ℝ) with hm | hm
    · exact left aρ ρb lθ hm
    · exact right aρ ρb hm θu

end F4Support.SquareMQ
