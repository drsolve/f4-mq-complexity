import F4Proofs.Mirror.CurvatureZero
import F4Proofs.Mirror.CurvatureCertificate

namespace F4Support.SquareMQ
open Real Set Finset CurvatureCertificate

private noncomputable def logBound (g u : ℝ) :=
  let w := 1+u/2
  log (w+g) - log (w-g) + g*u/(w^2-g^2)

/-- D₁'s lower bound divided by 2g, with a finite positive log series.
This expression is defined also at g=0. -/
private noncomputable def normalizedSeries (g u : ℝ) (n : ℕ) :=
  let w := 1+u/2
  (∑ j ∈ range n, (g/w)^(2*j)/(w*(2*(j:ℝ)+1))) + u/(2*(w^2-g^2))

private theorem lowerD_eq (n : ℕ) {g u : ℝ} (pg : 0 ≤ g) (g1 : g < 1) (hu : 0 ≤ u) :
    lowerD g u n = 2*g*normalizedSeries g u n := by
  let w := 1+u/2
  have pw : 0 < w := by dsimp [w]; linarith
  have den : 0 < w^2-g^2 := sub_pos.mpr (sq_lt_sq' (by linarith) (by dsimp [w]; linarith))
  unfold lowerD normalizedSeries
  change 2*_+(g/w)*u/(w*(1-(g/w)^2))=2*g*(_+u/(2*(w^2-g^2)))
  rw [mul_add]
  congr 1
  · rw [Finset.mul_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [pow_succ]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · have ht : w*(1-(g/w)^2)=(w^2-g^2)/w := by field_simp [pw.ne']
    rw [ht]
    field_simp [pw.ne',den.ne']

private theorem lowerD_le (n : ℕ) {g u : ℝ} (pg : 0 ≤ g) (g1 : g < 1) (hu : 0 ≤ u) :
    lowerD g u n ≤ logBound g u := by
  let w := 1+u/2
  have pw : 0 < w := by dsimp [w]; linarith
  have gw : g < w := by dsimp [w]; linarith
  have h0 : 0 ≤ g/w := div_nonneg pg pw.le
  have h1 : g/w < 1 := (div_lt_one pw).mpr gw
  have series := Real.hasSum_log_sub_log_of_abs_lt_one ((abs_of_nonneg h0).trans_lt h1)
  have finite := sum_le_hasSum (range n) (fun j _ => by positivity) series
  have logEq (q : ℝ) (pq : 0 < w+q) : log (1+q/w)=log (w+q)-log w := by
    rw [← log_div pq.ne' pw.ne']; congr 1; field_simp [pw.ne']
  rw [logEq g (by linarith),show 1-g/w=1+(-g)/w by ring,logEq (-g) (by linarith),
    ← sub_eq_add_neg w g] at finite
  unfold lowerD logBound
  change 2*(∑ j ∈ range n, (g/w)^(2*j+1)/(2*(j:ℝ)+1))+(g/w)*u/(w*(1-(g/w)^2))
    ≤ log (w+g)-log (w-g)+g*u/(w^2-g^2)
  have ht : w*(1-(g/w)^2)=(w^2-g^2)/w := by field_simp [pw.ne']
  rw [ht]
  have corr : g/w*u/((w^2-g^2)/w)=g*u/(w^2-g^2) := by
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    field_simp [pw.ne']
  rw [corr,Finset.mul_sum]
  apply add_le_add_left
  apply le_trans (b := ∑ j ∈ range n, 2*(1/(2*(j:ℝ)+1))*(g/w)^(2*j+1)) ?_ (by linarith only [finite])
  apply sum_le_sum
  intro j _
  exact le_of_eq (by ring)

private theorem normalizedSeries_mono (n : ℕ) {a b u : ℝ} (pa : 0 ≤ a) (ab : a ≤ b) (b1 : b < 1)
    (hu : 0 ≤ u) : normalizedSeries a u n ≤ normalizedSeries b u n := by
  let w := 1+u/2
  have pw : 0 < w := by dsimp [w]; linarith
  have den : 0 < w^2-b^2 := sub_pos.mpr (sq_lt_sq' (by linarith) (by dsimp [w]; linarith))
  apply add_le_add
  · apply sum_le_sum
    intro j _
    change (a/w)^_/(w*(2*(j:ℝ)+1)) ≤ (b/w)^_/(w*(2*(j:ℝ)+1))
    gcongr
  · change u/(2*(w^2-a^2)) ≤ u/(2*(w^2-b^2))
    apply div_le_div_of_nonneg_left hu (by positivity)
    linarith only [pow_le_pow_left₀ pa ab 2]

private theorem logBound_anti {g : ℝ} (pg : 0 ≤ g) (g1 : g < 1) :
    AntitoneOn (logBound g) (Set.Ici 0) := by
  have diff (u : ℝ) (hu : 0 ≤ u) :
      let w := 1+u/2
      HasDerivAt (logBound g) (-(g*u*w)/(w^2-g^2)^2) u := by
    let w := 1+u/2
    have pw : 0 < w := by dsimp [w]; linarith
    have hm : 0 < w-g := by dsimp [w]; linarith
    have hp : 0 < w+g := by linarith
    have D : w^2-g^2=(w-g)*(w+g) := by ring
    have den : 0 < w^2-g^2 := D ▸ mul_pos hm hp
    have dw := ((hasDerivAt_id u).div_const 2).const_add 1
    apply ((((dw.add_const g).log hp.ne').sub ((dw.sub_const g).log hm.ne')).add
      (((hasDerivAt_id u).const_mul g).div ((dw.pow 2).sub_const (g^2)) den.ne')).congr_deriv
    change (1/2)/(w+g)-(1/2)/(w-g)+(g*1*(w^2-g^2)-g*u*(2*w^(2-1)*(1/2)))/(w^2-g^2)^2 =
      -(g*u*w)/(w^2-g^2)^2
    field_simp [hm.ne',hp.ne',den.ne']
    dsimp only [w]
    ring
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun u hu => (diff u hu).continuousAt.continuousWithinAt)
    (fun u hu => (diff u (interior_subset hu)).hasDerivWithinAt)
  intro u hu
  have nonneg : 0 ≤ u := interior_subset hu
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

/-- Transfer a positive-term normalized bound at a rational left
endpoint and the largest u to any point of the interval. -/
private theorem normalized_lower {a g u U : ℝ} (n : ℕ) (pa : 0 ≤ a) (ag : a ≤ g)
    (g1 : g < 1) (pu : 0 ≤ u) (uU : u ≤ U) :
    2*g*normalizedSeries a U n ≤ logBound g u := by
  have pg := pa.trans ag
  calc
    _ ≤ 2*g*normalizedSeries g U n := mul_le_mul_of_nonneg_left
      (normalizedSeries_mono n pa ag g1 (pu.trans uU)) (by positivity)
    _ = _ := (lowerD_eq n pg g1 (pu.trans uU)).symm
    _ ≤ _ := lowerD_le n pg g1 (pu.trans uU)
    _ ≤ _ := logBound_anti pg g1 pu (pu.trans uU) uU

private theorem cast_lowerD (g u : ℚ) (n : ℕ) : ((lowerD g u n : ℚ) : ℝ) = lowerD (g:ℝ) (u:ℝ) n := by
  unfold lowerD; push_cast
  rfl

private theorem logBound_eq {g u : ℝ} (pg : 0 ≤ g) (g1 : g < 1) (pu : 0 ≤ u) :
    let w := 1+u/2
    logBound g u = log ((w+g)/(w-g))+g*u/(w^2-g^2) := by
  dsimp only [logBound]
  rw [log_div (by linarith : 1+u/2+g ≠ 0) (by linarith : 1+u/2-g ≠ 0)]

private theorem interval_sound {g u lam U L a b X Y Z : ℝ}
    (pu : 0 ≤ u) (uU : u ≤ U) (pl : 0 ≤ lam) (lL : lam ≤ L)
    (pa : 0 < a) (ag : a ≤ g) (gb : g ≤ b) (b1 : b < 1)
    (x0 : 0 ≤ X) (y0 : 0 ≤ Y) (z0 : 0 ≤ Z)
    (cube₁ : 2*L^2*b ≤ X^3*(1-b^2)^2) (cube₂ : 4*L*b^2 ≤ Y^3*(1-b^2)^4)
    (root : Y*U+2*U/(1-b^2) ≤ Z^2) (cmp : X+Z < lowerD a U 18) :
    CurvatureRadicalBounds g u lam := by
  have pL := pl.trans lL
  have pU := pu.trans uU
  have pg := pa.trans_le ag
  have pb := pg.trans_le gb
  have g1 := gb.trans_lt b1
  have db : 0 < 1-b^2 := by nlinarith [sq_lt_sq' (by linarith : -1 < b) b1]
  have dd : 1-b^2 ≤ 1-g^2 := sub_le_sub_left (pow_le_pow_left₀ pg.le gb 2) 1
  have dg := db.trans_le dd
  refine ⟨X,Y,(div_le_iff₀ (pow_pos dg 2)).mpr ?_,(div_le_iff₀ (pow_pos dg 4)).mpr ?_,?_⟩
  · calc
      _ ≤ 2*L^2*b := by gcongr
      _ ≤ _ := cube₁
      _ ≤ _ := by gcongr
  · calc
      _ ≤ 4*L*b^2 := by gcongr
      _ ≤ _ := cube₂
      _ ≤ _ := by gcongr
  · have sq : √(Y*u+2*u/(1-g^2)) ≤ Z := by
      apply (sqrt_le_iff ..).mpr ⟨z0,le_trans ?_ root⟩
      gcongr
    have normpos : 0 ≤ normalizedSeries a U 18 := by
      have pp : 0 < 2*a := by positivity
      apply nonneg_of_mul_nonneg_right (a := 2*a) _ pp
      rw [← lowerD_eq 18 pa.le (ag.trans_lt g1) (pu.trans uU)]
      linarith only [cmp,x0,z0]
    rw [← logBound_eq pg.le g1 pu]
    calc
      _ ≤ X+Z := add_le_add_right sq _
      _ < 2*a*normalizedSeries a U 18 := (lowerD_eq 18 pa.le (ag.trans_lt g1) (pu.trans uU)) ▸ cmp
      _ ≤ 2*g*normalizedSeries a U 18 := by gcongr
      _ ≤ _ := normalized_lower 18 pa.le ag g1 pu uU

private theorem interval_of_check (b : Bracket) {U L : ℚ} (check : checkInterval U L b = true)
    {g u lam : ℝ} (pu : 0 ≤ u) (uU : u ≤ U) (pl : 0 ≤ lam) (lL : lam ≤ L)
    (ag : b.left ≤ g) (gb : g ≤ b.right) : CurvatureRadicalBounds g u lam := by
  obtain ⟨pa,_,one,hX,hY,hZ,cX,cY,rt,cmp⟩ := of_decide_eq_true check
  apply interval_sound (X := (b.cube₁:ℝ)) (Y := (b.cube₂:ℝ)) (Z := (b.root:ℝ))
    pu uU pl lL (by exact_mod_cast pa) ag gb (by exact_mod_cast one)
    (by exact_mod_cast hX) (by exact_mod_cast hY) (by exact_mod_cast hZ)
    (by exact_mod_cast cX) (by exact_mod_cast cY) (by exact_mod_cast rt)
  rw [← cast_lowerD]; exact_mod_cast cmp

private noncomputable def phi (g q : ℝ) := g*(g+q)/(1-g^2)^2

private theorem phi_mono {a g q : ℝ} (pa : 0 ≤ a) (ag : a ≤ g) (g1 : g < 1) (pq : 0 ≤ q) :
    phi a q ≤ phi g q := by
  have pg := pa.trans ag
  have den : 0 < 1-g^2 := by nlinarith [sq_lt_sq' (by linarith : -1 < g) g1]
  have dd := sub_le_sub_left (pow_le_pow_left₀ pa ag 2) 1
  dsimp only [phi]
  gcongr

/-- On the small-g branch Jensen bounds the two cube roots by
2g³/den² and 2g²/den². Here q bounds 1/√k. -/
private theorem small_radicals {g u lam q : ℝ} (pg : 0 < g) (g1 : g < 1)
    (pq : 0 ≤ q) (pu : 0 ≤ u) (pl : 0 ≤ lam) (uq : u ≤ lam*q^2)
    (jensen : lam ≤ 2*g^4/(1-g^2)^2) (h : 2*g*phi g q < logBound g u) :
    CurvatureRadicalBounds g u lam := by
  let d := 1-g^2
  have pd : 0 < d := by dsimp [d]; nlinarith [sq_lt_sq' (by linarith : -1 < g) g1]
  change lam ≤ 2*g^4/d^2 at jensen
  let X := 2*g^3/d^2
  let Y := 2*g^2/d^2
  let Z := 2*g^2*q/d^2
  refine ⟨X,Y,?_,?_,?_⟩
  · calc
      _ ≤ 2*(2*g^4/d^2)^2*g/d^2 := by change 2*lam^2*g/d^2 ≤ _; gcongr
      _ = X^3 := by dsimp [X]; field_simp [pd.ne']
  · calc
      _ ≤ 4*(2*g^4/d^2)*g^2/d^4 := by change 4*lam*g^2/d^4 ≤ _; gcongr
      _ = Y^3 := by dsimp [Y]; field_simp [pd.ne']; ring
  · have collapse : Y*u+2*u/d = 2*u/d^2 := by dsimp [Y]; field_simp [pd.ne']; dsimp [d]; ring
    have ub := uq.trans (mul_le_mul_of_nonneg_right jensen (sq_nonneg q))
    have rad : √(Y*u+2*u/d) ≤ Z := by
      apply (sqrt_le_iff ..).mpr ⟨by dsimp [Z]; positivity,?_⟩
      rw [collapse]
      calc
        _ ≤ 2*((2*g^4/d^2)*q^2)/d^2 := by gcongr
        _ = Z^2 := by dsimp [Z]; field_simp [pd.ne']
    rw [← logBound_eq pg.le g1 pu]
    apply lt_of_le_of_lt (add_le_add_right rad X)
    calc
      X+Z = 2*g*phi g q := by dsimp only [X,Z,d,phi]; ring
      _ < _ := h

private theorem covered_bracket {g : ℝ} (top : g < 89/100) {a : ℚ} {bs : List Bracket}
    (ok : covers a bs = true) (lo : (a:ℝ) ≤ g) :
    ∃ b ∈ bs, (b.left:ℝ) ≤ g ∧ g ≤ (b.right:ℝ) := by
  induction bs generalizing a with
  | nil =>
    have eqn : a=89/100 := by simpa [covers] using ok
    rw [eqn] at lo; norm_num at lo; linarith
  | cons b bs ih =>
    obtain ⟨eqn,next⟩ := Bool.and_eq_true_iff.mp ok
    have same : a=b.left := of_decide_eq_true (by simpa using eqn)
    by_cases right : g ≤ b.right
    · exact ⟨b,List.mem_cons_self, same ▸ lo,right⟩
    · obtain ⟨c,mem,l,h⟩ := ih next (le_of_not_ge right)
      exact ⟨c,List.mem_cons_of_mem _ mem,l,h⟩

private theorem regime_endpoints : regimes.all (fun r =>
    decide (0 < r.kMin ∧ 2/5 ≤ r.cut ∧ r.cut < 1 ∧
      ((r.intervals.head?.map Bracket.left).getD 0) ≤ r.cut)) = true := by decide +kernel

/-- The checked interval table covers the full real range for every
regime, including the overlap between the small-g and tabulated ranges. -/
theorem curvatureRadicalBounds_of_regime (r : Regime) (mem : r ∈ regimes) {g u : ℝ} {k : ℕ}
    (pg : 0 < g) (top : g < 89/100) (pu : 0 ≤ u) (kmin : r.kMin ≤ k)
    (uU : u ≤ r.uMax) (lL : k*u ≤ r.lambda) (jensen : k*u ≤ 2*g^4/(1-g^2)^2) :
    CurvatureRadicalBounds g u (k*u) := by
  have check := List.all_eq_true.mp curvature_brackets r mem
  have extra := of_decide_eq_true (List.all_eq_true.mp regime_endpoints r mem)
  obtain ⟨kpos,_,cut1,overlap⟩ := extra
  cases eqn : r.intervals with
  | nil => simp [checkRegime,eqn] at check
  | cons first rest =>
    simp only [checkRegime,eqn,List.head?_cons,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨⟨h,cover⟩,all⟩ := check
    obtain ⟨_,_,_,_,pQ,qbound,_,_,at0,at4⟩ := h
    have initial : first.left ≤ r.cut := by simpa [eqn] using overlap
    let U : ℝ := r.uMax
    let q : ℝ := r.invSqrtUpper
    let c : ℝ := r.cut
    have qc : 0 ≤ q := by dsimp [q]; exact_mod_cast pQ
    have c1 : c < 1 := by dsimp [c]; exact_mod_cast cut1
    have pl : 0 ≤ (k:ℝ)*u := by positivity
    have g1 : g < 1 := by linarith
    by_cases low : g ≤ c
    · have inv : 1/(r.kMin:ℝ) ≤ q^2 := by
        have cast := (Rat.cast_le (K := ℝ)).mpr qbound
        push_cast at cast
        exact cast
      have kp : (0:ℝ) < r.kMin := by exact_mod_cast kpos
      have km : (r.kMin:ℝ) ≤ k := by exact_mod_cast kmin
      have one : 1 ≤ (k:ℝ)*q^2 := by
        have h := (div_le_iff₀ kp).mp inv
        linarith only [h,mul_le_mul_of_nonneg_right km (sq_nonneg q)]
      apply small_radicals pg g1 qc pu pl (by linarith only [mul_le_mul_of_nonneg_right one pu]) jensen
      have pU : 0 ≤ U := pu.trans uU
      by_cases left : g ≤ 2/5
      · have endpoint : phi (2/5) q < (1+U)/(1+U/2)^2 := by
          have cast := (Rat.cast_lt (K := ℝ)).mpr at0
          push_cast at cast
          exact cast
        have atZero : normalizedSeries 0 U 1=(1+U)/(1+U/2)^2 := by
          simp only [normalizedSeries,sum_range_one,Nat.cast_zero,pow_zero,
            mul_zero,zero_add,mul_one,zero_pow (by decide : 2 ≠ 0),sub_zero]
          field_simp [show 0 < 1+U/2 by positivity]
          ring
        apply lt_of_lt_of_le _ (normalized_lower 1 le_rfl pg.le g1 pu uU)
        rw [atZero]
        exact mul_lt_mul_of_pos_left ((phi_mono pg.le left (by norm_num) qc).trans_lt endpoint) (by positivity)
      · have endpoint : phi c q < lowerD (2/5:ℝ) U 10/(4/5) := by
          have cast := (Rat.cast_lt (K := ℝ)).mpr at4
          push_cast at cast
          rw [cast_lowerD] at cast
          push_cast at cast
          exact cast
        have eq4 : lowerD (2/5:ℝ) U 10/(4/5)=normalizedSeries (2/5) U 10 := by
          rw [lowerD_eq 10 (by norm_num) (by norm_num) pU]; ring
        apply lt_of_lt_of_le _ (normalized_lower 10 (by norm_num : (0:ℝ) ≤ 2/5) (le_of_not_ge left) g1 pu uU)
        rw [eq4] at endpoint
        exact mul_lt_mul_of_pos_left ((phi_mono pg.le low c1 qc).trans_lt endpoint) (by positivity)
    · have start : (first.left:ℝ) ≤ g := (show (first.left:ℝ) ≤ c by dsimp [c]; exact_mod_cast initial).trans (le_of_not_ge low)
      obtain ⟨b,hb,l,h⟩ := covered_bracket top cover start
      exact interval_of_check b (List.all_eq_true.mp all b hb) pu uU pl lL l h

end F4Support.SquareMQ
