import F4Proofs.Ranks.IncreasingKeep
import F4Proofs.Hilbert.HighOrderSpan

namespace F4Support.SquareMQ
open Set

/-- On the decreasing side the chord to the last positive coefficient
bounds the discrete peak height, with a factor linear in the cutoff gap. -/
theorem peak_height_chord {m j K : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1<m) (ord : j+1+K=m) (hk : 0<K) {v : ℕ}
    (after : cutoff J j+1 ≤ v) (before : v < cutoff J (j+1)) :
    ((cutoff J (j+1):ℝ)-v)*prefixHeight J (j+1) (cutoff J j) ≤
      ((cutoff J (j+1):ℝ)-cutoff J j)*prefixHeight J (j+1) v := by
  let N := cutoff J j
  let D := cutoff J (j+1)
  let i : Fin m := ⟨j,by omega⟩
  let l : Fin m := ⟨j+1,hj⟩
  let B := smoothHeight m K
  obtain ⟨r,R⟩ := mirrorRoots_exist m K
  obtain ⟨p,P⟩ := smoothHeight_peak R hk
  have root := (firstRoot_cutoff R hJ l ord).1
  change (D:ℝ)<r 0 at root
  have nv : (N:ℝ)+1 ≤ v := by exact_mod_cast after
  have vd : (v:ℝ)<D := by exact_mod_cast before
  have room : cutoff J j+1 ≤ cutoff J (j+1) := by omega
  have near := (smoothPeak_location R hJ i hj ord room P).2
  change p < (N:ℝ)+1 at near
  let b : ℝ := max N p
  have bv : b < v := max_lt (by linarith) (near.trans_le nv)
  have pb : p ≤ b := le_max_right ..
  have nb : (N:ℝ) ≤ b := le_max_left ..
  have high : B N ≤ B b := by
    rcases le_total p (N:ℝ) with le | le
    · simp [b,max_eq_left le]
    · rw [show b=p by exact max_eq_right le]
      exact P.rising.monotoneOn ⟨by linarith [Nat.cast_nonneg (α := ℝ) N],le⟩ ⟨P.interior.1.le,le_rfl⟩ le
  have conc : StrictConcaveOn ℝ (Icc p (D:ℝ)) B := by
    apply strictConcaveOn_of_deriv2_neg' (convex_Icc _ _) (smoothHeight_contDiff m K (n := 2)).continuous.continuousOn
    intro x hx
    change deriv (deriv B) x < 0
    simpa only [show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero] using
      smoothHeight_right_curvature R hk (by linarith [Nat.cast_nonneg (α := ℝ) N]) P hx.1 (hx.2.trans_lt root)
  have slope := conc.concaveOn.slope_anti_adjacent (x := b) (y := (v:ℝ)) (z := (D:ℝ))
    ⟨pb,bv.le.trans vd.le⟩ ⟨by linarith,le_rfl⟩ bv vd
  change (B D-B v)/((D:ℝ)-v) ≤ (B v-B b)/((v:ℝ)-b) at slope
  have pos (d : ℕ) (hd : d ≤ D) : 0 < B d := smoothHeight_pos R hk
    (by linarith [Nat.cast_nonneg (α := ℝ) d]) ((Nat.cast_le.mpr hd).trans_lt root)
  have agree (d : ℕ) (hd : d ≤ D) : B d = prefixHeight J (j+1) d :=
    smoothHeight_prefix hJ ord ((prefix_nonempty_iff_le_cutoff hJ l d).2 hd)
  change ((D:ℝ)-v)*prefixHeight J (j+1) N ≤ ((D:ℝ)-N)*prefixHeight J (j+1) v
  rw [←agree N (by dsimp [N,D]; omega),←agree v before.le]
  linarith only [(div_le_div_iff₀ (sub_pos.mpr vd) (sub_pos.mpr bv)).mp slope,
    mul_nonneg (pos D le_rfl).le (sub_nonneg.mpr bv.le),
    mul_le_mul_of_nonneg_left high (sub_nonneg.mpr vd.le),mul_le_mul_of_nonneg_right nb (pos v before.le).le]

private theorem small_order_room {m j K : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1<m) (ord : j+1+K=m) (hm : 5000 ≤ m) (small : 900*K ≤ m+2700) :
    cutoff J j+1 ≤ cutoff J (j+1) := by
  have gd := cutoff_growth_bound hJ (⟨j,by omega⟩ : Fin m) (K := K+1) (by change j+(K+1)=m; omega)
  change 2*m < 5*cutoff J j+10*(K+1)+13 at gd
  exact cutoff_gap_of_twice_order hJ hj ord (by omega)

/-- Lower ratio iterates at consecutive scaled degrees. Each step rounds
down to five decimal places and is checked independently of the generator. -/
private def localPath (n : ℕ) (b v cap : ℚ) : List ℚ :=
  match n with
  | 0 => []
  | n+1 =>
    let w := (⌊100000*(1/v+(1-1/v-b)/cap)⌋:ℚ)/100000
    w :: localPath n b w (cap+1/5000)

private def trialCap : ℚ := 100/217+2/5000

private theorem small_local_record :
    ∃ w ws, checkLocalGrowth 1 (9/5000) (1/5000) trialCap (117/100) (w::ws) = true ∧
      2000 < ws.prod := by
  refine ⟨(localPath 85 (9/5000) (117/100) trialCap).head!, (localPath 85 (9/5000) (117/100) trialCap).tail,?_⟩
  decide +kernel

private theorem small_budget_crossing {m j K Y : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1<m) (ord : j+1+K=m) (hm : 5000 ≤ m) (small : 2000*K ≤ m+2000)
    (room : cutoff J j+1 ≤ cutoff J (j+1))
    (capY : (Y:ℝ) ≤ prefixHeight J (j+1) (cutoff J j))
    (budget : prefixHeight J (j+1) (cutoff J j) ≤ ((m:ℝ)/10)*Y) :
    ∃ q, 2 ≤ q ∧ q ≤ cutoff J j ∧ prefixHeight J (j+1) (q-1) < Y ∧
      (Y:ℝ) ≤ prefixHeight J (j+1) q ∧ prefixRatio J (j+1) (q-2) ≤ 117/100 := by
  let T : ℝ := (25*(2*(m:ℝ)-52*K-50))/104
  let h := 100 + m/1000
  have mR : (5000:ℝ) ≤ m := by exact_mod_cast hm
  have kR : 2000*(K:ℝ) ≤ m+2000 := by exact_mod_cast small
  have lo : (m:ℝ)-999 ≤ 1000*((m/1000:ℕ):ℝ) := by
    have bound : m ≤ 1000*(m/1000)+999 := by omega
    have b : (m:ℝ) ≤ 1000*((m/1000:ℕ):ℝ)+999 := by exact_mod_cast bound
    linarith
  have hi : 1000*((m/1000:ℕ):ℝ) ≤ m := by exact_mod_cast (by omega : 1000*(m/1000) ≤ m)
  have gain : (m:ℝ)/10 < (27/25:ℝ)^h := by
    have lin := one_add_mul_sub_le_pow (a := (27/25:ℝ)) (by norm_num) (m/1000)
    have floor : (2000:ℝ) < (27/25:ℝ)^100 := by norm_num
    dsimp [h]; rw [pow_add]
    have mult := mul_le_mul_of_nonneg_left lin (by norm_num : (0:ℝ)≤2000)
    have pp := mul_lt_mul_of_pos_right floor (pow_pos (by norm_num : (0:ℝ)<27/25) (m/1000))
    linarith only [mult,pp,lo]
  have hR : (h:ℝ)=100+((m/1000:ℕ):ℝ) := by simp [h]
  obtain ⟨q,q2,qn,prev,hit,loc⟩ := crossing_of_growth_budget hJ hj ord room capY
    (by norm_num : (1:ℝ)<27/25) (by linarith : (27/25:ℝ) ≤ m-K) (T := T)
    (by dsimp [T]; linarith) budget (by positivity) gain (by dsimp [T]; linarith only [mR,kR,hi,hR])
  refine ⟨q,q2,qn,prev,hit,?_⟩
  let d := q-2
  have eqd : d+2=q := by dsimp [d]; omega
  have dr : (d:ℝ)+2=q := by exact_mod_cast eqd
  by_cases far : (m:ℝ) ≤ (217/100)*d
  · apply (prefixRatio_forward_ceiling hJ hj ord room (by omega : d ≤ cutoff J j)).trans
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [far,Nat.cast_nonneg (α := ℝ) K]
  have limit : m ≤ 20000 := by
    by_contra! big
    have b : (20000:ℝ) ≤ m := by exact_mod_cast big.le
    dsimp [T] at loc
    push Not at far
    linarith only [far,dr,loc,hi,hR,kR,b]
  obtain ⟨w,ws,ok,mult⟩ := small_local_record
  rw [show (117/100:ℝ) = ((117/100:ℚ):ℝ) by norm_num]
  apply (prefixRatio_lt_of_local_growth hJ hj ord room (a := 1) (b := 9/5000) (ε := 1/5000)
    (cap := trialCap) (d := d) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) K])
    (by push_cast; linarith only [mR,kR]) (by push_cast; linarith only [mR])
    (by omega) (by norm_num) (by dsimp [trialCap]; push_cast; push Not at far; linarith only [far,mR]) ok ?_).le
  rw [eqd]
  have mlim : (m:ℝ) ≤ 20000 := by exact_mod_cast limit
  have eb : (m:ℝ)/10 < (ws.prod:ℝ) := by
    have : (2000:ℝ) < (ws.prod:ℝ) := by exact_mod_cast mult
    linarith
  exact (budget.trans (mul_le_mul_of_nonneg_left hit (by positivity))).trans_lt
    (mul_lt_mul_of_pos_right eb (prefixHeight_pos hJ hj (by omega)))

private theorem middle_local_record :
    ∃ w ws, checkLocalGrowth 1 (303/100000) (1/5000) trialCap (117/100) (w::ws) = true ∧
      54 < ws.prod := by
  refine ⟨(localPath 45 (303/100000) (117/100) trialCap).head!,
    (localPath 45 (303/100000) (117/100) trialCap).tail,?_⟩
  decide +kernel

private theorem middle_budget_crossing {m j K Y : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hj : j+1<m) (ord : j+1+K=m) (hm : 5000 ≤ m) (small : 900*K ≤ m+900)
    (room : cutoff J j+1 ≤ cutoff J (j+1)) (capY : (Y:ℝ) ≤ prefixHeight J (j+1) (cutoff J j))
    (budget : prefixHeight J (j+1) (cutoff J j) ≤ 54*Y) :
    ∃ q, 2 ≤ q ∧ q ≤ cutoff J j ∧ prefixHeight J (j+1) (q-1) < Y ∧
      (Y:ℝ) ≤ prefixHeight J (j+1) q ∧ prefixRatio J (j+1) (q-2) ≤ 117/100 := by
  have mR : (5000:ℝ) ≤ m := by exact_mod_cast hm
  have kR : 900*(K:ℝ) ≤ m+900 := by exact_mod_cast small
  obtain ⟨q,q2,qn,prev,hit,_⟩ := crossing_of_growth_budget hJ hj ord room capY
    (by norm_num : (1:ℝ)<11/10) (by linarith) (T := (2/5:ℝ)*m) (by linarith)
    budget (by norm_num) (by norm_num : (54:ℝ)<(11/10)^50) (by push_cast; linarith)
  refine ⟨q,q2,qn,prev,hit,?_⟩
  let d := q-2
  by_cases far : (m:ℝ) ≤ (217/100)*d
  · apply (prefixRatio_forward_ceiling hJ hj ord room (by omega : d ≤ cutoff J j)).trans
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [far,Nat.cast_nonneg (α := ℝ) K]
  obtain ⟨w,ws,ok,mult⟩ := middle_local_record
  rw [show (117/100:ℝ)=((117/100:ℚ):ℝ) by norm_num]
  apply (prefixRatio_lt_of_local_growth hJ hj ord room (a := 1) (b := 303/100000) (ε := 1/5000)
    (cap := trialCap) (d := d) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) K])
    (by push_cast; linarith only [mR,kR]) (by push_cast; linarith) (by dsimp [d]; omega) (by norm_num)
    (by dsimp [trialCap]; push_cast; push Not at far; linarith only [far,mR]) ok ?_).le
  rw [show d+2=q by dsimp [d]; omega]
  exact (budget.trans (mul_le_mul_of_nonneg_left hit (by norm_num))).trans_lt
    (mul_lt_mul_of_pos_right (by exact_mod_cast mult) (prefixHeight_pos hJ hj (by omega)))

/-- M4a and the start of M4b, on both sides of the integer peak. -/
theorem configTwoCertificate_small_order {n k y z a b : ℕ} {J : Set (Mono (n+1))}
    (hJ : SquareStaircase J) (i : Fin (n+1)) (hk : 0 < k) (order : i.val+1+k=n+1)
    (large : 5000 ≤ n+1) (small : 900*k ≤ n+1)
    (span : cutoff J i.val+2 ≤ cutoff J (i.val+1)) {r : ℕ → ℝ}
    (R : MirrorRootSystem (n+1) k r) {p : ℝ} (P : HeightPeak (smoothHeight (n+1) k) (r 0) p)
    (hy : cutoff J i.val < y) (zy : z=y+1) (az : a=z+1) (cap : a ≤ cutoff J (i.val+1))
    (one : thresholdAt J i z=thresholdAt J i y+2) (two : thresholdAt J i a=thresholdAt J i z+3)
    (hb : 0<b) (by' : b ≤ y-cutoff J i.val)
    (trig : mirrorTrigger (thresholdAt J i) (mirrorRowError J i (mirrorDisplacement R hk P)) y a b)
    (gap : (1:ℝ)/2 < mirrorRowError J i (mirrorDisplacement R hk P) y -
      mirrorRowError J i (mirrorDisplacement R hk P) z) : ConfigTwoCertificate J i y z := by
  let m := n+1
  let K := k+1
  let j := i.val-1
  let N := cutoff J j
  let D := cutoff J i.val
  let v := mirrorIndex J i y
  have hi : i.val+1 < m := by dsimp [m]; omega
  have hm : 5000 ≤ m := large
  have sk : 900*k ≤ m := small
  obtain ⟨deep,fpos⟩ := t10_prefix_indices hJ hi span
  have ji : j+1=i.val := by dsimp [j]; omega
  have ord : j+1+K=m := by dsimp [j,K,m]; omega
  by_cases inc : v+2 ≤ N
  · exact configTwoCertificate_inc_large hJ i hk order large (by omega) span R P hy zy az cap one two inc gap
  have bound (t : ℕ) : mirrorIndex J i t ≤ t := Nat.find_min' _ le_rfl
  have vi : 2 ≤ v := by
    dsimp [v]; unfold thresholdAt at one two; have := bound y; have := bound z; have := bound a; omega
  have dv : v+2 ≤ D := configTwo_index_drop hJ i hi hy zy az cap one two hb by' trig
  have samples := actual_mirror_samples hJ i hi order span R hk P (mirrorDisplacement_strictConvex hJ i hk order span R P)
  have pz := samples.pos z (by omega) (by omega)
  have half : (1:ℝ)/2 ≤ mirrorRowError J i (mirrorDisplacement R hk P) y := by linarith
  have low := configTwo_keep_cell hJ i hk order span R P hy zy az cap one two hb by' vi
    (t := 1) le_rfl trig gap (samples.rounded y hy (by omega))
  have grp : min 3 (D-v)=2 ∨ min 3 (D-v)=3 := by omega
  have keep : (16/13:ℝ) < (keepAt J i y:ℝ)/keepAt J i z := by
    change (1*(((min 3 (D-v):ℕ):ℝ)-1/2+1)-1^2/2) /
      ((1-1/2)*(((min 3 (D-v):ℕ):ℝ)-1/2+2)-(1-1/2)^2/2) < _ at low
    rcases grp with h | h <;> rw [h] at low <;> norm_num at low <;> linarith only [low]
  have room := small_order_room hJ (by omega : j+1<m) ord hm (by omega)
  have mR : (5000:ℝ) ≤ m := by exact_mod_cast hm
  have kR : 900*(k:ℝ) ≤ m := by exact_mod_cast sk
  have KR : (K:ℝ)=(k:ℝ)+1 := by simp [K]
  have Nloc := cutoff_after_barrier hJ (by omega : j+1<m) ord room (T := (45/100:ℝ)*m)
    (by norm_num : (1:ℝ)<11/10) (by linarith) (by linarith only [kR,KR,mR])
  change (45/100:ℝ)*m < (N:ℝ)+1 at Nloc
  have Dmax : 2*(D:ℝ) ≤ m := by exact_mod_cast cutoff_double_le hJ i
  have nv : N ≤ v+1 := by omega
  have nvr : (N:ℝ) ≤ (v:ℝ)+1 := by exact_mod_cast nv
  have localR : prefixRatio J (i.val+1) (v-1) ≤ 4 := by
    apply (prefixRatio_forward_ceiling hJ hi order (by omega) (by change v-1 ≤ D; omega)).trans
    apply (div_le_iff₀ (by positivity)).mpr
    rw [Nat.cast_sub (by omega : 1 ≤ v),Nat.cast_one]
    change (m:ℝ)-k-((v:ℝ)-1) ≤ 4*((v:ℝ)-1+1)
    linarith only [nvr,Nloc,mR,Nat.cast_nonneg (α := ℝ) k]
  have pos : 0 < prefixHeight J i.val v := prefixHeight_pos hJ i.isLt (by change v ≤ D; omega)
  let factor : ℝ := if 2000*k ≤ m then (m:ℝ)/30 else 18
  have four : 4 ≤ factor := by dsimp [factor]; split <;> linarith only [mR]
  have size : (D:ℝ)-N ≤ 2*factor := by
    dsimp [factor]; split
    · rename_i smallK
      have k0 : 2000*(k:ℝ) ≤ m := by exact_mod_cast smallK
      have near := cutoff_after_barrier hJ (by omega : j+1<m) ord room (T := (47/100:ℝ)*m)
        (by norm_num : (1:ℝ)<53/50) (by linarith) (by linarith only [k0,KR,mR])
      change (47/100:ℝ)*m < (N:ℝ)+1 at near
      linarith only [near,Dmax,mR]
    · have g := middle_order_gap hJ (by omega : j+1<m) ord hm (by dsimp [K]; omega) (by dsimp [K]; omega)
      rw [ji] at g
      have lim : (D:ℝ) ≤ N+35 := by exact_mod_cast g
      linarith
  have peak : prefixHeight J i.val N ≤ factor*prefixHeight J i.val v := by
    rcases lt_trichotomy v N with lt | eq | gt
    · have next : v+1=N := by omega
      have raw := prefixRatio_forward_ceiling hJ (by omega : j+1<m) ord room lt.le
      rw [ji] at raw
      have ceil : prefixRatio J i.val v ≤ 4 := raw.trans ((div_le_iff₀ (by positivity)).mpr
        (by linarith only [nvr,Nloc,mR,Nat.cast_nonneg (α := ℝ) K]))
      change prefixHeight J i.val (v+1)/prefixHeight J i.val v ≤ 4 at ceil
      rw [next] at ceil
      exact ((div_le_iff₀ pos).mp ceil).trans (mul_le_mul_of_nonneg_right four pos.le)
    · rw [eq] at pos ⊢
      exact le_mul_of_one_le_left pos.le (by linarith only [four])
    · have before : v < cutoff J (j+1) := by rw [ji]; change v < D; omega
      have chord := peak_height_chord hJ (by omega : j+1<m) ord (by dsimp [K]; omega) gt before
      rw [ji] at chord
      change ((D:ℝ)-v)*prefixHeight J i.val N ≤ ((D:ℝ)-N)*prefixHeight J i.val v at chord
      have far : (v:ℝ)+2 ≤ D := by exact_mod_cast dv
      have nb : 0 ≤ prefixHeight J i.val N := Nat.cast_nonneg _
      have twice := (mul_le_mul_of_nonneg_right (by linarith only [far] : (2:ℝ) ≤ D-v) nb).trans
        (chord.trans (mul_le_mul_of_nonneg_right size pos.le))
      linarith only [twice]
  have root4 : √(4:ℝ)=2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have budget := configTwo_height_budget hJ i hk order span R P hy (by omega) (by omega : 0<v)
    (by linarith only [four] : 0≤3*factor) (by norm_num : (0:ℝ)≤1/2) half (by norm_num : (1:ℝ)<4)
    (show factor*(4-1) ≤ (3*factor)*(4^(1/2:ℝ)-1) by rw [←Real.sqrt_eq_rpow,root4]; linarith) localR peak
  have cover := keepAt_le_discrete_peak hJ i (by omega) (by omega : 0<v)
  have crossing : ∃ q, 2 ≤ q ∧ q ≤ N ∧ prefixHeight J (j+1) (q-1) < keepAt J i y ∧
      (keepAt J i y:ℝ) ≤ prefixHeight J (j+1) q ∧ prefixRatio J (j+1) (q-2) ≤ 117/100 := by
    by_cases early : 2000*k ≤ m
    · apply small_budget_crossing hJ (by omega) ord hm (by dsimp [K]; omega) room (ji ▸ cover)
      rw [ji]
      dsimp [factor] at budget; rw [if_pos early] at budget
      linarith only [budget]
    · apply middle_budget_crossing hJ (by omega) ord hm (by dsimp [K]; omega) room (ji ▸ cover)
      rw [ji]
      dsimp [factor] at budget; rw [if_neg early] at budget
      linarith only [budget]
  obtain ⟨q,q2,qn,prev,hit,uq⟩ := crossing
  rw [ji] at prev hit uq
  let l := i.val-3
  let d := cutoff J l
  have o4 : l+1+(k+3)=m := by dsimp [l,m]; omega
  have hl : l+1<m := by dsimp [l]; omega
  have r4 := small_order_room hJ hl o4 hm (by omega)
  have kr4 : ((k+3:ℕ):ℝ) = (k:ℝ)+3 := by push_cast; rfl
  have dloc : 91/200*(m:ℝ) < (d:ℝ)+1 := cutoff_after_barrier hJ hl o4 r4 (T := (91/200:ℝ)*m)
    (by norm_num : (1:ℝ)<109/100) (by linarith only [kR,mR,kr4]) (by linarith only [kR,mR,kr4])
  change (91/200:ℝ)*m < (d:ℝ)+1 at dloc
  have dn : d ≤ N := (prefix_nonempty_iff_le_cutoff hJ (⟨j,by omega⟩ : Fin m) d).1
    (prefix_nonempty_up_level (by dsimp [l,j]; omega : l ≤ j)
      ((prefix_nonempty_iff_le_cutoff hJ (⟨l,by omega⟩ : Fin m) d).2 le_rfl))
  have fourth : prefixRatio J i.val (d-1) ≤ 6/5 := by
    have raw := prefixRatio_forward_ceiling hJ (by omega : j+1<m) ord room (by omega : d-1 ≤ N)
    rw [ji] at raw
    apply raw.trans
    apply (div_le_iff₀ (by positivity)).mpr
    rw [Nat.cast_sub fpos,Nat.cast_one]
    linarith only [dloc,mR,Nat.cast_nonneg (α := ℝ) K]
  left
  refine ⟨q,q2,qn,prev,hit,fun c hc => ?_⟩
  exact ((t10_discrete_ceiling hJ hi span q2 qn hc uq fourth).trans
    ((by norm_num : (117/100:ℝ)+max ((1+1/(117/100))*(117/100-1)^2) (2*(1-1/(6/5))^2)<16/13).trans keep)).le

end F4Support.SquareMQ
