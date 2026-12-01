import F4Proofs.Mirror.GammaBounds
import F4Proofs.Mirror.MirrorInflection

namespace F4Support.SquareMQ
open Real Set Finset

section
variable {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r) (hk : 0 < k)
  {t : ℝ} (ht : t ∈ Ioo 0 (r 0))
include R hk ht

theorem rootPowerSum_pos (q : ℕ) : 0 < rootPowerSum k q r t := by
  apply sum_pos _ (nonempty_range_iff.mpr hk.ne')
  intro i hi
  have gap : t < r i := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact ht.2
    · linarith [ht.2,R.separated 0 i h (mem_range.mp hi)]
  exact inv_pos.mpr (pow_pos (sub_pos.mpr gap) _)

/-- The two finite Hölder bounds of L1.2, expressed as cube
inequalities. Both follow from Cauchy--Schwarz for adjacent moments. -/
theorem rootPowerSum_cube_bounds :
    (rootPowerSum k 1 r t)^3 ≤ (k:ℝ)^2*rootPowerSum k 3 r t ∧
      (rootPowerSum k 2 r t)^3 ≤ k*(rootPowerSum k 3 r t)^2 := by
  let v := fun i => (r i-t)⁻¹
  let A := rootPowerSum k 1 r t
  let B := rootPowerSum k 2 r t
  let C := rootPowerSum k 3 r t
  have hv (i : ℕ) (hi : i ∈ range k) : 0 ≤ v i := by
    apply inv_nonneg.mpr
    rcases Nat.eq_zero_or_pos i with rfl | h
    · linarith [ht.2]
    · linarith [ht.2,R.separated 0 i h (mem_range.mp hi)]
  have hA := rootPowerSum_pos R hk ht 1
  have hB := rootPowerSum_pos R hk ht 2
  have first : A^2 ≤ k*B := by
    simpa [A,B,v,rootPowerSum,inv_pow] using sum_mul_sq_le_sq_mul_sq (range k) (fun _ => (1:ℝ)) v
  have second : B^2 ≤ A*C := by
    have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (range k) (r := fun i => (v i)^2)
      (f := v) (g := fun i => (v i)^3) hv (fun i hi => pow_nonneg (hv i hi) 3)
      (fun i _ => le_of_eq (by ring))
    simpa only [A,B,C,rootPowerSum,v,inv_pow,pow_one] using h
  constructor
  · apply le_of_mul_le_mul_left (a := A) _ hA
    calc
      A*(A^3) = (A^2)^2 := by ring
      _ ≤ ((k:ℝ)*B)^2 := pow_le_pow_left₀ (sq_nonneg _) first 2
      _ = (k:ℝ)^2*B^2 := mul_pow ..
      _ ≤ (k:ℝ)^2*(A*C) := mul_le_mul_of_nonneg_left second (sq_nonneg _)
      _ = _ := by dsimp only [A,C]; ring
  · apply le_of_mul_le_mul_left (a := B) _ hB
    calc
      B*(B^3) = (B^2)^2 := by ring
      _ ≤ (A*C)^2 := pow_le_pow_left₀ (sq_nonneg _) second 2
      _ = A^2*C^2 := mul_pow ..
      _ ≤ (k*B)*C^2 := mul_le_mul_of_nonneg_right first (sq_nonneg _)
      _ = _ := by dsimp only [B,C]; ring

theorem gamma_arguments_at_zero
    (zero : iteratedDeriv 3 (mirrorLogHeight m k) t = 0) : t+1 < (m:ℝ)+k+1-t := by
  have ti : t ∈ Ioo (-1) (r 0) := ⟨by linarith [ht.1],ht.2⟩
  have pb : 0 < (m:ℝ)+k+1-t := by linarith [ht.2,R.below 0 hk]
  have pa : 0 < t+1 := by linarith [ht.1]
  by_contra! opposite
  have le : gammaPowerSum 3 (t+1) ≤ gammaPowerSum 3 ((m:ℝ)+k+1-t) := by
    apply (gammaPower_summable (by decide : 2 ≤ 3) pa).tsum_le_tsum _
      (gammaPower_summable (by decide : 2 ≤ 3) pb)
    intro n
    gcongr
  rw [mirrorLogHeight_third R hk ti] at zero
  linarith [rootPowerSum_pos R hk ht 3]

/-- At a positive zero, brackets for the two cube roots and the sum
of Gamma squares suffice to prove the margin in the degree coordinate. -/
private theorem margin_of_gamma_bounds
    (zero : iteratedDeriv 3 (mirrorLogHeight m k) t = 0) (X Y : ℝ)
    (brackets : let a := t+1; let b := (m:ℝ)+k+1-t
      let D := (((a-1/2)⁻¹)^2-((b-1/2)⁻¹)^2)/2
      (k:ℝ)^2*D ≤ X^3 ∧ k*D^2 ≤ Y^3 ∧
      X+√(Y+(a-1/2)⁻¹+(b-1/2)⁻¹) < log (b/a)+(a⁻¹-b⁻¹)/2) :
    0 < inflectionMargin m k t := by
  let a := t+1
  let b := (m:ℝ)+k+1-t
  let D := (((a-1/2)⁻¹)^2-((b-1/2)⁻¹)^2)/2
  have ti : t ∈ Ioo (-1) (r 0) := ⟨by linarith [ht.1],ht.2⟩
  have ha : 1/2 < a := by dsimp [a]; linarith [ht.1]
  have ab : a < b := gamma_arguments_at_zero R hk ht zero
  rw [mirrorLogHeight_third R hk ti] at zero
  have d : rootPowerSum k 3 r t ≤ D := by
    have up := (gammaPowerSum_three_difference_bounds ha ab.le).2
    change 2*(gammaPowerSum 3 a-gammaPowerSum 3 b-rootPowerSum k 3 r t)=0 at zero
    change gammaPowerSum 3 a-gammaPowerSum 3 b ≤ D at up
    linarith only [up,zero]
  obtain ⟨hX,hY,main⟩ := brackets
  obtain ⟨first,second⟩ := rootPowerSum_cube_bounds R hk ht
  have odd := (by decide : Odd 3)
  have A := odd.pow_le_pow.mp (first.trans ((mul_le_mul_of_nonneg_left d (sq_nonneg _)).trans hX))
  have B := odd.pow_le_pow.mp (second.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (rootPowerSum_pos R hk ht 3).le d 2) (Nat.cast_nonneg k)).trans hY))
  have sq := sqrt_le_sqrt (add_le_add (add_le_add B (gammaPowerSum_two_midpoint ha))
    (gammaPowerSum_two_midpoint (ha.trans ab)))
  have low := logGammaSlope_difference_lower (by linarith : 0 < a) ab.le
  unfold inflectionMargin
  rw [mirrorLogHeight_deriv R hk ti,mirrorLogHeight_second R hk ti,sub_pos]
  change √(-(-rootPowerSum k 2 r t-gammaPowerSum 2 a-gammaPowerSum 2 b)) <
    logGammaSlope b-logGammaSlope a-rootPowerSum k 1 r t
  rw [show -(-rootPowerSum k 2 r t-gammaPowerSum 2 a-gammaPowerSum 2 b)=
    rootPowerSum k 2 r t+gammaPowerSum 2 a+gammaPowerSum 2 b by ring]
  change X+√(Y+(a-1/2)⁻¹+(b-1/2)⁻¹) < log (b/a)+(a⁻¹-b⁻¹)/2 at main
  linarith only [sq,main,low,A]

/-- Cube inequalities for (5.1). X and Y bound its two cube roots.
The final square root can in turn be bounded by a rational certificate. -/
def CurvatureRadicalBounds (g u lam : ℝ) : Prop :=
  let w := 1+u/2
  let den := 1-g^2
  ∃ X Y : ℝ, 2*lam^2*g/den^2 ≤ X^3 ∧ 4*lam*g^2/den^4 ≤ Y^3 ∧
    X+√(Y*u+2*u/den) < log ((w+g)/(w-g)) + g*u/(w^2-g^2)

omit R hk ht in
private theorem reciprocal_square_difference {a b u w g : ℝ} (pa : 0 < a) (pb : 0 < b)
    (pu : 0 < u) (au : a*u=w-g) (bu : b*u=w+g) :
    ((a⁻¹)^2-(b⁻¹)^2)/2 = 2*w*g*u^2/(w^2-g^2)^2 := by
  have inv {z d : ℝ} (pz : 0 < z) (eqn : z*u=d) : z⁻¹=u/d := by
    rw [← eqn]; field_simp [pz.ne',pu.ne']
  have hm : 0 < w-g := au ▸ mul_pos pa pu
  have hp : 0 < w+g := bu ▸ mul_pos pb pu
  rw [inv pa au,inv pb bu,show w^2-g^2=(w-g)*(w+g) by ring]
  field_simp [hm.ne',hp.ne']
  ring

/-- The normalized upper and lower estimates for A₃ = D₃ at the zero. -/
theorem curvature_zero_cube_sum
    (zero : iteratedDeriv 3 (mirrorLogHeight m k) t = 0) :
    let u := 2/((m:ℝ)+k+1)
    let g := (((m:ℝ)+k)/2-t)*u
    let w := 1+u/2
    0 < g ∧ g < 1 ∧ 2*w*g*u^2/(w^2-g^2)^2 ≤ rootPowerSum k 3 r t ∧
      rootPowerSum k 3 r t ≤ 2*g*u^2/(1-g^2)^2 := by
  let u := 2/((m:ℝ)+k+1)
  let s := ((m:ℝ)+k)/2-t
  let g := s*u
  let w := 1+u/2
  let a := t+1
  let b := (m:ℝ)+k+1-t
  have pu : 0 < u := by dsimp [u]; positivity
  have ab : a < b := gamma_arguments_at_zero R hk ht zero
  have pa : 1/2 < a := by dsimp [a]; linarith [ht.1]
  have unit : ((m:ℝ)+k+1)*u=2 := by dsimp [u]; field_simp
  have au : a*u=w-g := by dsimp only [a,g,s,w]; linarith only [unit]
  have bu : b*u=w+g := by dsimp only [b,g,s,w]; linarith only [unit]
  have am : (a-1/2)*u=1-g := by dsimp only [w] at au; linarith only [au]
  have bm : (b-1/2)*u=1+g := by dsimp only [w] at bu; linarith only [bu]
  have bounds := gammaPowerSum_three_difference_bounds pa ab.le
  rw [mirrorLogHeight_third R hk ⟨by linarith [ht.1],ht.2⟩] at zero
  change 2*(gammaPowerSum 3 a-gammaPowerSum 3 b-rootPowerSum k 3 r t)=0 at zero
  rw [show gammaPowerSum 3 a-gammaPowerSum 3 b = rootPowerSum k 3 r t by linarith only [zero],
    reciprocal_square_difference (by linarith) (by linarith) pu au bu,
    reciprocal_square_difference (sub_pos.mpr pa) (sub_pos.mpr (pa.trans ab)) pu am bm] at bounds
  have posg : 0 < g := by dsimp [g,s]; apply mul_pos _ pu; dsimp [a,b] at ab; linarith
  have lt : g < 1 := by linarith [mul_pos (sub_pos.mpr pa) pu,am]
  exact ⟨posg,lt,bounds.1,by simpa only [mul_one,one_pow] using bounds.2⟩

/-- The normalized numerical inequality of L1.2 implies the required
margin for the actual interpolant at a positive zero of G'''. -/
theorem inflectionMargin_of_radical_bounds
    (zero : iteratedDeriv 3 (mirrorLogHeight m k) t = 0)
    (bounds : let u := 2/((m:ℝ)+k+1)
      CurvatureRadicalBounds ((((m:ℝ)+k)/2-t)*u) u (k*u)) : 0 < inflectionMargin m k t := by
  let u := 2/((m:ℝ)+k+1)
  let g := (((m:ℝ)+k)/2-t)*u
  let w := 1+u/2
  let a := t+1
  let b := (m:ℝ)+k+1-t
  have pu : 0 < u := by dsimp [u]; positivity
  have ab : a < b := gamma_arguments_at_zero R hk ht zero
  have pa : 1/2 < a := by dsimp [a]; linarith [ht.1]
  have unit : ((m:ℝ)+k+1)*u=2 := by dsimp [u]; field_simp
  have au : a*u=w-g := by dsimp only [a,g,w]; linarith only [unit]
  have bu : b*u=w+g := by dsimp only [b,g,w]; linarith only [unit]
  have am : (a-1/2)*u=1-g := by dsimp only [w] at au; linarith only [au]
  have bm : (b-1/2)*u=1+g := by dsimp only [w] at bu; linarith only [bu]
  have a0 : 0 < a := by linarith
  have b0 := a0.trans ab
  have am0 : 0 < a-1/2 := sub_pos.mpr pa
  have bm0 : 0 < b-1/2 := sub_pos.mpr (pa.trans ab)
  have recip {z d : ℝ} (pz : 0 < z) (eqn : z*u=d) : z⁻¹=u/d := by
    rw [← eqn]
    field_simp [pz.ne',pu.ne']
  have pm : 0 < 1-g := am ▸ mul_pos am0 pu
  have pp : 0 < 1+g := bm ▸ mul_pos bm0 pu
  have wm : 0 < w-g := au ▸ mul_pos a0 pu
  have wp : 0 < w+g := bu ▸ mul_pos b0 pu
  have denom : 1-g^2 = (1-g)*(1+g) := by ring
  have d : (((a-1/2)⁻¹)^2-((b-1/2)⁻¹)^2)/2 = 2*g*u^2/(1-g^2)^2 := by
    simpa only [mul_one,one_pow] using reciprocal_square_difference am0 bm0 pu am bm
  have squares : (a-1/2)⁻¹+(b-1/2)⁻¹ = 2*u/(1-g^2) := by
    rw [recip am0 am,recip bm0 bm,denom]
    field_simp [pm.ne',pp.ne']
    ring
  have logs : log (b/a)+(a⁻¹-b⁻¹)/2 = log ((w+g)/(w-g)) + g*u/(w^2-g^2) := by
    have ratio : b/a=(w+g)/(w-g) := by rw [← au,← bu]; field_simp [pu.ne',a0.ne']
    rw [ratio,recip a0 au,recip b0 bu,show w^2-g^2=(w-g)*(w+g) by ring]
    congr 1
    field_simp [wm.ne',wp.ne']
    ring
  obtain ⟨X,Y,first,second,last⟩ := bounds
  apply margin_of_gamma_bounds R hk ht zero X (Y*u)
  change (k:ℝ)^2*_ ≤ X^3 ∧ (k:ℝ)*_ ≤ (Y*u)^3 ∧
    X+√(Y*u+(a-1/2)⁻¹+(b-1/2)⁻¹) < log (b/a)+(a⁻¹-b⁻¹)/2
  rw [d,add_assoc (Y*u),squares,logs]
  refine ⟨?_,?_,last⟩
  · calc
      _ = 2*(k*u)^2*g/(1-g^2)^2 := by ring
      _ ≤ _ := first
  · have positive : 0 < 1-g^2 := denom ▸ mul_pos pm pp
    calc
      _ = 4*(k*u)*g^2/(1-g^2)^4*u^3 := by field_simp [positive.ne']; ring
      _ ≤ Y^3*u^3 := mul_le_mul_of_nonneg_right second (pow_nonneg pu.le 3)
      _ = _ := (mul_pow ..).symm

end
end F4Support.SquareMQ
