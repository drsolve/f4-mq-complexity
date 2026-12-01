import F4Proofs.Mirror.MirrorInterpolation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial

namespace F4Support.SquareMQ
open Polynomial Finset

private theorem factor_eval_succ (m k : ℕ) (t : ℝ) :
    (krawtchoukFactor m (k+1)).eval t =
      ((m:ℝ)+k+1-t)*(krawtchoukFactor m k).eval t - t*(krawtchoukFactor m k).eval (t-1) := by
  simp [krawtchoukFactor,eval_comp]

/-- The three-term recurrence of C2 at every real argument. The two
instances at `t` and `t-1` propagate the identity to the next order. -/
theorem krawtchoukFactor_recurrence (m k : ℕ) (t : ℝ) :
    ((m:ℝ)+k-t)*(krawtchoukFactor m k).eval (t+1) +
      t*(krawtchoukFactor m k).eval (t-1) = ((m:ℝ)-k)*(krawtchoukFactor m k).eval t := by
  induction k generalizing t with
  | zero => simp [krawtchoukFactor]
  | succ k ih =>
    simp only [factor_eval_succ, Nat.cast_succ, add_sub_cancel_right]
    have back := ih (t-1)
    rw [sub_add_cancel] at back
    linear_combination ((m:ℝ)+k+1-t) * ih t - t * back

/-- Reflection in the midpoint of the real degree interval. -/
theorem krawtchoukFactor_reflection (m k : ℕ) (t : ℝ) :
    (krawtchoukFactor m k).eval ((m:ℝ)+k-t) = (-1:ℝ)^k*(krawtchoukFactor m k).eval t := by
  induction k generalizing t with
  | zero => simp [krawtchoukFactor]
  | succ k ih =>
    rw [Nat.cast_succ, factor_eval_succ, factor_eval_succ, pow_succ,
      show (m:ℝ)+(k+1)-t = (m:ℝ)+k-(t-1) by ring,
      show (m:ℝ)+k-(t-1)-1 = (m:ℝ)+k-t by ring, ih (t-1), ih t]
    ring

/-- Real form of (2.1), including the roots and the zeros of reciprocal Gamma. -/
theorem smoothHeight_recurrence (m k : ℕ) (t : ℝ) :
    (t+1)*smoothHeight m k (t+1) + ((m:ℝ)+k+1-t)*smoothHeight m k (t-1) =
      ((m:ℝ)-k)*smoothHeight m k t := by
  have eqn := krawtchoukFactor_recurrence m k t
  unfold smoothHeight
  generalize (m:ℝ)+k = N at eqn ⊢
  rw [show N+1-(t+1)=N-t by ring, show t-1+1=t by ring,
    show N+1-(t-1)=N+1-t+1 by ring, inv_gamma_step (N-t), inv_gamma_step t]
  rw [show N-t+1=N+1-t by ring, inv_gamma_step (N+1-t), inv_gamma_step (t+1)]
  linear_combination m.factorial * (Real.Gamma (t+1+1))⁻¹ * (Real.Gamma (N+1-t+1))⁻¹ *
    (t+1) * (N+1-t) * eqn

theorem krawtchoukFactor_zero_pos (m k : ℕ) : 0 < (krawtchoukFactor m k).eval 0 := by
  induction k with
  | zero => simp [krawtchoukFactor]
  | succ k ih => rw [factor_eval_succ]; simpa using mul_pos (by positivity : 0 < (m:ℝ)+k+1) ih

private theorem factor_degree_le (m k : ℕ) : (krawtchoukFactor m k).natDegree ≤ k := by
  induction k with
  | zero => simp [krawtchoukFactor]
  | succ k ih =>
    unfold krawtchoukFactor
    apply (natDegree_sub_le _ _).trans
    apply max_le <;> apply natDegree_mul_le.trans
    · have h := natDegree_sub_le (C ((m:ℝ)+k+1)) X
      simp only [natDegree_C,natDegree_X] at h
      omega
    · have h : (X-1 : ℝ[X]).natDegree=1 := natDegree_X_sub_C 1
      rw [natDegree_X,natDegree_comp,h,mul_one]; omega

noncomputable def normalizedRootProduct (r : ℕ → ℝ) (k : ℕ) : ℝ[X] :=
  ∏ i ∈ range k, (1-X*C (r i)⁻¹)

private theorem product_from_roots {p : ℝ[X]} {k : ℕ} {r : ℕ → ℝ}
    (deg : p.natDegree ≤ k) (pos : ∀ i < k, 0 < r i)
    (sep : ∀ i j, i < j → j < k → r i + 1 < r j)
    (roots : ∀ i < k, p.eval (r i) = 0) :
    p = C (p.eval 0) * normalizedRootProduct r k := by
  classical
  let pts : Fin k → ℝ := fun i => r i.val
  have inj : Function.Injective pts := by
    intro i j eq
    change r i.val = r j.val at eq
    rcases lt_trichotomy i.val j.val with lt | same | gt
    · linarith [sep i j lt j.isLt]
    · exact Fin.ext same
    · linarith [sep j i gt i.isLt]
  have nz : 0 ∉ Set.range pts := by
    rintro ⟨i,hi⟩
    exact (pos i i.isLt).ne' hi
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (Fin.cons_injective_of_injective nz inj)
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [normalizedRootProduct,eval_prod]
    · simp only [Fin.cons_succ,pts,roots j j.isLt,eval_mul,eval_C,normalizedRootProduct,eval_prod]
      have zero : (∏ x ∈ range k, eval (r j) (1-X*C (r x)⁻¹))=0 := by
        apply prod_eq_zero (mem_range.mpr j.isLt)
        simp [(pos j j.isLt).ne']
      rw [zero,mul_zero]
  · have one (i : ℕ) : (1-X*C (r i)⁻¹ : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp)
        (natDegree_mul_le.trans (by simp)))
    have h := (natDegree_prod_le (range k) (fun i => (1-X*C (r i)⁻¹ : ℝ[X]))).trans
      (sum_le_sum (fun i _ => one i))
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at h
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (max_le deg ((natDegree_C_mul_le _ _).trans h))

/-- Positive roots and the normalized product are packaged together so
the signs in the next order follow on every interval between roots. -/
structure MirrorRootSystem (m k : ℕ) (r : ℕ → ℝ) : Prop where
  pos : ∀ i < k, 0 < r i
  below : ∀ i < k, r i < (m:ℝ)+k
  separated : ∀ i j, i < j → j < k → r i+1 < r j
  roots : ∀ i < k, (krawtchoukFactor m k).eval (r i)=0
  factor : krawtchoukFactor m k = C ((krawtchoukFactor m k).eval 0) * normalizedRootProduct r k

/-- Reflection permutes the actual k roots, so their mean is (m+k)/2. -/
theorem mirrorRoots_sum {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r) :
    ∑ i ∈ range k, r i = k*((m:ℝ)+k)/2 := by
  classical
  let N := (m:ℝ)+k
  have exists_op (i : Fin k) : ∃ j : Fin k, r j=N-r i := by
    have z := krawtchoukFactor_reflection m k (r i)
    rw [R.roots i i.isLt,mul_zero] at z
    change (krawtchoukFactor m k).eval (N-r i)=0 at z
    conv at z => lhs; rw [R.factor]
    simp only [eval_mul,eval_C,normalizedRootProduct,eval_prod,eval_sub,eval_one,eval_X] at z
    obtain ⟨j,hj,h⟩ := prod_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (krawtchoukFactor_zero_pos m k).ne')
    refine ⟨⟨j,mem_range.mp hj⟩,?_⟩
    field_simp [(R.pos j (mem_range.mp hj)).ne'] at h
    linarith
  choose op spec using exists_op
  have inj : Function.Injective (fun i : Fin k => r i) := by
    intro i j eqn
    rcases lt_trichotomy i j with lt | eq | gt
    · linarith [R.separated i j lt j.isLt]
    · exact eq
    · linarith [R.separated j i gt i.isLt]
  let perm := Function.Involutive.toPerm op (show Function.Involutive op by
    intro i; apply inj; change r (op (op i))=r i; rw [spec,spec]; ring)
  have hs := Equiv.sum_comp perm (fun i : Fin k => r i)
  change ∑ i : Fin k, r (op i) = ∑ i : Fin k, r i at hs
  simp_rw [spec] at hs
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Fin.sum_univ_eq_sum_range] at hs
  dsimp only [N] at hs
  linarith

private theorem gap_sign {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (i : ℕ) (hi : i ≤ k) (t : ℝ)
    (left : ∀ a < i, r a < t) (right : ∀ a, i ≤ a → a < k → t < r a) :
    0 < (-1:ℝ)^i*(krawtchoukFactor m k).eval t := by
  have val := congrArg (eval t) R.factor
  simp only [normalizedRootProduct,eval_mul,eval_C,eval_prod,eval_sub,eval_one,eval_X] at val
  rw [val,show k=i+(k-i) by omega,prod_range_add]
  let f := fun a => 1-t*(r a)⁻¹
  have first : 0 < ∏ a ∈ range i, (-1:ℝ)*f a := by
    apply prod_pos
    intro a ha
    have ha' := mem_range.mp ha
    have h := (one_lt_div (R.pos a (by omega))).mpr (left a ha')
    dsimp [f]; rw [div_eq_mul_inv] at h; linarith
  have second : 0 < ∏ a ∈ range (k-i), f (i+a) := by
    apply prod_pos
    intro a ha
    have ha' := mem_range.mp ha
    have h := (div_lt_one (R.pos (i+a) (by omega))).mpr (right (i+a) (by omega) (by omega))
    dsimp [f]; rw [div_eq_mul_inv] at h; linarith
  simp only [prod_mul_distrib,prod_const,card_range] at first
  have atZero := krawtchoukFactor_zero_pos m k
  change 0 < (-1:ℝ)^i * ((krawtchoukFactor m (i+(k-i))).eval 0 * (_ * _))
  rw [show i+(k-i)=k by omega]
  simpa only [f,mul_assoc,mul_comm,mul_left_comm] using mul_pos atZero (mul_pos first second)



private theorem gap_sign_adjacent {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    {i : ℕ} (hi : i ≤ k) {t : ℝ}
    (left : 0 < i → r (i-1) < t) (right : i < k → t < r i) :
    0 < (-1:ℝ)^i*(krawtchoukFactor m k).eval t := by
  apply gap_sign R i hi t
  · intro a ha
    rcases eq_or_lt_of_le (by omega : a ≤ i-1) with rfl | lt
    · exact left (by omega)
    · linarith [R.separated a (i-1) lt (by omega),left (by omega)]
  · intro a ia ak
    rcases ia.eq_or_lt with rfl | lt
    · exact right ak
    · linarith [R.separated i a lt ak,right (by omega)]

/-- Each new root is between the preceding old root shifted by one
and the following old root. The outer brackets use 0 and m+k+1. -/
theorem mirrorRoots_succ {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r) :
    ∃ s, MirrorRootSystem m (k+1) s ∧
      (∀ i < k, s i < r i ∧ r i + 1 < s (i+1)) := by
  let N := (m:ℝ)+k
  let lo (i : ℕ) := if i=0 then 0 else r (i-1)+1
  let hi (i : ℕ) := if i=k then N+1 else r i
  let P := krawtchoukFactor m k
  let Q := krawtchoukFactor m (k+1)
  have succ (t : ℝ) : Q.eval t = (N+1-t)*P.eval t - t*P.eval (t-1) :=
    factor_eval_succ m k t
  have gap (i : ℕ) (hk : i ≤ k) : lo i < hi i := by
    dsimp only [lo,hi]
    split <;> split
    · dsimp [N]; positivity
    · rename_i eq _; subst i; exact R.pos 0 (by omega)
    · rename_i _ eq; subst i; linarith [R.below (k-1) (by omega)]
    · exact R.separated (i-1) i (by omega) (by omega)
  have lower (i : ℕ) (hk : i ≤ k) : 0 < (-1:ℝ)^i * Q.eval (lo i) := by
    cases i with
    | zero => simpa [lo,Q] using krawtchoukFactor_zero_pos m (k+1)
    | succ j =>
      have sign := gap_sign_adjacent R (i := j+1) hk (t := r j+1)
        (by simp) (fun hj => R.separated j (j+1) (by omega) hj)
      have h : 0 < N+1-(r j+1) := by dsimp [N]; linarith [R.below j (by omega)]
      simp only [lo,Nat.succ_ne_zero,if_false,Nat.add_one_sub_one, succ,
        add_sub_cancel_right,show P.eval (r j)=0 from R.roots j (by omega),mul_zero,sub_zero]
      simpa only [P,mul_comm,mul_assoc,mul_left_comm] using mul_pos h sign
  have upper (i : ℕ) (hk : i ≤ k) : (-1:ℝ)^i * Q.eval (hi i) < 0 := by
    by_cases eq : i=k
    · subst i
      have sign := gap_sign_adjacent R (i := k) le_rfl (t := N)
        (fun _ => R.below (k-1) (by omega)) (by omega)
      have h : 0 < N+1 := by dsimp [N]; positivity
      simp only [hi,if_pos rfl,succ,sub_self,zero_mul,add_sub_cancel_right,zero_sub]
      change _ < (0:ℝ)
      calc
        _ = -( (N+1)*((-1:ℝ)^k*P.eval N)) := by ring
        _ < 0 := neg_neg_of_pos (mul_pos h sign)
    · have ik : i < k := by omega
      have sign := gap_sign_adjacent R (i := i) hk (t := r i-1)
        (fun nz => by linarith [R.separated (i-1) i (by omega) ik]) (by simp)
      simp only [hi,if_neg eq,succ,show P.eval (r i)=0 from R.roots i ik,mul_zero,zero_sub]
      calc
        _ = -(r i*((-1:ℝ)^i*P.eval (r i-1))) := by ring
        _ < 0 := neg_neg_of_pos (mul_pos (R.pos i ik) sign)
  have existsRoot (i : ℕ) (hk : i ≤ k) : ∃ x : ℝ, lo i < x ∧ x < hi i ∧ Q.eval x=0 := by
    have continuous : Continuous (fun x : ℝ => (-1:ℝ)^i*Q.eval x) := continuous_const.mul Q.continuous
    obtain ⟨x,hx,val⟩ := intermediate_value_Ioo' (gap i hk).le continuous.continuousOn
      (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨upper i hk,lower i hk⟩)
    exact ⟨x,hx.1,hx.2,(mul_eq_zero.mp val).resolve_left (pow_ne_zero _ (by norm_num))⟩
  classical
  let s (i : ℕ) := if h : i ≤ k then (existsRoot i h).choose else 0
  have root (i : ℕ) (h : i ≤ k) : lo i < s i ∧ s i < hi i ∧ Q.eval (s i)=0 := by
    simpa [s,h] using (existsRoot i h).choose_spec
  have inter (i : ℕ) (ik : i < k) : s i < r i ∧ r i+1 < s (i+1) := by
    exact ⟨by simpa [hi,ik.ne] using (root i ik.le).2.1,
      by simpa [lo] using (root (i+1) ik).1⟩
  have pos (i : ℕ) (ik : i < k+1) : 0 < s i := by
    have low := (root i (by omega)).1
    by_cases iz : i=0
    · simpa [lo,iz] using low
    · simp only [lo,if_neg iz] at low; linarith [R.pos (i-1) (by omega)]
  have below (i : ℕ) (ik : i < k+1) : s i < (m:ℝ)+(k+1:ℕ) := by
    have up := (root i (by omega)).2.1
    by_cases eq : i=k
    · simpa [hi,eq,N,add_assoc] using up
    · simp only [hi,if_neg eq] at up
      push_cast; linarith [R.below i (by omega)]
  have sep (i j : ℕ) (ij : i < j) (jk : j < k+1) : s i+1 < s j := by
    have first := (inter i (by omega)).1
    have second := (inter (j-1) (by omega)).2
    rw [show j-1+1=j by omega] at second
    rcases eq_or_lt_of_le (by omega : i ≤ j-1) with eq | lt
    · rw [← eq] at second; linarith
    · linarith [R.separated i (j-1) lt (by omega)]
  have roots (i : ℕ) (ik : i < k+1) := (root i (by omega)).2.2
  exact ⟨s,⟨pos,below,sep,roots,product_from_roots (factor_degree_le m (k+1)) pos sep roots⟩,inter⟩

/-- The polynomial used in the Gamma interpolation has all k of its roots
in (0,m+k), and distinct consecutive roots are more than one apart. -/
theorem mirrorRoots_exist (m k : ℕ) : ∃ r, MirrorRootSystem m k r := by
  induction k with
  | zero =>
    refine ⟨fun _ => 0, ⟨by omega,by omega,by omega,by omega,?_⟩⟩
    simp [krawtchoukFactor,normalizedRootProduct]
  | succ k ih =>
    obtain ⟨r,R⟩ := ih
    obtain ⟨s,S,_⟩ := mirrorRoots_succ R
    exact ⟨s,S⟩



theorem smoothHeight_pos {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r) (hk : 0 < k)
    {t : ℝ} (lo : -1 < t) (hi : t < r 0) : 0 < smoothHeight m k t := by
  have p : 0 < (krawtchoukFactor m k).eval t := by
    simpa using gap_sign_adjacent R (i := 0) (Nat.zero_le _) (t := t) (by omega) (fun _ => hi)
  have g := Real.Gamma_pos_of_pos (show 0 < t+1 by linarith)
  have h := Real.Gamma_pos_of_pos (show 0 < (m:ℝ)+k+1-t by linarith [R.below 0 hk])
  unfold smoothHeight; positivity

/-- C2's unit secant at the first root. Removing the first factor gives
W(r+1) = -h(r+1) and W(r-1) = h(r-1) > 0. -/
theorem smoothHeight_first_root_ratio {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    (hk : 0 < k) :
    -smoothHeight m k (r 0+1) / smoothHeight m k (r 0-1) =
      ((m:ℝ)+k+1-r 0)/(r 0+1) := by
  have pos := R.pos 0 hk
  have lower := smoothHeight_pos R hk (t := r 0-1) (by linarith) (by linarith)
  have eqn := smoothHeight_recurrence m k (r 0)
  rw [show smoothHeight m k (r 0)=0 by simp [smoothHeight,R.roots 0 hk], mul_zero] at eqn
  apply (div_eq_div_iff lower.ne' (by positivity)).mpr
  linarith only [eqn]

/-- The first nonpositive integer of the signed row is precisely the
ceiling of the first real root, also when that root is integral. -/
theorem firstRoot_cutoff {m k : ℕ} {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
    {J : Set (Mono m)} (hJ : SquareStaircase J) (j : Fin m) (order : j.val+k=m) :
    cutoff J j.val < r 0 ∧ r 0 ≤ (cutoff J j.val : ℝ)+1 := by
  let E := cutoff J j.val
  have hk : 0 < k := by omega
  have alive := prefix_nonempty_iff_le_cutoff hJ j
  have stop : prefixSlice J j.val (E+1) = ∅ := not_nonempty_iff_eq_empty.mp
    (fun h => Nat.not_succ_le_self E ((alive _).mp h))
  have empty := signed_at_first_empty hJ order ((alive E).2 le_rfl) stop
  have tpos := R.pos 0 hk
  have upper : r 0 ≤ (E:ℝ)+1 := by
    by_contra! short
    have pos := smoothHeight_pos R hk (t := ((E+1:ℕ):ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) (E+1)]) (by simpa using short)
    rw [smoothHeight_nat] at pos
    exact (not_lt_of_ge empty) (by exact_mod_cast pos)
  refine ⟨?_, upper⟩
  by_contra! late
  let t := ⌈r 0⌉₊
  have te : t ≤ E := Nat.ceil_le.mpr late
  have rt : r 0 ≤ t := Nat.le_ceil _
  have tr : (t:ℝ) < r 0+1 := Nat.ceil_lt_add_one tpos.le
  have val := smoothHeight_prefix hJ order ((alive t).2 te)
  have positive : 0 < smoothHeight m k t := by
    rw [val]; exact_mod_cast card_pos.mpr ((alive t).2 te)
  have nonpos : (krawtchoukFactor m k).eval (t:ℝ) ≤ 0 := by
    rcases rt.eq_or_lt with eq | lt
    · rw [← eq,R.roots 0 hk]
    · have neg := gap_sign_adjacent R (i := 1) hk (t := t) (by simpa using lt)
        (fun h => tr.trans (R.separated 0 1 (by decide) h))
      simpa using neg.le
  have tm : (t:ℝ) < (m:ℝ)+k+1 := tr.trans (by linarith [R.below 0 hk])
  have g := Real.Gamma_pos_of_pos (show 0 < (t:ℝ)+1 by positivity)
  have h := Real.Gamma_pos_of_pos (sub_pos.mpr tm)
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) nonpos)
      (inv_nonneg.mpr g.le)) (inv_nonneg.mpr h.le))) positive

end F4Support.SquareMQ
