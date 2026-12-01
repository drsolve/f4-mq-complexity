import F4Proofs.Ranks.BackwardRank
import Mathlib.Tactic.LinearCombination

namespace F4Support.SquareMQ

private theorem signed_pascal (m k d : ℕ) :
    signedCoeff (m+1) k (d+1)=signedCoeff m k (d+1)+signedCoeff m k d := by
  induction k generalizing d with
  | zero => simp [signedCoeff,Nat.choose_succ_succ,add_comm]
  | succ k ih =>
    cases d with
    | zero => simp [signedCoeff,ih,signed_zero]
    | succ d => simp only [signedCoeff,ih]; ring

/-- Recurrence in the order with the total degree of the generating
polynomial held fixed. -/
private theorem signed_order_step (m l d : ℕ) :
    ((m:ℤ)+l+2-2*d)*signedCoeff (m+1) (l+1) d =
    ((m:ℤ)+1)*signedCoeff m (l+2) d+((l:ℤ)+1)*signedCoeff (m+2) l d := by
  cases d with
  | zero => simp; ring
  | succ d =>
    cases d with
    | zero => simp; ring
    | succ d =>
      simp only [signed_pascal,signedCoeff,Nat.cast_succ]
      linear_combination -2*signed_recurrence m l d

private theorem signed_order_zero (m d : ℕ) :
    ((m:ℤ)+1-2*d)*signedCoeff (m+1) 0 d = ((m:ℤ)+1)*signedCoeff m 1 d := by
  cases d with
  | zero => simp
  | succ d =>
    have val := congrArg (fun t : ℕ => (t:ℤ)) (Nat.choose_succ_right_eq m d)
    by_cases top : d ≤ m
    · push_cast [Nat.cast_sub top] at val
      simp only [signedCoeff,Nat.cast_succ]
      rw [Nat.choose_succ_succ]; push_cast; linarith only [val]
    · have a := Nat.choose_eq_zero_of_lt (by omega : m<d)
      have b := Nat.choose_eq_zero_of_lt (by omega : m<d+1)
      simp [signedCoeff,Nat.choose_succ_succ,a,b]

/-- Positivity of the full initial segment transfers when one factor
1-z is exchanged for 1+z. -/
private theorem positive_swap {m k d : ℕ} (pos : ∀ v ≤ d, 0 < signedCoeff m (k+1) v) :
    ∀ v ≤ d, 0 < signedCoeff (m+1) k v := by
  have base (v : ℕ) (hv : v ≤ d) : 0 < signedCoeff m k v := by
    induction v with
    | zero => simp
    | succ v ih =>
      have h := pos (v+1) hv
      change 0 < signedCoeff m k (v+1)-signedCoeff m k v at h
      linarith [ih (by omega)]
  intro v hv
  cases v with
  | zero => simp
  | succ v => rw [signed_pascal]; exact add_pos (base _ hv) (base _ (by omega))

private theorem positive_orders {m K D : ℕ} (pos : ∀ d ≤ D, 0<signedCoeff m K d)
    (l : ℕ) (hl : l ≤ K) : 0 < signedCoeff (m+K-l) l D := by
  have all (s : ℕ) (hs : s ≤ K) : ∀ v ≤ D, 0 < signedCoeff (m+s) (K-s) v := by
    induction s with
    | zero => simpa using pos
    | succ s ih =>
      have last := ih (by omega)
      rw [show K-s=K-(s+1)+1 by omega] at last
      exact positive_swap last
  simpa only [show m+(K-l)=m+K-l by omega,show K-(K-l)=l by omega] using
    all (K-l) (by omega) D le_rfl

/-- Upper bound for the next ratio H(l+1)/H(l) from the order recurrence.
The missing predecessor at order zero has zero weight. -/
private theorem order_ratio_equation {m K D : ℕ} (pos : ∀ v ≤ D, 0<signedCoeff m K v)
    {l : ℕ} (hl : l<K) :
    let H := fun v => (signedCoeff (m+K-v) v D:ℝ)
    let a := (m:ℝ)+K-l
    a*(H (l+1)/H l)+(l:ℝ)*(H (l-1)/H l)=(m:ℝ)+K-2*D := by
  dsimp only
  have nz : (signedCoeff (m+K-l) l D:ℝ) ≠ 0 := by exact_mod_cast (positive_orders pos l hl.le).ne'
  field_simp
  cases l with
  | zero =>
    let q := m+K-1
    have h := signed_order_zero q D
    have e : q+1=m+K := by dsimp [q]; omega
    rw [e] at h
    have qr : (q:ℝ)+1=(m:ℝ)+K := by exact_mod_cast e
    have eqn := (Int.cast_inj (α := ℝ)).mpr h
    push_cast at eqn
    change _ = _
    simp only [Nat.cast_zero,Nat.zero_sub,Nat.sub_zero,sub_zero,zero_mul,add_zero,zero_add]
    dsimp [q] at eqn qr
    linarith only [eqn,qr,congrArg (fun a : ℝ => a*(signedCoeff (m+K-1) 1 D:ℝ)) qr,
      congrArg (fun a : ℝ => a*(signedCoeff (m+K) 0 D:ℝ)) qr]
  | succ l =>
    let q := m+K-(l+2)
    have e1 : q+1=m+K-(l+1) := by dsimp [q]; omega
    have e2 : q+2=m+K-l := by dsimp [q]; omega
    have h := signed_order_step q l D
    rw [e1,e2] at h
    have eqn := (Int.cast_inj (α := ℝ)).mpr h
    push_cast at eqn
    have qr : (q:ℝ)+l+2=(m:ℝ)+K := by exact_mod_cast (by dsimp [q]; omega : q+l+2=m+K)
    have qm : (q:ℝ)=(m:ℝ)+K-l-2 := by linarith
    rw [qm] at eqn
    simp only [Nat.cast_succ,Nat.succ_sub_one]
    change _* (signedCoeff q (l+2) D:ℝ)+_*(signedCoeff (m+K-l) l D:ℝ)=_
    linarith only [eqn]

/-- Test a final block of orders while holding m+K fixed. The order
recurrence has positive denominators if all coefficients through D are
positive. Reaching a nonpositive upper bound excludes that degree. -/
def orderCutoffTest (C r e w : ℚ) : ℕ → Bool
  | 0 => decide (w ≤ 0)
  | s+1 => decide (w ≤ 0) || (decide (0 ≤ r-s*e) &&
      orderCutoffTest C r e (C-(r-s*e)/w) s)

theorem cutoff_le_of_order_test {m k : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) (ord : i.val+(k+1)=m) {r R e c : ℚ} {s : ℕ}
    (small : s ≤ k) (low : (m:ℝ)*r ≤ k) (high : ((k+1:ℕ):ℝ) ≤ m*R)
    (scale : 1 ≤ (m:ℝ)*e)
    (ok : orderCutoffTest (1+R-2*c) r e (1+R-2*c) s = true) :
    (cutoff J i.val:ℝ) ≤ m*c := by
  let K := k+1
  let D := cutoff J i.val
  let C : ℚ := 1+R-2*c
  let H := fun l => (signedCoeff (m+K-l) l D:ℝ)
  by_contra! above
  have pm : (0:ℝ)<m := by exact_mod_cast (by omega : 0<m)
  have initial (v : ℕ) (hv : v ≤ D) : 0 < signedCoeff m K v := by
    have mem := (prefix_nonempty_iff_le_cutoff hJ i _).2 hv
    rw [signed_of_nonempty hJ ord mem]
    exact_mod_cast Finset.card_pos.mpr mem
  have pos (l : ℕ) (hl : l ≤ K) : 0<H l := by dsimp [H]; exact_mod_cast positive_orders initial l hl
  have total : (m:ℝ)+K-2*D ≤ m*C := by
    dsimp [C]; push_cast
    change (m:ℝ)*c < D at above
    change (K:ℝ) ≤ m*R at high
    linarith
  have row (l : ℕ) (hl : l<K) : (m:ℝ)*(H (l+1)/H l)+(l:ℝ)*(H (l-1)/H l) ≤ m*C := by
    have eqn := order_ratio_equation initial hl
    change ((m:ℝ)+K-l)*(H (l+1)/H l)+(l:ℝ)*(H (l-1)/H l)= _ at eqn
    have lk : (l:ℝ) ≤ K := by exact_mod_cast hl.le
    have ratio := div_nonneg (pos (l+1) (by omega)).le (pos _ hl.le).le
    linarith only [total,eqn,mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ m+K-l by linarith) ratio]
  have run (n : ℕ) (l : ℕ) (eq : l+1+n=K) (w : ℚ) (seed : H (l+1)/H l ≤ w)
      (test : orderCutoffTest C r e w n=true) : False := by
    induction n generalizing l w with
    | zero =>
      have pw := (div_pos (pos (l+1) (by omega)) (pos l (by omega))).trans_le seed
      have w0 : ¬w ≤ 0 := by exact_mod_cast (not_le.mpr pw)
      simp [orderCutoffTest,w0] at test
    | succ n ih =>
      have pw := (div_pos (pos (l+1) (by omega)) (pos l (by omega))).trans_le seed
      have w0 : ¬w ≤ 0 := by exact_mod_cast (not_le.mpr pw)
      simp only [orderCutoffTest,decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true] at test
      obtain ⟨pn,next⟩ := test.resolve_left w0
      have hL : (l:ℝ)+1+(n:ℝ)=(k:ℝ) := by exact_mod_cast (by dsimp [K] at eq; omega : l+1+n=k)
      have weight : (m:ℝ)*(r-(n:ℝ)*e) ≤ (l:ℝ)+1 := by
        linarith only [low,hL,mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg (α := ℝ) n)]
      have pq : 0≤ (r:ℝ)-(n:ℝ)*e := by exact_mod_cast pn
      have prev := pos l (by omega)
      have cur := pos (l+1) (by omega)
      have old := (div_le_iff₀ prev).mp seed
      have inv : 1/(w:ℝ) ≤ H l/H (l+1) := (div_le_div_iff₀ pw cur).mpr (by linarith only [old])
      have prod := mul_le_mul weight inv (by positivity) (by positivity)
      have step := row (l+1) (by omega)
      rw [show l+1-1=l by omega,Nat.cast_add_one] at step
      apply ih (l+1) (by omega) _ ?_ next
      push_cast
      simp only [one_div] at prod
      rw [div_eq_mul_inv (↑r - (n:ℝ)*e)]
      exact le_of_mul_le_mul_left (by linarith only [step,prod]) pm
  let l := k-s
  have eq : l+1+s=K := by dsimp [l,K]; omega
  apply run s l eq C _ ok
  have positive := div_nonneg (pos (l-1) (by omega)).le (pos l (by omega)).le
  exact le_of_mul_le_mul_left (by linarith only [row l (by omega),mul_nonneg (Nat.cast_nonneg (α := ℝ) l) positive]) pm

end F4Support.SquareMQ
