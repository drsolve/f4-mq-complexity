import F4Proofs.Hilbert.Coefficients

namespace F4Support.SquareMQ.Over

/-- Coefficient of the power series cut off at its first nonpositive coefficient. -/
noncomputable def positiveRow (s k d : ℕ) : ℕ := by
  classical
  exact if ∀ t ≤ d, 0 < signedCoeff s k t then (signedCoeff s k d).toNat else 0

theorem row_zero (s k : ℕ) : positiveRow s k 0 = 1 := by simp [positiveRow]

private theorem live {s k d : ℕ} : 0 < positiveRow s k d ↔ ∀ t ≤ d, 0 < signedCoeff s k t := by
  classical
  unfold positiveRow
  split
  · rename_i ok; exact ⟨fun _ => ok,fun _ => Int.pos_iff_toNat_pos.mp (ok d le_rfl)⟩
  · rename_i no; simp [no]

theorem signed_live {s k d : ℕ} (h : 0 < positiveRow s k d) :
    signedCoeff s k d = (positiveRow s k d : ℤ) := by
  have ok := live.mp h
  unfold positiveRow
  rw [if_pos ok,Int.toNat_of_nonneg (ok d le_rfl).le]

/-- A new positive difference forces positivity of the row above it at
all preceding degrees. -/
private theorem positive_above {s k d : ℕ} (ok : ∀ t ≤ d, 0 < signedCoeff s (k+1) t) :
    ∀ t ≤ d, 0 < signedCoeff s k t := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    intro ht
    have rise := ok (t+1) ht
    change 0 < signedCoeff s k (t+1) - signedCoeff s k t at rise
    have := ih (by omega)
    omega

private theorem row_bounded {s k d : ℕ} (h : 0 < positiveRow s k d) : d ≤ s := by
  induction k with
  | zero =>
    have q := live.mp h d le_rfl
    change 0 < (s.choose d : ℤ) at q
    by_contra! hd
    simp [Nat.choose_eq_zero_of_lt hd] at q
  | succ k ih => exact ih (live.mpr (positive_above (live.mp h)))

private theorem earlier_rise {s k d : ℕ} (cap : d+1 ≤ s)
    (allpos : ∀ t ≤ d+1, 0 < signedCoeff s k t)
    (rise : signedCoeff s k d < signedCoeff s k (d+1)) :
    ∀ t ≤ d+1, 0 < signedCoeff s (k+1) t := by
  induction d with
  | zero =>
    intro t ht
    interval_cases t <;> simp_all [signedCoeff]
  | succ d ih =>
    have prev : signedCoeff s k d < signedCoeff s k (d+1) := by
      by_contra! down
      have recurrence :=  signed_recurrence s k d
      have weight : (0:ℤ) ≤ (s:ℤ)+k-d := by omega
      have mult := mul_nonneg weight (Int.sub_nonneg.mpr down)
      have growth := mul_pos (show (0:ℤ)<d+2 by positivity) (Int.sub_pos.mpr rise)
      have hp := allpos (d+1) (by omega)
      nlinarith only [recurrence,mult,growth,hp,mul_nonneg (Int.natCast_nonneg k) hp.le]
    intro t ht
    by_cases early : t ≤ d+1
    · exact ih (by omega) (fun t ht => allpos t (by omega)) prev t early
    · obtain rfl : t=d+2 := by omega
      change 0 < signedCoeff s k (d+2) - signedCoeff s k (d+1)
      exact sub_pos.mpr rise

theorem row_diff (s k d : ℕ) : positiveRow s (k+1) (d+1) =
    positiveRow s k (d+1) - positiveRow s k d := by
  by_cases above : 0 < positiveRow s k (d+1)
  · have chain := live.mp above
    have hd : 0 < positiveRow s k d := live.mpr (fun t ht => chain t (by omega))
    have eq₁ := signed_live above
    have eq₀ := signed_live hd
    by_cases inc : signedCoeff s k d < signedCoeff s k (d+1)
    · have hl := live.mpr (earlier_rise (row_bounded above) chain inc)
      have eq := signed_live hl
      change signedCoeff s k (d+1) - signedCoeff s k d = _ at eq
      omega
    · have hz : positiveRow s (k+1) (d+1) = 0 := by
        by_contra! h
        have z := live.mp (Nat.pos_of_ne_zero h) (d+1) le_rfl
        change 0 < signedCoeff s k (d+1)-signedCoeff s k d at z
        omega
      omega
  · have hz : ¬ 0 < positiveRow s (k+1) (d+1) :=
      fun h => above (live.mpr (positive_above (live.mp h)))
    omega

theorem row_binomial (s d : ℕ) : positiveRow s 0 d = s.choose d := by
  by_cases hd : d ≤ s
  · have ok : ∀ t ≤ d, 0 < signedCoeff s 0 t := fun t ht => by
      change 0 < (s.choose t : ℤ)
      exact_mod_cast Nat.choose_pos (ht.trans hd)
    simpa [signedCoeff] using (signed_live (live.mpr ok)).symm
  · have h := mt (row_bounded (k := 0)) hd
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hd)]; omega

theorem row_eq_iterated (s k d : ℕ) : positiveRow s k d = iteratedHilbert s k d := by
  induction k generalizing d with
  | zero => exact row_binomial s d
  | succ k ih =>
    cases d with
    | zero => exact row_zero _ _
    | succ d => rw [row_diff,ih,ih,iteratedHilbert]

end F4Support.SquareMQ.Over
