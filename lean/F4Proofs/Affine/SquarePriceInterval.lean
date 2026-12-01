import F4Proofs.Affine.SquarePrefixEvaluation
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace F4Support.AffineReturns.SquareReplay.PriceEval

def scale : ℕ := 1048576

/-- An integer witness for a scaled power at the matrix exponent 2.81. -/
def RootOK (x q : ℕ) : Prop :=
  q^100 ≤ scale^100*x^81 ∧ scale^100*x^81 < (q+1)^100

instance (x q : ℕ) : Decidable (RootOK x q) := inferInstanceAs
  (Decidable (_ ∧ _))

theorem scaled_root {x q : ℕ} (ok : RootOK x q) :
    (q : ℝ) ≤ scale * (x : ℝ)^((81 : ℝ)/100) ∧
    (scale : ℝ) * (x : ℝ)^((81 : ℝ)/100) ≤ (q+1 : ℕ) := by
  have eq : ((scale : ℝ) * (x : ℝ)^((81 : ℝ)/100))^100 = ↑(scale^100*x^81) := by
    rw [mul_pow,← Real.rpow_natCast ((x : ℝ)^((81 : ℝ)/100)),← Real.rpow_mul (by positivity)]
    norm_num [Real.rpow_natCast]
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 100 ≠ 0)).mp
    rw [eq]
    exact_mod_cast ok.1
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 100 ≠ 0)).mp
    rw [eq]
    exact_mod_cast ok.2.le

structure PriceWitness where
  row : Budget
  schurRoot : ℕ
  denseRoot : ℕ
deriving Repr

instance : Inhabited PriceWitness := ⟨⟨⟨0,0,0,0,0,0,0,0⟩,0,0⟩⟩

def Budget.schurBase (p : Budget) := max 1 (min p.k (min p.V p.z))
def Budget.sparse (p : Budget) := p.W + p.k*p.L + 2*p.U

def PriceWitness.Valid (w : PriceWitness) :=
  RootOK w.row.schurBase w.schurRoot ∧ RootOK (min w.row.B w.row.k) w.denseRoot

instance (w : PriceWitness) : Decidable w.Valid := inferInstanceAs (Decidable (_ ∧ _))

def PriceWitness.bound (w : PriceWitness) (extra : ℕ) : ℕ :=
  let p := w.row
  if p.k = 0 then 0 else p.V*p.k*(w.schurRoot+extra) +
    min (if p.B = 0 then 0 else p.C*max p.B p.k*(w.denseRoot+extra)) (scale*p.sparse)

private noncomputable def scaledMatrix (p : Budget) (a b : ℝ) : ℝ :=
  if p.k = 0 then 0 else (p.V*p.k : ℕ)*a +
    min (if p.B = 0 then 0 else (p.C*max p.B p.k : ℕ)*b) (scale*p.sparse : ℕ)

private theorem scaledMatrix_mono (p : Budget) {a b c d : ℝ} (h : a ≤ c) (h' : b ≤ d) :
    scaledMatrix p a b ≤ scaledMatrix p c d := by
  unfold scaledMatrix
  split_ifs <;> first | rfl | gcongr

private theorem triangular (C B k : ℕ) (hb : B ≠ 0) (hk : k ≠ 0) :
    (C : ℝ)*B*k/(min B k : ℕ)^((19 : ℝ)/100) =
      (C*max B k : ℕ)*(min B k : ℕ)^((81 : ℝ)/100) := by
  have power (x : ℕ) (hx : x ≠ 0) : (x : ℝ)^((81 : ℝ)/100) = x/(x : ℝ)^((19 : ℝ)/100) := by
    rw [show (81 : ℝ)/100 = 1-19/100 by norm_num,Real.rpow_sub (by exact_mod_cast Nat.pos_of_ne_zero hx),
      Real.rpow_one]
  rcases le_total B k with le | le
  · rw [min_eq_left le,max_eq_right le,power B hb,Nat.cast_mul]; ring
  · rw [min_eq_right le,max_eq_left le,power k hk,Nat.cast_mul]; ring

private theorem scaledMatrix_price (p : Budget) :
    (scale : ℝ)*p.price (281/100) = scaledMatrix p
      (scale*(p.schurBase : ℝ)^((81 : ℝ)/100))
      (scale*(min p.B p.k : ℕ)^((81 : ℝ)/100)) := by
  unfold Budget.price matrixPrice scaledMatrix Budget.schurBase Budget.sparse
  by_cases hk : p.k = 0
  · simp only [if_pos hk,mul_zero]
  rw [if_neg hk,if_neg hk,mul_add,mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  norm_num only [show (281 : ℝ)/100-2 = 81/100 by norm_num,show 3-(281 : ℝ)/100 = 19/100 by norm_num]
  by_cases hb : p.B = 0
  · simp only [if_pos hb,mul_zero,Nat.cast_mul]; ring_nf
  · rw [if_neg hb,if_neg hb,triangular _ _ _ hb hk]
    simp only [Nat.cast_mul]
    ring_nf

private theorem scaledMatrix_bound (w : PriceWitness) (e : ℕ) :
    scaledMatrix w.row (↑(w.schurRoot+e)) (↑(w.denseRoot+e)) = ↑(w.bound e) := by
  unfold PriceWitness.bound scaledMatrix
  dsimp only
  split_ifs <;> simp_all [Nat.cast_min,Nat.cast_add,Nat.cast_mul]
  positivity

theorem price_bounds (w : PriceWitness) (ok : w.Valid) :
    (w.bound 0 : ℝ) ≤ scale*w.row.price (281/100) ∧
      (scale : ℝ)*w.row.price (281/100) ≤ ↑(w.bound 1) := by
  have s := scaled_root ok.1
  have b := scaled_root ok.2
  rw [scaledMatrix_price,← scaledMatrix_bound,← scaledMatrix_bound]
  exact ⟨scaledMatrix_mono _ (by simpa using s.1) (by simpa using b.1),
    scaledMatrix_mono _ s.2 b.2⟩

end F4Support.AffineReturns.SquareReplay.PriceEval
