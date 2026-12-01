import F4Proofs.Affine.SquarePrice44
import F4Proofs.Affine.SquareBudgetFormula
import F4Proofs.Affine.SquarePrice44Checks

namespace F4Support.AffineReturns.SquareReplay
namespace PriceEval44

open Finset SquareMQ PriceEval

variable {J : Set (Mono 44)}

private theorem scaled_total (hJ : SquareStaircase J) :
    (scale : ℝ)*squareModel44 J =
      ((Nat.choose 45 2 + Nat.choose 46 2)*44 : ℕ) * (scale*(44 : ℝ)^((81 : ℝ)/100)) +
      (∑ j : Fin 44, (scale : ℝ)*(sample false j).row.price (281/100)) +
      ∑ j : Fin 44, (scale : ℝ)*(sample true j).row.price (281/100) := by
  have row (aff : Bool) (j : Fin 44) :
      squareDegreePrice J aff (j.val+3) (281/100) = (sample aff j).row.price (281/100) := by
    rw [← budgets_agree aff j]
    exact (budget_price hJ aff _ _).symm
  have input : (44 : ℝ)^((281 : ℝ)/100-1) = 44*(44 : ℝ)^((81 : ℝ)/100) := by
    rw [show (281 : ℝ)/100-1 = 1+81/100 by norm_num, Real.rpow_add (by norm_num),Real.rpow_one]
  unfold squareModel44 squareTotal
  simp only [Finset.sum_range,row,Nat.cast_ofNat,input,mul_add,Finset.mul_sum,Nat.cast_mul,Nat.cast_add]
  ring

theorem total_bounds (hJ : SquareStaircase J) :
    (totalBound 0 : ℝ) ≤ scale*squareModel44 J ∧
      (scale : ℝ)*squareModel44 J ≤ ↑(totalBound 1) := by
  have input := scaled_root input_valid
  have rows (aff : Bool) (j : Fin 44) := price_bounds (sample aff j) (roots_valid aff j)
  rw [scaled_total hJ]
  simp only [totalBound,Nat.cast_sum,Nat.cast_add,Nat.cast_mul,add_zero,Nat.cast_one,
    Nat.cast_ofNat] at *
  constructor
  · exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left input.1 (by positivity))
      (sum_le_sum fun j _ => (rows false j).1)) (sum_le_sum fun j _ => (rows true j).1)
  · exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left input.2 (by positivity))
      (sum_le_sum fun j _ => (rows false j).2)) (sum_le_sum fun j _ => (rows true j).2)

private theorem threshold (a : ℕ) :
    ((scale : ℝ)*(2 : ℝ)^((a : ℝ)/1000))^1000 = ((scale^1000*2^a : ℕ) : ℝ) := by
  rw [mul_pow,← Real.rpow_natCast ((2 : ℝ)^((a : ℝ)/1000)),← Real.rpow_mul (by norm_num)]
  push_cast
  rw [show (a : ℝ)/1000*1000 = a by ring,Real.rpow_natCast]

end PriceEval44

open PriceEval44 PriceEval SquareMQ Mono MvPolynomial DegreeCompletion

private theorem model_interval {J : Set (Mono 44)} (hJ : SquareStaircase J) :
    (2 : ℝ)^(128964/1000 : ℝ) < squareModel44 J ∧ squareModel44 J < (2 : ℝ)^(128965/1000 : ℝ) := by
  have hs : (0 : ℝ) < scale := by norm_num [scale]
  obtain ⟨hL,hU⟩ := total_bounds hJ
  have lo : (scale : ℝ)*2^((128964 : ℝ)/1000) < ↑(totalBound 0) := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 1000 ≠ 0)).mp
    rw [show (128964 : ℝ) = ((128964 : ℕ) : ℝ) by norm_num,PriceEval44.threshold 128964]; exact_mod_cast endpoints.1
  have hi : (totalBound 1 : ℝ) < scale*2^((128965 : ℝ)/1000) := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 1000 ≠ 0)).mp
    rw [show (128965 : ℝ) = ((128965 : ℕ) : ℝ) by norm_num,PriceEval44.threshold 128965]; exact_mod_cast endpoints.2
  exact ⟨(mul_lt_mul_iff_right₀ hs).mp (lo.trans_le hL),
    (mul_lt_mul_iff_right₀ hs).mp (hU.trans_lt hi) |>.trans_eq (by norm_num)⟩

/-- The fixed square model lies strictly below the displayed exponent and
rounds to 128.96 to the nearest hundredth. -/
theorem squareModel44_log_bounds {J : Set (Mono 44)} (hJ : SquareStaircase J) :
    128964/1000 < Real.logb 2 (squareModel44 J) ∧ Real.logb 2 (squareModel44 J) < 128965/1000 := by
  obtain ⟨lower,upper⟩ := model_interval hJ
  have positive : 0 < squareModel44 J := lt_trans (by positivity) lower
  exact ⟨(Real.lt_logb_iff_rpow_lt (by norm_num) positive).2 lower,
    (Real.logb_lt_iff_lt_rpow (by norm_num) positive).2 upper⟩

/-- A compatible learning/replay trace priced at the actual input widths
satisfies the rounded power-of-two bound. -/
theorem quadratic_trace_price_128965 {K : Type*} [Field K] {m : MonomialOrder (Fin 44)}
    (F : List (Poly K 44)) (size : F.length = 44) (quad : ∀ f ∈ F, f.totalDegree ≤ 2)
    (reg : RingTheory.Sequence.IsWeaklyRegular (Poly K 44) (F.map (homogeneousComponent 2)))
    (graded : ∀ u v : Exp 44, u.degree < v.degree → m.toSyn u < m.toSyn v)
    (grevlex : ∀ u v : Exp 44, u.degree = v.degree → m.toSyn u < m.toSyn v → dlt u v)
    {h} (trace : LearnedRun m (ResidualEchelon.extract m (F.map (homogeneousComponent 2))) h) :
    let L := ResidualEchelon.extract m (F.map (homogeneousComponent 2))
    let J := homogeneousHeads m (Ideal.span (Set.range L.get))
    SquareStaircase J → ∃ a ls rs,
      PricedReplay m J (Ideal.ofList F) (ResidualEchelon.extract m F) L a h ls rs ∧
      Replayed m (Ideal.ofList F) (ResidualEchelon.extract m F) a h ∧ Matches a h ∧
      measured44 F ls rs < (2 : ℝ)^((128965 : ℝ)/1000) := by
  intro L J hJ
  obtain ⟨a,ls,rs,hist,rep,M,le⟩ := quadratic_trace_price_44 F size quad reg graded grevlex trace hJ
  exact ⟨a,ls,rs,hist,rep,M,le.trans_lt (model_interval hJ).2⟩

end F4Support.AffineReturns.SquareReplay
