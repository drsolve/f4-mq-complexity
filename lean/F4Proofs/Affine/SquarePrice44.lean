import F4Proofs.Affine.SquarePricedTrace
import F4Proofs.Mirror.VerifiedMirror
import F4Proofs.Finite.Checks.RankScan

namespace F4Support.AffineReturns.SquareReplay

open Mono SquareMQ SparseRow MvPolynomial DegreeCompletion Finset
open scoped Classical

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked_ranks_44 : ∀ k : Fin 11, 0 < k.val → rankRowFailures 44 k.val = [] := by
  decide +kernel

/-- The mirror and exceptional-rank hypotheses used by affine prefix
propagation hold for the 44-variable square staircase. -/
theorem rowEstimates_44 {J : Set (Mono 44)} (hJ : SquareStaircase J) : ∃ κ, RowEstimates J κ := by
  classical
  have row (i : Fin 44) : ∃ f : ℕ → ℝ, i.val+1 < 44 → cutoff J i.val+2 ≤ cutoff J (i.val+1) →
      MirrorSamples (cutoff J i.val) (cutoff J (i.val+1)) (thresholdAt J i) f ∧ ExceptionalRanks J i f := by
    by_cases hi : i.val+1 < 44
    · let k := 44-(i.val+1)
      have hk : 0 < k := by dsimp [k]; omega
      have ord : i.val+1+k = 44 := by dsimp [k]; omega
      obtain ⟨r,R⟩ := mirrorRoots_exist 44 k
      obtain ⟨p,P⟩ := smoothHeight_peak R hk
      refine ⟨_,fun _ span => ⟨actual_mirror_samples hJ i hi ord span R hk P
        (mirrorDisplacement_strictConvex hJ i hk ord span R P),?_⟩⟩
      have alive := (prefix_nonempty_iff_le_cutoff hJ (⟨i.val+1,hi⟩ : Fin 44) _).mpr span
      have peak := peak_lower_of_span hJ i ord alive
      have half := cutoff_double_le hJ i
      exact exceptionalRanks_of_empty_scan hJ i hi span (checked_ranks_44 ⟨k,by omega⟩ hk) _
    · exact ⟨fun _ => 0,fun h => (hi h).elim⟩
  choose κ valid using row
  exact ⟨κ,valid⟩

/-- The fixed zero-extra-guess model sum at the paper's matrix exponent.
The two input eliminations and the degree range are part of squareTotal. -/
noncomputable def squareModel44 (J : Set (Mono 44)) : ℝ :=
  squareTotal (281/100) 44 (fun d => squareDegreePrice J false d (281/100))
    (fun d => squareDegreePrice J true d (281/100))

theorem square_price_44 {J : Set (Mono 44)} (hJ : SquareStaircase J)
    {K : Type*} [Field K] {m : MonomialOrder (Fin 44)}
    (learn : (d : ℕ) → Option (StageCharge m K J false d))
    (replay : (d : ℕ) → Option (StageCharge m K J true d)) :
    squareTotal (281/100) 44 (fun d => stageMeasured (281/100) (learn d))
      (fun d => stageMeasured (281/100) (replay d)) ≤ squareModel44 J := by
  obtain ⟨κ,est⟩ := rowEstimates_44 hJ
  exact square_stages_price_le hJ est (by norm_num) (by norm_num) learn replay

variable {K : Type*} [Field K]

noncomputable def inputColumns44 (F : List (Poly K 44)) : Finset (Mono 44) :=
  univ.biUnion fun i : Fin F.length => columnLabels (F.get i).support

theorem quadratic_input_widths_44 (F : List (Poly K 44)) (quad : ∀ f ∈ F, f.totalDegree ≤ 2) :
    (inputColumns44 (F.map (homogeneousComponent 2))).card ≤ Nat.choose 45 2 ∧
    (inputColumns44 F).card ≤ Nat.choose 46 2 := by
  classical
  constructor
  · have subset : inputColumns44 (F.map (homogeneousComponent 2)) ⊆ degSlice 44 2 := by
      intro u hu
      obtain ⟨i,_,hit⟩ := mem_biUnion.mp hu
      obtain ⟨t,ht,rfl⟩ := mem_map.mp hit
      have hf := List.get_mem (F.map (homogeneousComponent 2)) i
      obtain ⟨p,_,eq⟩ := List.mem_map.mp hf
      rw [← eq] at ht
      have deg := homogeneousComponent_isHomogeneous 2 p (mem_support_iff.mp ht)
      apply mem_degSlice.mpr
      change Mono.deg (t : Mono 44) = 2
      simpa only [exp_degree,Finsupp.degree_eq_weight_one,Pi.one_def] using deg
    exact (card_le_card subset).trans_eq (card_degSlice 44 2)
  · have subset : inputColumns44 F ⊆ (range 3).biUnion (degSlice 44) := by
      intro u hu
      obtain ⟨i,_,hit⟩ := mem_biUnion.mp hu
      obtain ⟨t,ht,rfl⟩ := mem_map.mp hit
      exact mem_biUnion.mpr ⟨t.degree,mem_range.mpr (Nat.lt_succ_of_le
        ((le_totalDegree ht).trans (quad _ (List.get_mem ..)))),mem_degSlice.mpr (exp_degree t)⟩
    apply (card_le_card subset).trans (card_biUnion_le.trans ?_)
    simp only [sum_range_succ,sum_range_zero,card_degSlice]
    decide

/-- Cost of the two input matrices at their actual support widths, followed
by the prices of the matrices recorded during this particular run. -/
noncomputable def measured44 {m : MonomialOrder (Fin 44)} {J : Set (Mono 44)}
    (F : List (Poly K 44)) (ls : Charges m K J false) (rs : Charges m K J true) : ℝ :=
  let ω : ℝ := 281/100
  ((inputColumns44 (F.map (homogeneousComponent 2))).card : ℝ) * (F.length : ℝ) ^ (ω-1) +
    ∑ j ∈ range 44, stageMeasured ω (ls (j+3)) +
    ((inputColumns44 F).card : ℝ) * (F.length : ℝ) ^ (ω-1) +
    ∑ j ∈ range 44, stageMeasured ω (rs (j+3))

/-- Starting at 44 quadrics in 44 variables, the conditional model bounds
one coherent learning/replay trace, including both input eliminations. -/
theorem quadratic_trace_price_44 {m : MonomialOrder (Fin 44)} (F : List (Poly K 44))
    (size : F.length = 44) (quad : ∀ f ∈ F, f.totalDegree ≤ 2)
    (reg : RingTheory.Sequence.IsWeaklyRegular (Poly K 44) (F.map (homogeneousComponent 2)))
    (graded : ∀ u v : Exp 44, u.degree < v.degree → m.toSyn u < m.toSyn v)
    (grevlex : ∀ u v : Exp 44, u.degree = v.degree → m.toSyn u < m.toSyn v → dlt u v)
    {h} (trace : LearnedRun m (ResidualEchelon.extract m (F.map (homogeneousComponent 2))) h) :
    let L := ResidualEchelon.extract m (F.map (homogeneousComponent 2))
    let J := homogeneousHeads m (Ideal.span (Set.range L.get))
    SquareStaircase J → ∃ a ls rs,
      PricedReplay m J (Ideal.ofList F) (ResidualEchelon.extract m F) L a h ls rs ∧
      Replayed m (Ideal.ofList F) (ResidualEchelon.extract m F) a h ∧ Matches a h ∧
      measured44 F ls rs ≤ squareModel44 J := by
  intro L J hJ
  obtain ⟨κ,est⟩ := rowEstimates_44 hJ
  obtain ⟨a,ls,rs,hist,replay,M⟩ := quadratic_priced_trace F quad reg graded grevlex trace hJ est
  refine ⟨a,ls,rs,hist,replay,M,le_trans ?_ (square_price_44 hJ ls rs)⟩
  obtain ⟨hTop,hAff⟩ := quadratic_input_widths_44 F quad
  unfold measured44 squareTotal
  simp only [size,Nat.cast_ofNat]
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hTop) (by positivity))
    le_rfl) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hAff) (by positivity))) le_rfl

end F4Support.AffineReturns.SquareReplay
