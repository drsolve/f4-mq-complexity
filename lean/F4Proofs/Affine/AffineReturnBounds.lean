import F4Proofs.Affine.AffineFirstFall
import F4Proofs.Overdetermined.Overdetermined
import F4Proofs.Affine.AffineReturnTrace

namespace F4Support.SquareMQ.Over

/-- Assemble the highest-part staircase from the MS conclusion and the
one-extra Hilbert row. This is the ideal in r affine variables. -/
theorem staircase_of_return_layer {r : ℕ} {J : Set (Mono r)}
    (up : Up J) (ar : AlmostRevlex J)
    (hilbert : ∀ d, (standardSlice J d).card = AffineReturns.layer (r+1) d) :
    Staircase (r+1) J := by
  refine ⟨up,ar,fun d => ?_⟩
  rw [hilbert,show r+1-r=1 by omega,one_extra_return_layer]

/-- At a filled affine layer, the number of pairs is r h_e. The same
highest-part staircase separately bounds homogeneous reachability.
The second conjunct applies to the homogeneous closure at degree d. -/
theorem return_pairs_and_homogeneous_width {r e d : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d)
    {J : Set (Mono r)} (hJ : Staircase (r+1) J)
    (old todo : List (Mono r)) (pending : Finset (Mono r × Mono r))
    (above : ∀ p ∈ pending, e+1 < (Pairs.mlcm p.1 p.2).deg)
    (oldHeads : ∀ u ∈ old, u ∈ J ∨ e < u.deg)
    (minimalPresent : ∀ u, Minimal J u → u ∈ old)
    (upperPresent : ∀ m ∈ standardSlice J (e+1), m ∈ old)
    (unique : todo.Nodup) (current : todo.toFinset = standardSlice J e) :
    ((AffineReturns.insertLayer old pending todo).filter fun p =>
      (Pairs.mlcm p.1 p.2).deg = e+1).card = r * AffineReturns.layer (r+1) e ∧
    (reachableSlice J d).card ≤
      (r+1).choose 2 * (r+1).choose (min (d-2) (rowCutoff (r+1) (r-1))) := by
  have rows := (AffineReturns.standard_layer_batch J e hJ.1 old todo pending above
    oldHeads minimalPresent upperPresent unique current).2
  rw [hJ.2.2,show r+1-r=1 by omega,one_extra_return_layer] at rows
  exact ⟨rows,one_extra_bound hr hJ hd⟩

end F4Support.SquareMQ.Over

namespace F4Support.AffineReturns

/-- With an almost-revlex CI staircase for the full homogenized ideal,
standard monomial representatives supply both the Hilbert profile and the
symmetric maps on the certificate pieces. The separate kernel-generation
premise is the second multiplication assertion in the affine CI lemma. -/
theorem hypotheses_of_square_standards {K : Type*} [Field K] {r : ℕ}
    (F : Fin (r+1) → Poly K r) {B : Set (Mono (r+1))} (hB : SquareMQ.SquareStaircase B)
    (basis : ∀ a, Module.Basis (SquareMQ.standardSlice B a) K (piece F a))
    (representatives : ∀ b (low : 2*b ≤ r+1) v,
      liftDegree F (show b ≤ r+1-b by omega) (basis b v) =
        basis (r+1-b) (SquareMQ.symmetricStandards hB low v))
    (generation : ∀ a, (r+1)-(r+1)/2 ≤ a → a < r+1 →
      (⨆ i, (LinearMap.ker (nextZ F a)).map (mulVariable F a i)) =
        LinearMap.ker (nextZ F (a+1))) : ReturnHypotheses F where
  hilbert a := by rw [Module.finrank_eq_card_basis (basis a), Fintype.card_coe, hB.2.2]
  symmetric b low := SquareMQ.reflected_multiplication_bijective hB low
    (basis b) (basis _) _ (representatives b low)
  generate := generation

end F4Support.AffineReturns
