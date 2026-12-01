import F4Proofs.Width.UniformWidth
import F4Proofs.Finite.Checks.RankScan100
import F4Proofs.Overdetermined.OverRestriction

namespace F4Support.SquareMQ.Over

open Mono Finset
open scoped Classical

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem block101 : Packed.Checked 101 132 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block133 : Packed.Checked 133 164 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block165 : Packed.Checked 165 196 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block197 : Packed.Checked 197 228 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block229 : Packed.Checked 229 260 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block261 : Packed.Checked 261 292 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block293 : Packed.Checked 293 324 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block325 : Packed.Checked 325 356 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block357 : Packed.Checked 357 388 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block389 : Packed.Checked 389 420 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block421 : Packed.Checked 421 452 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block453 : Packed.Checked 453 484 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem block485 : Packed.Checked 485 512 := by
  intro m lo hi
  interval_cases m <;> decide +kernel

private theorem through512 : Packed.Checked 101 512 :=
  block101.join (block133.join (block165.join (block197.join (block229.join (block261.join (block293.join (block325.join (block357.join (block389.join (block421.join (block453.join (block485))))))))))))

/-- Every reachable square monomial satisfies the prefix bounds, including
the small dimensions where a cardinality bound alone would not suffice. -/
theorem square_envelope {s d : ℕ} {A : Set (Mono s)} (hA : SquareStaircase A)
    {v : Mono s} (hr : Reach A d v) (hd : 2 ≤ d) : Envelope (cutoff A) 2 v := by
  obtain _ | n := s
  · exact fun j hj => (Nat.not_lt_zero j hj).elim
  by_cases quad : d=2
  · intro j _
    have := reach_degree hr
    have le : prefixDegree v j ≤ v.deg := Nat.sub_le _ _
    omega
  classical
  have rows (i : Fin (n+1)) : ∃ κ : ℕ → ℝ, i.val+1<n+1 →
      cutoff A i.val+2 ≤ cutoff A (i.val+1) →
      MirrorSamples (cutoff A i.val) (cutoff A (i.val+1)) (thresholdAt A i) κ ∧ ExceptionalRanks A i κ := by
    by_cases hi : i.val+1<n+1
    · let k := n+1-(i.val+1)
      have hk : 0<k := by dsimp [k]; omega
      have ord : i.val+1+k=n+1 := by dsimp [k]; omega
      obtain ⟨r,R⟩ := mirrorRoots_exist (n+1) k
      obtain ⟨p,P⟩ := smoothHeight_peak R hk
      refine ⟨_,fun _ span => ⟨actual_mirror_samples hA i hi ord span R hk P
        (mirrorDisplacement_strictConvex hA i hk ord span R P),?_⟩⟩
      by_cases small : n+1 ≤ 100
      · exact exceptionalRanks_through_100 hA small i hi span _
      by_cases large : 5000 ≤ n+1
      · exact exceptionalRanks_large hA i hk ord large span R P
      apply Packed.ranks_of_check (by omega) hA _ i hk ord span R P
      by_cases mid : n+1 ≤ 512
      · exact through512 _ (by omega) mid
      · exact checkedPacked_513_4999 _ (by omega) (by omega)
    · exact ⟨fun _ => 0,fun yes => (hi yes).elim⟩
  choose κ ok using rows
  exact (reach_witnessEnvelope hA ok (by omega) hr).2.2.1

/-- Transfer the square theorem one monomial at a time, retaining every
prefix bound in the smaller ring. -/
theorem reach_envelope {m s d : ℕ} (hm : m ≤ s) {A : Set (Mono s)} (hA : SquareStaircase A)
    {v : Mono m} (hr : Reach (restrictIdeal hm A) d v) (hd : 2 ≤ d) :
    Envelope (cutoff A) 2 v := by
  intro j hj
  have bound := square_envelope hA (extend_reach hm hr) hd j (by omega)
  simpa [prefixDegree,extend_deg,extend_suffix] using bound

end F4Support.SquareMQ.Over
