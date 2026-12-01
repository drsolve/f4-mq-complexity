import F4Proofs.Width.FiniteWidth
import F4Proofs.Algorithm.F4Columns
import F4Proofs.Finite.Packed.Packed3072
import F4Proofs.Finite.Packed.Packed4224
import F4Proofs.Finite.Packed.Packed4999

namespace F4Support.SquareMQ

/-- Kernel replay of the finite interval between the earlier certificates
and the large-dimensional theorem. -/
theorem checkedPacked_513_4999 : Packed.Checked 513 4999 :=
  Packed.checked513_3072.join (Packed.checked3073_4224.join Packed.checked4225_4999)

/-- At every degree the reachable slice of a square staircase satisfies
the explicit strict bound. -/
theorem width_all {m : ℕ} (hm : 2 ≤ m) {J : Set (Mono m)} (hJ : SquareStaircase J) (d : ℕ) :
    (reachableSlice J d).card < (m+1).choose 2 * 2^m := by
  by_cases small : m ≤ 512
  · exact width_through_512 hm small hJ d
  by_cases large : 5000 ≤ m
  · exact width_large large hJ d
  exact Packed.width_of_check (by omega) hJ (checkedPacked_513_4999 m (by omega) (by omega)) d

/-- The uniform strict form of Conjecture 20 under its staircase hypotheses. -/
theorem squareMQWidth : SquareMQWidth := fun _ hm _ hJ d _ => width_all hm hJ d

/-- A symbolic round satisfying the pair-selection and row-maintenance
conditions of the paper inherits the strict bound on the reachable slice. -/
theorem roundColumns_width {m d : ℕ} (hm : 2 ≤ m) {G : Pairs.GMUpdate m}
    (hJ : SquareStaircase G.J) {C : Finset (Mono m)} (round : RoundColumns G d C) :
    C.card ≤ (reachableSlice G.J d).card ∧ (reachableSlice G.J d).card < (m+1).choose 2 * 2^m :=
  ⟨Finset.card_le_card (roundColumns_subset_reachable round), width_all hm hJ d⟩

end F4Support.SquareMQ
