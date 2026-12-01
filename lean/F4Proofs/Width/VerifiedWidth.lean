import F4Proofs.Ranks.DivisorCertificate
import F4Proofs.Finite.Checks.CheckedDimensions

namespace F4Support.SquareMQ

theorem width_below_two {m : ℕ} (hm : 2 ≤ m) (J : Set (Mono m)) (d : ℕ) (hd : d < 2) :
    (reachableSlice J d).card < (m+1).choose 2 * 2^m := by
  have empty : reachableSlice J d = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨_, hs, _⟩ := reach_below_seed (mem_reachableSlice.mp hv)
    rcases hs with h | ⟨g, _, gd, _, k, _, hp, _⟩
    · omega
    have pos : g k ≤ g.deg := Finset.single_le_sum (fun i _ => Nat.zero_le (g i)) (Finset.mem_univ k)
    omega
  rw [empty, Finset.card_empty]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)

/-- All degrees and all square staircases in dimensions two through 251. -/
theorem width_through_251 {m : ℕ} (lo : 2 ≤ m) (hi : m ≤ 251)
    {J : Set (Mono m)} (hJ : SquareStaircase J) (d : ℕ) :
    (reachableSlice J d).card < (m+1).choose 2 * 2^m := by
  by_cases small : m ≤ 23
  · exact width_through_twenty_three lo small hJ d
  by_cases hd : 2 ≤ d
  · exact width_of_row_check lo (checkedDimensions (by omega) hi) hJ d hd
  exact width_below_two lo J d (by omega)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem checked_later_prefixes_252 (k : ℕ) (hk : k ∈ List.range' 2 250) :
    checkPrefixRow 252 k = true := by
  have blocks (b : ℕ) (hb : b < 25) :
      (List.range' (2+10*b) 10).all (checkPrefixRow 252) = true := by
    interval_cases b <;> decide +kernel
  obtain ⟨r,hr,rfl⟩ := List.mem_range'.mp hk
  apply List.all_eq_true.mp (blocks (r/10) (by omega))
  exact List.mem_range'.mpr ⟨r%10, by omega, by omega⟩

set_option maxRecDepth 16384 in
/-- The single failed comparison in dimension 252 requires prefix degree 123. -/
theorem obstructionDegrees_252 : obstructionDegrees 252 = [123] := by
  have first : prefixObstructions 252 1 = [123] := by decide +kernel
  have empty : (List.range' 2 250).flatMap (prefixObstructions 252) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨k,hk,mem⟩ := List.mem_flatMap.mp he
    rw [no_obstruction_of_row_check (checked_later_prefixes_252 k hk)] at mem
    exact List.not_mem_nil mem
  change (List.range' 1 (250+1)).flatMap (prefixObstructions 252) = _
  rw [List.range'_succ, List.flatMap_cons, first, empty]
  rfl

set_option maxRecDepth 4096 in
theorem width_252_outside_middle {J : Set (Mono 252)} (hJ : SquareStaircase J)
    (d : ℕ) (hd : 2 ≤ d) (outside : d < 123 ∨ 133 < d) :
    (reachableSlice J d).card < (253:ℕ).choose 2 * 2^252 := by
  apply width_of_excluded_degrees (m := 252) (by decide) hJ d hd
  intro e he
  rw [obstructionDegrees_252] at he
  simp only [List.mem_singleton] at he
  omega

set_option maxRecDepth 4096 in
/-- Every exponent table satisfying the scalar propagation rules fails
    compression at the same cell of the penultimate prefix in dimension 252. -/
theorem scalar_obstruction_252 {B : ℕ → ℕ}
    (R : RowDynamics 7 (rowEntry (dimensionThresholds 252 1)) B) :
    B 2 < rowEntry (dimensionThresholds 252 1) 1 + 1 := by
  have values : dimensionThresholds 252 1 = [0,3,5,7,10,12,16,21] := by decide +kernel
  rw [values] at R ⊢
  have le := exponentBounds_greatest _ (by decide) R 2 (by decide)
  exact lt_of_le_of_lt le (by decide +kernel)

set_option maxRecDepth 16384 in
/-- The divisor guard closes the previously exceptional row at all degrees. -/
theorem width_252 {J : Set (Mono 252)} (hJ : SquareStaircase J) (d : ℕ) :
    (reachableSlice J d).card < (253:ℕ).choose 2 * 2^252 := by
  by_cases hd : 2 ≤ d
  · apply width_of_divisor_rows (m := 252) (by decide) _ hJ d hd
    intro k hk small
    by_cases first : k = 1
    · subst k
      apply hasDivisorRow_of_check (bs := divisorBounds (dimensionThresholds 252 1))
      decide +kernel
    · exact hasDivisorRow_of_old_check (checked_later_prefixes_252 k
        (List.mem_range'.mpr ⟨k-2, by omega, by omega⟩))
  · exact width_below_two (by decide) J d (by omega)

set_option maxRecDepth 4096 in
theorem width_through_252 {m : ℕ} (lo : 2 ≤ m) (hi : m ≤ 252)
    {J : Set (Mono m)} (hJ : SquareStaircase J) (d : ℕ) :
    (reachableSlice J d).card < (m+1).choose 2 * 2^m := by
  by_cases eq : m = 252
  · subst m; exact width_252 hJ d
  · exact width_through_251 lo (by omega) hJ d

set_option maxRecDepth 16384 in
/-- Five feasible moves obstruct every exponent-only divisor table for
    k=1 in dimension 724. This is a limitation of the certificate. -/
theorem no_divisor_row_724 : ¬ HasDivisorRow 724 1 := by
  have values : dimensionThresholds 724 1 = [0,1,4,6,8,10,13,15,18,20,24,27,32,39] := by
    decide +kernel
  rintro ⟨B,R⟩
  rw [values] at R
  have update {u v g t bound : ℕ} (step : u ≤ v-g+t) (cap : v ≤ bound) :
      u ≤ bound-g+t := step.trans (Nat.add_le_add_right (Nat.sub_le_sub_right cap g) t)
  have c9 : B 9 ≤ 20 := R.below 9 (by decide)
  have c8 : B 8 ≤ 17 := update (g := 18) (t := 15)
    (R.move 8 9 1 (by decide) (by decide) (by decide) (by decide) (c9.trans (by decide))) c9
  have c7 : B 7 ≤ 14 := update (g := 13) (t := 10)
    (R.move 6 8 1 (by decide) (by decide) (by decide) (by decide) c8) c8
  have c6 : B 6 ≤ 11 := update (g := 13) (t := 10)
    (R.move 6 7 1 (by decide) (by decide) (by decide) (by decide) (c7.trans (by decide))) c7
  have c4 : B 4 ≤ 6 := update (g := 6) (t := 1)
    (R.move 3 6 2 (by decide) (by decide) (by decide) (by decide) c6) c6
  have c2 : B 2 ≤ 1 := update (g := 6) (t := 1)
    (R.move 3 4 2 (by decide) (by decide) (by decide) (by decide) (c4.trans (by decide))) c4
  exact (by decide : ¬ 2 ≤ 1) ((R.compress 1 2 (by decide) (by decide) (by decide)).trans c2)

end F4Support.SquareMQ
