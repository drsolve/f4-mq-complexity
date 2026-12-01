import F4Proofs.Closure.RowCertificate

namespace F4Support.SquareMQ
open Mono

/-- A finite certificate for one prefix Hilbert row. The last comparison is
    the compression needed by a generator whose offset is strictly below a. -/
structure CompressedDivisorRow (span : ℕ) (T B : ℕ → ℕ) : Prop
    extends DivisorRowDynamics span T B where
  compress : ∀ y a, 0 < y → y < a → a ≤ span → T y + (a-y) ≤ B a

/-- Verify a proposed exponent table independently of how it was found. -/
def checkDivisorBounds (ts bs : List ℕ) : Bool :=
  let B := rowEntry bs
  let T := rowEntry ts
  decide (B 0 = 0) && (List.range ts.length).all fun a =>
    decide (B a ≤ T a) &&
    ((List.range (a+1)).all fun x => decide (B x ≤ B a)) &&
    (List.range' 1 (a-1)).all fun y =>
      decide (T y + (a-y) ≤ B a) &&
      (List.range (y+1)).all fun b =>
        decide (B a ≤ T y + (a-y) + 2 → B (a-b) ≤ B a - T y + T (y-b))

theorem checkDivisorBounds_sound {ts bs : List ℕ} {s : ℕ} (len : ts.length = s+1)
    (ok : checkDivisorBounds ts bs = true) :
    CompressedDivisorRow s (rowEntry ts) (rowEntry bs) := by
  simp only [checkDivisorBounds, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Nat.lt_succ_iff, decide_eq_true_eq, len] at ok
  have ys {y a : ℕ} (hy : 0 < y) (hya : y < a) : y ∈ List.range' 1 (a-1) :=
    List.mem_range'.mpr ⟨y-1, by omega, by omega⟩
  exact ⟨⟨ok.1, fun a ha => (ok.2 a ha).1.1,
    fun x a hxa ha => (ok.2 a ha).1.2 x hxa,
    fun y a b hy hya ha hb => ((ok.2 a ha).2 y (ys hy hya)).2 b hb⟩,
    fun y a hy hya ha => ((ok.2 a ha).2 y (ys hy hya)).1⟩

/-- Construct a candidate from right to left. At x=a-b, only divisors
    compatible with the exponent already certified at a constrain B(x). -/
def divisorBounds (ts : List ℕ) : List ℕ :=
  (List.range ts.length).reverse.foldl (fun later x =>
    let initial := min (rowEntry ts x) (later.head?.getD (rowEntry ts x))
    let best := (List.range later.length).foldl (fun v k =>
      let b := k+1
      let a := x+b
      let source := rowEntry later k
      (List.range x).foldl (fun v r =>
        let y := b+r
        if source ≤ rowEntry ts y + (a-y) + 2 then
          min v (source - rowEntry ts y + rowEntry ts r)
        else v) v) initial
    best :: later) []

/-- Each prefix can use its own table, including a previously validated
    unguarded row. The hypothesis only involves integer Hilbert data. -/
def HasDivisorRow (m k : ℕ) : Prop :=
  let ts := dimensionThresholds m k
  ∃ B, CompressedDivisorRow (ts.length-1) (rowEntry ts) B

theorem hasDivisorRow_of_check {m k : ℕ} {bs : List ℕ}
    (ok : checkDivisorBounds (dimensionThresholds m k) bs = true) : HasDivisorRow m k :=
  ⟨_, checkDivisorBounds_sound (by simp [dimensionThresholds, rowThresholds]) ok⟩

theorem hasDivisorRow_of_old_check {m k : ℕ} (ok : checkPrefixRow m k = true) :
    HasDivisorRow m k := by
  let ts := dimensionThresholds m k
  have len : ts.length = (ts.length-1)+1 := by simp [ts, dimensionThresholds, rowThresholds]
  refine ⟨_, (exponentBounds_dynamics ts len rfl).divisor, ?_⟩
  intro y a hy hya ha
  change a ≤ ts.length-1 at ha
  have ma : a ∈ List.range' 2 (ts.length-2) :=
    List.mem_range'.mpr ⟨a-2, by omega, by omega⟩
  have my : y ∈ List.range' 1 (a-1) := List.mem_range'.mpr ⟨y-1, by omega, by omega⟩
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok a ma) y my)

/-- All generator and cofactor conditions follow from divisibility in the
    actual reduction; the numerical premise is uniform in the F4 degree. -/
theorem width_of_divisor_rows {m : ℕ} (hm : 2 ≤ m)
    (checked : ∀ k, 0 < k → k < m → HasDivisorRow m k)
    {J : Set (Mono m)} (hJ : SquareStaircase J) (d : ℕ) (hd : 2 ≤ d) :
    (reachableSlice J d).card < (m+1).choose 2 * 2^m := by
  classical
  obtain _ | n := m
  · omega
  by_cases eq : d = 2
  · subst d; exact width_quadrics J hm
  have cert (i : Fin (n+1)) (hi : i.val+1 < n+1) :
      ∃ B, CompressedDivisorRow (cutoff J (i.val+1)-cutoff J i.val) (offsetThreshold J i) B := by
    obtain ⟨B,R⟩ := checked (n+1-(i.val+1)) (by omega) (by omega)
    obtain ⟨len,val⟩ := threshold_table_spec hJ i hi
    rw [len, Nat.add_sub_cancel] at R
    refine ⟨B, ⟨R.zero, ?_, R.mono, ?_⟩, ?_⟩
    · intro a ha
      rw [← val a ha]
      exact R.below a ha
    · intro y a b hy hya ha hb
      rw [← val y (by omega), ← val (y-b) (by omega)]
      exact R.move y a b hy hya ha hb
    · intro y a hy hya ha
      rw [← val y (by omega)]
      exact R.compress y a hy hya ha
  let B (i : Fin (n+1)) := if hi : i.val+1 < n+1 then (cert i hi).choose else fun _ => 0
  have R (i : Fin (n+1)) (hi : i.val+1 < n+1) :
      CompressedDivisorRow (cutoff J (i.val+1)-cutoff J i.val) (offsetThreshold J i) (B i) := by
    simpa only [B, dif_pos hi] using (cert i hi).choose_spec
  apply width_of_reach_envelope hJ hd
  intro M hr
  apply reach_envelope_of_divisor_rows hJ (by omega) B (fun i hi => (R i hi).toDivisorRowDynamics) _ hr
  intro q g _ env hg _ _ i hi _ hp a hard bad
  obtain ⟨w, ws, wl, wd⟩ := cutoff_witnessed hJ i
  have gen := smaller_degree_of_prefix_standard hJ.1 hJ.2.1 hg
    (show ¬ inLevel i.val g from fun h => (Nat.ne_of_gt hp) (h i le_rfl)) ws wl
  have cap := env (i.val+1) hi
  have bound := (R i hi).compress (g.deg-cutoff J i.val) (a-cutoff J i.val)
    (by omega) (by omega) (by dsimp [a]; omega)
  rw [offsetThreshold, if_neg (by omega), Nat.add_sub_of_le (by omega)] at bound
  omega

/-- Run the independent verifier on the backwards table for every proper
    nonempty prefix of the given dimension. -/
def checkDivisorDimension (m : ℕ) : Bool :=
  (List.range' 1 (m-1)).all fun k =>
    let ts := dimensionThresholds m k
    checkDivisorBounds ts (divisorBounds ts)

theorem width_of_divisor_check {m : ℕ} (hm : 2 ≤ m) (ok : checkDivisorDimension m = true)
    {J : Set (Mono m)} (hJ : SquareStaircase J) (d : ℕ) (hd : 2 ≤ d) :
    (reachableSlice J d).card < (m+1).choose 2 * 2^m := by
  apply width_of_divisor_rows hm _ hJ d hd
  intro k hk hkm
  exact hasDivisorRow_of_check (List.all_eq_true.mp ok k
    (List.mem_range'.mpr ⟨k-1, by omega, by omega⟩))

end F4Support.SquareMQ
