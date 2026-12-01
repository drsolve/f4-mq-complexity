import F4Proofs.Closure.RowDynamics
import F4Proofs.Hilbert.HilbertRows

namespace F4Support.SquareMQ
open Mono Finset
open scoped Classical

private theorem positiveRange {y a : ℕ} (hy : 0 < y) (ha : y < a) :
    y ∈ List.range' 1 (a-1) :=
  List.mem_range'.2 ⟨y-1, by omega, by omega⟩

private theorem threshold_entry {m : ℕ} {J : Set (Mono m)} (i : Fin m)
    {U : ℕ} {row : List ℕ}
    (values : row = (List.range' 0 (U+1)).map (fun e => (prefixSlice J (i.val+1) e).card))
    {e : ℕ} (he : e ≤ U) :
    e-row.findIdx (fun h => row[e]?.getD 0 ≤ h) = thresholdAt J i e := by
  subst row
  have pe : mirrorIndex J i e ≤ e := Nat.find_min' _ le_rfl
  have hit := height_at_mirror J i e
  have earlier (r : ℕ) (hr : r < mirrorIndex J i e) :
      (prefixSlice J (i.val+1) r).card < (prefixSlice J (i.val+1) e).card := by
    by_contra! cmp
    have bound : mirrorIndex J i e ≤ r := Nat.find_min' _ cmp
    omega
  have reach : e < U+1 := by omega
  unfold thresholdAt
  apply congrArg (e-·)
  apply (List.findIdx_eq (by simp; omega)).2
  simpa [List.getElem?_map, List.getElem?_range' reach] using And.intro hit earlier

/-- The integer table uses the codimension k=m-i-1 of the prefix ending at i. -/
def rowLowerBound (m i : ℕ) :=
  rowEntry (exponentBounds (dimensionThresholds m (m-(i+1))))

theorem threshold_table_spec {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) (hi : i.val+1 < m) :
    let ts := dimensionThresholds m (m-(i.val+1))
    let span := cutoff J (i.val+1)-cutoff J i.val
    ts.length = span+1 ∧ ∀ w ≤ span, rowEntry ts w = offsetThreshold J i w := by
  let k := m-(i.val+1)
  let D := cutoff J i.val
  let U := cutoff J (i.val+1)
  have values := hilbertRow_correct hJ (⟨i.val+1,hi⟩ : Fin m) k (by dsimp [k]; omega)
  change hilbertRow m k = (List.range' 0 (U+1)).map _ at values
  have len : (hilbertRow m k).length = U+1 := by simp [values]
  have lower := hilbertRow_correct hJ i (k+1) (by dsimp [k]; omega)
  have len' : (hilbertRow m (k+1)).length = D+1 := by simp [lower, D]
  change (dimensionThresholds m k).length = U-D+1 ∧ _
  change _ ∧ ∀ w ≤ U-D, rowEntry (dimensionThresholds m k) w = offsetThreshold J i w
  simp only [dimensionThresholds, len, len', Nat.add_sub_cancel]
  refine ⟨by simp [rowThresholds], ?_⟩
  intro w hw
  cases w with
  | zero => rfl
  | succ w =>
    have lt : w < U-D := by omega
    have he : D+(w+1) ≤ U := by omega
    simpa [rowEntry, rowThresholds, List.getElem?_map, List.getElem?_range' lt,
      offsetThreshold, Nat.add_comm 1 w] using threshold_entry i values he

private theorem actual_row_dynamics {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) (hi : i.val+1 < m) :
    RowDynamics (cutoff J (i.val+1)-cutoff J i.val) (offsetThreshold J i)
      (rowLowerBound m i.val) := by
  obtain ⟨len,val⟩ := threshold_table_spec hJ i hi
  have R := exponentBounds_dynamics _ len rfl
  refine ⟨R.zero, ?_, R.mono, ?_⟩
  · intro a ha
    rw [← val a ha]
    exact R.below a ha
  · intro y a b hy hya ha hb
    rw [← val y (by omega), ← val (y-b) (by omega)]
    exact R.move y a b hy hya ha hb

/-- Only a failed compression comparison in the numerical table needs the
    manuscript's one-unit defect estimate. All other cells and all updates
    of the table bound have unconditional proofs. -/
def ExceptionalCellDefect {m : ℕ} (J : Set (Mono m)) (d : ℕ) : Prop :=
  ∀ q g, Reach J d (g+q) → Envelope (cutoff J) 2 (g+q) → Minimal J g →
    2 ≤ g.deg → g.deg < d → ∀ i : Fin m, i.val+1 < m →
    inLevel (i.val+1) g → 0 < g i →
    let a := prefixDegree (g+q) (i.val+1)-2
    g.deg < a → rowLowerBound m i.val (a-cutoff J i.val) < thresholdAt J i g.deg + (a-g.deg) →
    thresholdAt J i a ≤ (g+q) i + 1

theorem width_of_exceptional_cells {m : ℕ} (hm : 2 ≤ m) {J : Set (Mono m)}
    (hJ : SquareStaircase J) (d : ℕ) (hd : 2 ≤ d) (cells : ExceptionalCellDefect J d) :
    (reachableSlice J d).card < (m+1).choose 2 * 2^m := by
  obtain _ | n := m
  · omega
  by_cases eq : d = 2
  · subst d; exact width_quadrics J hm
  apply width_of_reach_envelope hJ hd
  intro M hr
  apply reach_envelope_of_row_dynamics hJ (by omega) (fun i => rowLowerBound _ i.val)
    (actual_row_dynamics hJ) _ hr
  intro q g reach env hg lo hi i interior gl hp a hard bad
  have defect := cells q g reach env hg lo hi i interior gl hp hard bad
  obtain ⟨w, ws, wl, wd⟩ := cutoff_witnessed hJ i
  have gen := smaller_degree_of_prefix_standard hJ.1 hJ.2.1 hg
    (show ¬ inLevel i.val g from fun h => (Nat.ne_of_gt hp) (h i le_rfl)) ws wl
  have cap := env (i.val+1) interior
  apply compress_from_threshold hJ hg gl hp (by dsimp [a] at hard; omega) _ defect
  exact threshold_rise hJ i (by omega) hard.le ((prefix_nonempty_iff_le_cutoff hJ
    ⟨i.val+1,interior⟩ _).2 (by change _ ≤ cutoff J (i.val+1); omega))

def prefixObstructions (m k : ℕ) : List ℕ :=
  let ts := dimensionThresholds m k
  let bs := exponentBounds ts
  let D := (hilbertRow m (k+1)).length-1
  ((List.range' 2 (ts.length-2)).filter fun a =>
    (List.range' 1 (a-1)).any fun y => rowEntry bs a < rowEntry ts y + (a-y)).map
    fun a => D+a+2

/-- Total prefix degrees at which the compression comparison can fail.
    Repetitions are harmless when several offsets give the same degree. -/
def obstructionDegrees (m : ℕ) := (List.range' 1 (m-1)).flatMap (prefixObstructions m)

theorem no_obstruction_of_row_check {m k : ℕ} (check : checkPrefixRow m k = true) :
    prefixObstructions m k = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨a, ha, _⟩ := List.mem_map.mp he
  obtain ⟨mem, bad⟩ := List.mem_filter.mp ha
  obtain ⟨y, hy, fail⟩ := List.any_eq_true.mp bad
  have ok := List.all_eq_true.mp (List.all_eq_true.mp check _ mem) y hy
  exact Nat.not_lt_of_ge (of_decide_eq_true ok) (of_decide_eq_true fail)

private theorem exceptional_offset {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    {g q : Mono m} (env : Envelope (cutoff J) 2 (g+q)) (hg : Minimal J g)
    (i : Fin m) (hi : i.val+1 < m) (hp : 0 < g i)
    (hard : g.deg < prefixDegree (g+q) (i.val+1)-2)
    (bad : rowLowerBound m i.val (prefixDegree (g+q) (i.val+1)-2-cutoff J i.val) <
      thresholdAt J i g.deg + (prefixDegree (g+q) (i.val+1)-2-g.deg)) :
    let k := m-(i.val+1)
    let D := cutoff J i.val
    let a := prefixDegree (g+q) (i.val+1)-2-D
    let y := g.deg-D
    k ∈ List.range' 1 (m-1) ∧ a ∈ List.range' 2 ((dimensionThresholds m k).length-2) ∧
    y ∈ List.range' 1 (a-1) ∧
    rowLowerBound m i.val a < rowEntry (dimensionThresholds m k) y + (a-y) := by
  obtain ⟨w, ws, wl, wd⟩ := cutoff_witnessed hJ i
  have gen := smaller_degree_of_prefix_standard hJ.1 hJ.2.1 hg
    (show ¬ inLevel i.val g from fun h => (Nat.ne_of_gt hp) (h i le_rfl)) ws wl
  obtain ⟨len,val⟩ := threshold_table_spec hJ i hi
  have cap := env (i.val+1) hi
  dsimp only
  refine ⟨positiveRange (by omega) (by omega), List.mem_range'.2 ⟨prefixDegree (g+q) (i.val+1)-2-cutoff J i.val-2, ?_, ?_⟩,
    positiveRange (by omega) (by omega), ?_⟩
  · omega
  · omega
  · rw [val _ (by omega), offsetThreshold, if_neg (by omega), Nat.add_sub_of_le (by omega)]
    omega

/-- An integer certificate in one dimension implies the strict bound at
    every degree for every ideal with the square staircase hypotheses. -/
theorem width_of_row_check {m : ℕ} (hm : 2 ≤ m) (check : checkDimension m = true)
    {J : Set (Mono m)} (hJ : SquareStaircase J) (d : ℕ) (hd : 2 ≤ d) :
    (reachableSlice J d).card < (m+1).choose 2 * 2^m := by
  apply width_of_exceptional_cells hm hJ d hd
  intro q g _ env hg _ _ i hi _ hp a hard bad
  obtain ⟨hk,ha,hy,fail⟩ := exceptional_offset hJ env hg i hi hp hard bad
  have le := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp check _ hk) _ ha) _ hy)
  exact False.elim (Nat.not_lt_of_ge le fail)

/-- Even a dimension with failed comparisons satisfies the strict bound at
    every degree for which no failed prefix degree can occur. -/
theorem width_of_excluded_degrees {m : ℕ} (hm : 2 ≤ m) {J : Set (Mono m)}
    (hJ : SquareStaircase J) (d : ℕ) (hd : 2 ≤ d)
    (excluded : ∀ e ∈ obstructionDegrees m, d < e + (2*(d-2)-m)) :
    (reachableSlice J d).card < (m+1).choose 2 * 2^m := by
  obtain _ | n := m
  · omega
  apply width_of_exceptional_cells hm hJ d hd
  intro q g hr env hg _ _ i hi _ hp a hard bad
  obtain ⟨hk,ha,hy,fail⟩ := exceptional_offset hJ env hg i hi hp hard bad
  let k := n+1-(i.val+1)
  have lower := hilbertRow_correct hJ i (k+1) (by dsimp [k]; omega)
  have len : (hilbertRow (n+1) (k+1)).length = cutoff J i.val+1 := by simp [lower]
  have member : prefixDegree (g+q) (i.val+1) ∈ obstructionDegrees (n+1) := by
    apply List.mem_flatMap.mpr
    refine ⟨k, hk, List.mem_map.mpr ⟨a-cutoff J i.val, List.mem_filter.mpr ⟨ha, ?_⟩, ?_⟩⟩
    · exact List.any_eq_true.mpr ⟨_, hy, decide_eq_true fail⟩
    · rw [len]
      have := List.mem_range'.mp ha
      obtain ⟨u,_,eq⟩ := this
      dsimp [a] at *; omega
  have wrong := excluded _ member
  have power := reach_last_power hJ hr
  have last := (g+q).suffix_succ (Nat.lt_succ_self n)
  have le := (g+q).suffix_anti (show i.val+1 ≤ n by omega)
  have lastEq : (⟨n,Nat.lt_succ_self n⟩ : Fin (n+1)) = Fin.last n := Fin.ext rfl
  rw [lastEq] at last
  have dg := reach_degree hr
  have cap := (g+q).suffix_le_deg (i.val+1)
  unfold prefixDegree at wrong
  omega

end F4Support.SquareMQ
