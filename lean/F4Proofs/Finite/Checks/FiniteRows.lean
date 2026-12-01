import F4Proofs.Finite.Checks.RankScan

namespace F4Support.SquareMQ

/-- Positive first differences of a Hilbert row, including its constant term. -/
def positiveDifferences (prev : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if prev < x then (x-prev) :: positiveDifferences x xs else []

private theorem diff_range (H h before : ℕ → ℕ) (stop : ℕ)
    (step : ∀ t, before (t+1) = H t)
    (diff : ∀ t, h t = H t - before t)
    (support : ∀ t, 0 < h t ↔ t < stop)
    (start len : ℕ) (cap : stop ≤ start+len) :
    positiveDifferences (before start) ((List.range' start len).map H) =
      (List.range' start (stop-start)).map h := by
  induction len generalizing start with
  | zero =>
    have eq : stop-start = 0 := by omega
    simp [eq, positiveDifferences]
  | succ len ih =>
    rw [List.range'_succ, List.map_cons, positiveDifferences]
    by_cases lt : start < stop
    · have pos := (support start).mpr lt
      rw [diff] at pos
      rw [if_pos (by omega), show stop-start = (stop-(start+1))+1 by omega,
        List.range'_succ, List.map_cons, diff start]
      congr 1
      simpa only [step] using ih (start+1) (by omega)
    · have zero : h start = 0 := Nat.eq_zero_of_not_pos (fun pos => lt ((support start).mp pos))
      rw [diff] at zero
      simp [if_neg (by omega : ¬ before start < H start), Nat.sub_eq_zero_of_le (by omega : stop ≤ start)]

/-- Reusing the preceding row gives exactly the row used by the rank scan.
The staircase supplies positivity through the cutoff and vanishing after it. -/
theorem positiveDifferences_hilbertRow {m k : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hk : 0 < k) (room : k < m) :
    positiveDifferences 0 (hilbertRow m k) = hilbertRow m (k+1) := by
  let i : Fin m := ⟨m-(k+1),by omega⟩
  let j : Fin m := ⟨i.val+1, by dsimp [i]; omega⟩
  have ord : j.val+k=m := by dsimp [j,i]; omega
  have ord' : i.val+(k+1)=m := by dsimp [i]; omega
  let H := iteratedHilbert m k
  let h := iteratedHilbert m (k+1)
  let before : ℕ → ℕ := fun t => match t with
    | 0 => 0
    | s+1 => H s
  have dif (t : ℕ) : h t = H t - before t := by
    cases t with
    | zero => cases k <;> simp [h,H,before,iteratedHilbert]
    | succ _ => rfl
  have support (t : ℕ) : 0 < h t ↔ t < cutoff J i.val+1 := by
    change 0 < iteratedHilbert m (k+1) t ↔ _
    rw [← prefixHilbert_computed hJ _ _ ord', Finset.card_pos, prefix_nonempty_iff_le_cutoff hJ]
    omega
  have cap : cutoff J i.val ≤ cutoff J j.val :=
    (prefix_nonempty_iff_le_cutoff hJ j _).mp (prefix_nonempty_up_level (Nat.le_succ i.val)
      ((prefix_nonempty_iff_le_cutoff hJ i _).mpr le_rfl))
  rw [hilbertRow_correct hJ j _ ord, hilbertRow_correct hJ i _ ord']
  simp_rw [prefixHilbert_computed hJ k j.val ord, prefixHilbert_computed hJ (k+1) i.val ord']
  simpa only [Nat.sub_zero] using (diff_range H h before (cutoff J i.val+1)
    (fun _ => rfl) dif support 0 (cutoff J j.val+1) (by omega))

/-- The common proof obligation for the two kinds of scan output. -/
def recordedFailure : Sum ℕ T10Alert → Bool
  | .inl _ => false
  | .inr a => recordedAlerts.contains a

theorem recordedFailure_spec (t : Sum ℕ T10Alert) :
    recordedFailure t = true ↔ ∃ a ∈ recordedAlerts, Sum.inr a = t := by
  cases t <;> simp [recordedFailure]

/-- A five-row window. Advancing it computes only one new difference row. -/
def checkRankWindow (m : ℕ) : ℕ → ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _ => true
  | len+1, k, r₀, r₁, r₂, r₃, r₄ =>
    (rankFailuresFromRows m k r₀ r₁ (r₂.length-1) (r₄.length-1)).all recordedFailure &&
      checkRankWindow m len (k+1) r₁ r₂ r₃ r₄ (positiveDifferences 0 r₄)

private theorem checkRankWindow_sound {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (len k : ℕ) (hk : 0 < k) (room : k+len+3 ≤ m)
    (ok : checkRankWindow m len k (hilbertRow m k) (hilbertRow m (k+1))
      (hilbertRow m (k+2)) (hilbertRow m (k+3)) (hilbertRow m (k+4)) = true)
    (j : ℕ) (low : k ≤ j) (high : j < k+len) :
    (rankRowFailures m j).all recordedFailure = true := by
  induction len generalizing k with
  | zero => omega
  | succ len ih =>
    simp only [checkRankWindow,Bool.and_eq_true] at ok
    by_cases eq : j = k
    · subst j; exact ok.1
    · have more : 0 < len := by omega
      have next := ok.2
      rw [positiveDifferences_hilbertRow hJ (by omega) (by omega)] at next
      exact ih (k+1) (by omega) (by omega) next (by omega) (by omega)

/-- By the span bound only orders through m/7 can contribute to L2. -/
def checkFiniteRanks (m : ℕ) : Bool :=
  let r₀ := hilbertRow m 1
  let r₁ := positiveDifferences 0 r₀
  let r₂ := positiveDifferences 0 r₁
  let r₃ := positiveDifferences 0 r₂
  checkRankWindow m (m/7) 1 r₀ r₁ r₂ r₃ (positiveDifferences 0 r₃)

theorem checkFiniteRanks_sound {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hm : 7 ≤ m) (ok : checkFiniteRanks m = true)
    {k : ℕ} (hk : 0 < k) (bound : 7*k ≤ m) {t : Sum ℕ T10Alert} (ht : t ∈ rankRowFailures m k) :
    ∃ a ∈ recordedAlerts, Sum.inr a = t := by
  unfold checkFiniteRanks at ok
  simp only [positiveDifferences_hilbertRow hJ (show 0 < 1 by decide) (by omega : 1 < m),
    positiveDifferences_hilbertRow hJ (show 0 < 2 by decide) (by omega : 2 < m),
    positiveDifferences_hilbertRow hJ (show 0 < 3 by decide) (by omega : 3 < m),
    positiveDifferences_hilbertRow hJ (show 0 < 4 by decide) (by omega : 4 < m),
    Nat.reduceAdd] at ok
  have checked := checkRankWindow_sound hJ (m/7) 1 (by decide) (by omega) ok k
    (by omega) (by omega)
  exact (recordedFailure_spec t).mp (List.all_eq_true.mp checked t ht)

/-- Successful rolling scans throughout an inclusive interval. -/
def RankCheckBlock (lo hi : ℕ) : Prop :=
  ∀ m, lo ≤ m → m ≤ hi → checkFiniteRanks m = true

theorem RankCheckBlock.join {lo mid hi : ℕ} (left : RankCheckBlock lo mid)
    (right : RankCheckBlock (mid+1) hi) : RankCheckBlock lo hi := by
  intro m low high
  by_cases side : m ≤ mid
  · exact left m low side
  · exact right m (by omega) high

end F4Support.SquareMQ
