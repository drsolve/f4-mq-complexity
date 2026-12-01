import F4Proofs.Closure.RowCheck
import F4Proofs.Closure.RowClosure

namespace F4Support.SquareMQ

private theorem fold_le {α : Type} (xs : List α) {f : ℕ → α → ℕ}
    (dec : ∀ n a, f n a ≤ n) (n : ℕ) : xs.foldl f n ≤ n := by
  induction xs generalizing n with
  | nil => rfl
  | cons a xs ih => exact (ih _).trans (dec n a)

private theorem fold_le_at {α : Type} {xs : List α} {f : ℕ → α → ℕ}
    (dec : ∀ n a, f n a ≤ n) {a : α} (ha : a ∈ xs) {v : ℕ}
    (atA : ∀ n, f n a ≤ v) (n : ℕ) : xs.foldl f n ≤ v := by
  induction xs generalizing n with
  | nil => simp at ha
  | cons b xs ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · exact (fold_le xs dec _).trans (atA n)
    · exact ih h _

private theorem preceding_le (ts later : List ℕ) (x : ℕ) :
    precedingBound ts later x ≤ min (rowEntry ts x) (later.head?.getD (rowEntry ts x)) :=
  fold_le _ (fun _ _ => fold_le _ (fun _ _ => Nat.min_le_left _ _) _) _

private theorem preceding_move (ts later : List ℕ) {x b y : ℕ}
    (hb : 0 < b) (hl : b ≤ later.length) (hy : b ≤ y) (ha : y < x+b) :
    precedingBound ts later x ≤ rowEntry later (b-1) - rowEntry ts y + rowEntry ts (y-b) := by
  unfold precedingBound
  apply fold_le_at (fun _ _ => fold_le _ (fun _ _ => Nat.min_le_left _ _) _)
    (a := b-1) (List.mem_range.mpr (by omega))
  intro n
  apply fold_le_at (fun _ _ => Nat.min_le_left _ _) (a := y-b) (List.mem_range.mpr (by omega))
  intro n
  apply (Nat.min_le_right _ _).trans
  rw [show b-1+1 = b by omega, Nat.add_sub_of_le hy]

private def boundsFrom (ts : List ℕ) (x n : ℕ) :=
  (List.range' x n).reverse.foldl (fun later a => precedingBound ts later a :: later) []

private theorem boundsFrom_succ (ts : List ℕ) (x n : ℕ) :
    boundsFrom ts x (n+1) = precedingBound ts (boundsFrom ts (x+1) n) x :: boundsFrom ts (x+1) n := by
  simp [boundsFrom, List.range'_succ]

private theorem boundsFrom_length (ts : List ℕ) (n x : ℕ) : (boundsFrom ts x n).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [boundsFrom_succ, ih]

private theorem entry_succ (v : ℕ) (vs : List ℕ) (u : ℕ) :
    rowEntry (v::vs) (u+1) = rowEntry vs u := rfl

/-- Properties of the suffix starting at absolute offset x. The variables
    u and a index the suffix, while y indexes the full threshold row. -/
private theorem boundsFrom_sound (ts : List ℕ) (n x : ℕ) :
    let B := rowEntry (boundsFrom ts x n)
    (∀ u < n, B u ≤ rowEntry ts (x+u)) ∧
    (∀ u a, u ≤ a → a < n → B u ≤ B a) ∧
    (∀ a y b, a < n → y < x+a → b ≤ y → b ≤ a →
      B (a-b) ≤ B a - rowEntry ts y + rowEntry ts (y-b)) := by
  induction n generalizing x with
  | zero => exact ⟨by omega, by omega, by omega⟩
  | succ n ih =>
    dsimp only
    rw [boundsFrom_succ]
    let later := boundsFrom ts (x+1) n
    let v := precedingBound ts later x
    obtain ⟨below, mono, move⟩ := ih (x+1)
    have first := preceding_le ts later x
    have after (a : ℕ) (ha : a < n) : v ≤ rowEntry later a := by
      have len : later.length = n := boundsFrom_length _ _ _
      have eq : later.head?.getD (rowEntry ts x) = rowEntry later 0 := by
        cases e : later with
        | nil => rw [e] at len; simp at len; omega
        | cons => rfl
      rw [eq] at first
      exact (first.trans (Nat.min_le_right _ _)).trans (mono 0 a (by omega) ha)
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      cases u with
      | zero => exact first.trans (Nat.min_le_left _ _)
      | succ u =>
        simpa [entry_succ, Nat.add_assoc, Nat.add_comm 1 u] using below u (by omega)
    · intro u a hua ha
      cases a with
      | zero => have : u = 0 := by omega
                subst u; rfl
      | succ a =>
        cases u with
        | zero => exact after a (by omega)
        | succ u => exact mono u a (by omega) (by omega)
    · intro a y b ha hy hb hba
      by_cases zero : b = 0
      · subst b; simp; omega
      by_cases all : b = a
      · subst a
        rw [Nat.sub_self]
        have le := preceding_move ts later (x := x) (b := b) (y := y)
          (by omega) (by rw [show later.length = n from boundsFrom_length _ _ _]; omega) hb hy
        obtain _ | b := b
        · omega
        exact le
      obtain _ | a := a
      · omega
      have eq : a+1-b = (a-b)+1 := by omega
      rw [eq, entry_succ, entry_succ]
      exact move a y b (by omega) (by omega) hb (by omega)

/-- For any threshold row starting at zero, generating the table enforces
    all the propagation inequalities. Only compression can fail. -/
theorem exponentBounds_dynamics (ts : List ℕ) {span : ℕ}
    (len : ts.length = span+1) (zero : rowEntry ts 0 = 0) :
    RowDynamics span (rowEntry ts) (rowEntry (exponentBounds ts)) := by
  have eq : exponentBounds ts = boundsFrom ts 0 ts.length := by
    simp [exponentBounds, boundsFrom, List.range_eq_range']
  rw [eq]
  obtain ⟨below, mono, move⟩ := boundsFrom_sound ts ts.length 0
  simp only [Nat.zero_add] at below move
  exact ⟨Nat.eq_zero_of_le_zero (by simpa only [zero] using below 0 (by omega)), fun u hu => below _ (by omega),
    fun u a hua ha => mono _ _ hua (by omega),
    fun y a b _ hya ha hb => move a y b (by omega) hya hb (by omega)⟩

private theorem le_fold {α : Type} {xs : List α} {f : ℕ → α → ℕ} {v n : ℕ}
    (start : v ≤ n) (step : ∀ a ∈ xs, ∀ s, v ≤ s → v ≤ f s a) : v ≤ xs.foldl f n := by
  induction xs generalizing n with
  | nil => exact start
  | cons a xs ih =>
    exact ih (step a (by simp) n start) (fun b hb => step b (List.mem_cons_of_mem _ hb))

/-- The backwards recursion produces the greatest lower-bound table allowed
    by all four row dynamics inequalities. -/
theorem exponentBounds_greatest (ts : List ℕ) {span : ℕ} (len : ts.length = span+1)
    {B : ℕ → ℕ} (R : RowDynamics span (rowEntry ts) B) (a : ℕ) (ha : a ≤ span) :
    B a ≤ rowEntry (exponentBounds ts) a := by
  have suffix (n x : ℕ) (total : x+n = ts.length) (u : ℕ) (hu : u < n) :
      B (x+u) ≤ rowEntry (boundsFrom ts x n) u := by
    induction n generalizing x u with
    | zero => omega
    | succ n ih =>
      rw [boundsFrom_succ]
      have tail := ih (x+1) (by omega)
      cases u with
      | succ u =>
        simpa [entry_succ, Nat.add_assoc, Nat.add_comm 1 u] using tail u (by omega)
      | zero =>
        let later := boundsFrom ts (x+1) n
        change B x ≤ precedingBound ts later x
        have length : later.length = n := boundsFrom_length _ _ _
        have first : B x ≤ rowEntry ts x := R.below _ (by omega)
        unfold precedingBound
        apply le_fold
        · apply Nat.le_min.mpr
          refine ⟨first, ?_⟩
          cases h : later with
          | nil => exact first
          | cons v vs =>
            have next : B (x+1) ≤ rowEntry later 0 := by
              exact tail 0 (by rw [h] at length; simp at length; omega)
            have hx : x+1 ≤ span := by rw [h] at length; simp at length; omega
            exact (R.mono _ _ (by omega) hx).trans (h ▸ next : B (x+1) ≤ rowEntry (v::vs) 0)
        · intro k hk best good
          have hk' := List.mem_range.mp hk
          apply le_fold good
          intro r hr v prev
          apply Nat.le_min.mpr
          refine ⟨prev, ?_⟩
          have hr' := List.mem_range.mp hr
          let b := k+1
          let y := b+r
          let source := x+b
          have m := R.move y source b (by dsimp [y,b]; omega) (by dsimp [source,y]; omega)
            (by dsimp [source,b]; omega) (by dsimp [y]; omega)
          rw [show source-b = x by dsimp [source]; omega] at m
          have cap : B source ≤ rowEntry later k := by
            simpa [source,b,Nat.add_assoc,Nat.add_comm 1 k] using tail k (by omega)
          exact m.trans (Nat.add_le_add_right (Nat.sub_le_sub_right cap _) _)
  simpa [exponentBounds, boundsFrom, List.range_eq_range'] using
    suffix ts.length 0 (by omega) a (by omega)

end F4Support.SquareMQ
