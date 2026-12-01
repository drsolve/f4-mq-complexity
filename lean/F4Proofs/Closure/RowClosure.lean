import F4Proofs.Closure.Defect

namespace F4Support.SquareMQ
open Mono Finset
open scoped Classical

/-- A lower exponent bound B, indexed by the degree offset after the peak.
    T is the actual mirror threshold with T(0)=0. -/
structure RowDynamics (span : ℕ) (T B : ℕ → ℕ) : Prop where
  zero : B 0 = 0
  below : ∀ a ≤ span, B a ≤ T a
  mono : ∀ x a, x ≤ a → a ≤ span → B x ≤ B a
  move : ∀ y a b, 0 < y → y < a → a ≤ span → b ≤ y →
    B (a-b) ≤ B a - T y + T (y-b)

/-- The exponent bound only has to propagate when the generator and its
    cofactor can together supply the exponent required at the source. -/
structure DivisorRowDynamics (span : ℕ) (T B : ℕ → ℕ) : Prop where
  zero : B 0 = 0
  below : ∀ a ≤ span, B a ≤ T a
  mono : ∀ x a, x ≤ a → a ≤ span → B x ≤ B a
  move : ∀ y a b, 0 < y → y < a → a ≤ span → b ≤ y →
    B a ≤ T y + (a-y) + 2 → B (a-b) ≤ B a - T y + T (y-b)

theorem RowDynamics.divisor {s : ℕ} {T B : ℕ → ℕ} (h : RowDynamics s T B) :
    DivisorRowDynamics s T B :=
  ⟨h.zero, h.below, h.mono, fun y a b hy hya ha hb _ => h.move y a b hy hya ha hb⟩

noncomputable def offsetThreshold {m : ℕ} (J : Set (Mono m)) (i : Fin m) (w : ℕ) :=
  if w = 0 then 0 else thresholdAt J i (cutoff J i.val + w)

private theorem offset_le {m : ℕ} (J : Set (Mono m)) (i : Fin m) (n : ℕ) :
    offsetThreshold J i (n-cutoff J i.val) ≤ thresholdAt J i n := by
  unfold offsetThreshold
  split
  · omega
  · rw [Nat.add_sub_of_le (by omega)]

/-- Induction along the actual reducer transitions. Each row of the
    certificate only refers to two degrees and the drop of the tail. -/
theorem reach_envelope_of_divisor_rows {n d : ℕ} {J : Set (Mono (n+1))}
    (hJ : SquareStaircase J) (hd : 3 ≤ d) (B : Fin (n+1) → ℕ → ℕ)
    (rows : ∀ i : Fin (n+1), i.val+1 < n+1 →
      DivisorRowDynamics (cutoff J (i.val+1)-cutoff J i.val) (offsetThreshold J i) (B i))
    (exceptional : ∀ q g, Reach J d (g+q) → Envelope (cutoff J) 2 (g+q) →
      Minimal J g → 2 ≤ g.deg → g.deg < d → ∀ i : Fin (n+1), i.val+1 < n+1 →
      inLevel (i.val+1) g → 0 < g i →
      let a := prefixDegree (g+q) (i.val+1)-2
      g.deg < a → B i (a-cutoff J i.val) < thresholdAt J i g.deg + (a-g.deg) →
      prefixDegree q i.val ≤ 2)
    {M} (hr : Reach J d M) : Envelope (cutoff J) 2 M := by
  let offset (v : Mono (n+1)) (i : Fin (n+1)) := prefixDegree v (i.val+1)-2-cutoff J i.val
  suffices Envelope (cutoff J) 2 M ∧ ∀ i : Fin (n+1), i.val+1 < n+1 →
      B i (offset M i) ≤ M i from this.1
  induction hr with
  | seed hs =>
    have env := seed_in_envelope hJ hd hs
    refine ⟨env, fun i hi => ?_⟩
    have bound := env (i.val+1) hi
    exact ((rows i hi).below _ (by dsimp [offset]; omega)).trans
      ((offset_le J i _).trans (seed_threshold hJ hd hs i))
  | @step q g t hr hg low high ht ih =>
    obtain ⟨env, old⟩ := ih
    have comp (j : ℕ) (outside : ¬ inLevel j g) : prefixDegree q j ≤ 2 := by
      apply cofactor_of_interior_step hJ hr env hg high _ outside
      intro i hi gl hp _ hard
      have gen := generator_below_threshold hJ hg gl hp
      let a := prefixDegree (g+q) (i.val+1)-2
      by_cases bad : B i (a-cutoff J i.val) < thresholdAt J i g.deg + (a-g.deg)
      · exact exceptional q g hr env hg low high i hi gl hp (by omega) bad
      have budget := (Nat.le_of_not_gt bad).trans (old i hi)
      change _ ≤ g i + q i at budget
      dsimp only [a] at budget
      have add := prefix_add g q (i.val+1)
      rw [prefix_full gl] at add
      have := prefix_at_successor q i
      omega
    have newEnv := compressed_step hJ env ht (fun j _ => comp j)
    refine ⟨newEnv, fun i hi => ?_⟩
    let D := cutoff J i.val
    let j := i.val+1
    let a := offset (g+q) i
    let a' := offset (t+q) i
    have R := rows i hi
    have cap : a ≤ cutoff J j-D := by
      have := env j hi; dsimp [a, offset, D, j] at *; omega
    have cap' : a' ≤ cutoff J j-D := by
      have := newEnv j hi; dsimp [a', offset, D, j] at *; omega
    have start := old i hi
    change B i a ≤ g i+q i at start
    change B i a' ≤ t i+q i
    by_cases eq : t = g
    · subst t; exact start
    have ⟨deg, ord, _⟩ := ht.resolve_left eq
    by_cases gl : inLevel j g
    · have add := prefix_add g q j
      rw [prefix_full gl] at add
      have add' := prefix_add t q j
      have pt : prefixDegree t j ≤ g.deg := by unfold prefixDegree; omega
      have aa : a' ≤ a := by dsimp [a, a', offset]; dsimp [j] at *; omega
      by_cases tl : inLevel j t
      · rw [prefix_full tl] at add'
        have same : a' = a := by dsimp [a, a', offset]; dsimp [j] at *; omega
        have exp := last_exponent_le (k := i) tl gl deg ord
        rw [same]; omega
      have ts := standard_of_tail_outside hJ tl ht eq
      by_cases hp : g i = 0
      · have := R.mono _ _ aa cap; omega
      by_cases small : prefixDegree q j ≤ 2
      · have h := threshold_of_standard_prefix hJ i ts
          (a := prefixDegree (t+q) j - 2) (by change _ ≤ prefixDegree t j; omega)
        exact ((R.below _ cap').trans ((offset_le J i _).trans h)).trans (Nat.le_add_right _ _)
      obtain ⟨w, ws, wl, wd⟩ := cutoff_witnessed hJ i
      have gen := smaller_degree_of_prefix_standard hJ.1 hJ.2.1 hg
        (show ¬ inLevel i.val g from fun h => hp (h i le_rfl)) ws wl
      let y := g.deg-D
      let b := min y (g.deg-prefixDegree t j)
      have dy : D < g.deg := by dsimp [D]; omega
      have hy : 0 < y := by dsimp [y]; omega
      have ya : y < a := by dsimp [y, a, offset, D, j] at *; omega
      have out : a' ≤ a-b := by dsimp [a', a, offset, b, y, j, D] at *; omega
      have head := generator_below_threshold hJ hg gl (Nat.pos_of_ne_zero hp)
      have ty : offsetThreshold J i y = thresholdAt J i g.deg := by
        simp [offsetThreshold, hy.ne', y, D, Nat.add_sub_of_le dy.le]
      have feasible : B i a ≤ offsetThreshold J i y + (a-y) + 2 := by
        rw [ty]
        have qexp := prefix_at_successor q i
        dsimp only [a, offset, D, j, y] at *
        omega
      have step := R.move y a b hy ya cap (min_le_left _ _) feasible
      have bound := (R.mono _ _ out (Nat.sub_le _ _ |>.trans cap)).trans step
      have tail : offsetThreshold J i (y-b) ≤ t i := by
        by_cases z : y-b = 0
        · simp [offsetThreshold, z]
        rw [offsetThreshold, if_neg z]
        apply threshold_of_standard_prefix hJ i ts
        dsimp [y, b, D, j] at *; omega
      rw [ty] at bound
      omega
    · have reset := reset_threshold hJ i gl ht eq (comp j gl)
      exact (R.below _ cap').trans ((offset_le J i _).trans reset)

theorem reach_envelope_of_row_dynamics {n d : ℕ} {J : Set (Mono (n+1))}
    (hJ : SquareStaircase J) (hd : 3 ≤ d) (B : Fin (n+1) → ℕ → ℕ)
    (rows : ∀ i : Fin (n+1), i.val+1 < n+1 →
      RowDynamics (cutoff J (i.val+1)-cutoff J i.val) (offsetThreshold J i) (B i))
    (exceptional : ∀ q g, Reach J d (g+q) → Envelope (cutoff J) 2 (g+q) →
      Minimal J g → 2 ≤ g.deg → g.deg < d → ∀ i : Fin (n+1), i.val+1 < n+1 →
      inLevel (i.val+1) g → 0 < g i →
      let a := prefixDegree (g+q) (i.val+1)-2
      g.deg < a → B i (a-cutoff J i.val) < thresholdAt J i g.deg + (a-g.deg) →
      prefixDegree q i.val ≤ 2)
    {M} (hr : Reach J d M) : Envelope (cutoff J) 2 M :=
  reach_envelope_of_divisor_rows hJ hd B (fun i hi => (rows i hi).divisor) exceptional hr

end F4Support.SquareMQ
