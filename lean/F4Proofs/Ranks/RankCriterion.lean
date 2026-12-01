import F4Proofs.Ranks.GeneratorRank

namespace F4Support.SquareMQ
open Mono Finset
open scoped Classical
variable {m : ℕ}

def lastString (k : Fin m) (s : Mono m) : ℕ → Mono m
  | 0 => s
  | n+1 => timesVar k (lastString k s n)

theorem string_apply (k : Fin m) (s : Mono m) (n : ℕ) (i : Fin m) :
    lastString k s n i = s i + if i = k then n else 0 := by
  induction n with
  | zero => simp [lastString]
  | succ n ih => simp only [lastString, timesVar, ih]; by_cases he : i = k <;> simp [he, Nat.add_assoc]

theorem string_level {k : Fin m} {s : Mono m} (n : ℕ) (hl : inLevel (k.val+1) s) :
    inLevel (k.val+1) (lastString k s n) := by
  induction n with
  | zero => exact hl
  | succ _ ih => exact level_timesVar ih

theorem string_potential (J : Set (Mono m)) (k : Fin m) (s : Mono m) (n : ℕ) :
    potential J (lastString k s n) (k.val+1) = potential J s (k.val+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (potential_congr J (fun i hi => prefix_timesVar k (lastString k s n) i (by omega))).trans ih

theorem blocked_string {J : Set (Mono m)} (hJ : SquareStaircase J) {k : Fin m}
    {s : Mono m} (hs : s ∉ J) (hl : inLevel (k.val+1) s) (n : ℕ)
    (hin : lastString k s n ∈ J) :
    (prefixSlice J (k.val+1) (lastString k s n).deg).card ≤ potential J s (k.val+1) ∧
    ∀ r : Mono m, r ∉ J → inLevel k.val r → r.deg < (lastString k s n).deg := by
  induction n with
  | zero => exact False.elim (hs hin)
  | succ n ih =>
    let w := lastString k s n
    change timesVar k w ∈ J at hin
    change _ ∧ ∀ r : Mono m, r ∉ J → inLevel k.val r → r.deg < (timesVar k w).deg
    by_cases block : w ∈ J
    · obtain ⟨count, below⟩ := ih block
      have he : prefixSlice J k.val (w.deg+1) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro r hr
        obtain ⟨rd, rs, rl⟩ := mem_prefixSlice.mp hr
        have h := below r rs rl
        change r.deg < w.deg at h
        omega
      have diff := hilbert_prefix_difference hJ k w.deg
      rw [he, card_empty] at diff
      refine ⟨?_, ?_⟩
      · change (prefixSlice J (k.val+1) (timesVar k w).deg).card ≤ _
        rw [deg_timesVar]
        exact le_trans (Nat.sub_eq_zero_iff_le.mp diff.symm) count
      · intro r rs rl
        exact (below r rs rl).trans_le (by rw [deg_timesVar]; exact Nat.le_succ _)
    · have hlev := string_level n hl
      have hg := minimal_of_times_last_mem hJ hlev block hin
      have hnew := level_timesVar hlev
      have hp : 0 < timesVar k w k := by simp [timesVar]
      have bound := (minimal_rank_window hJ hg hnew hp).1
      refine ⟨bound.trans_eq (string_potential J k s (n+1)), ?_⟩
      intro r rs rl
      apply smaller_degree_of_prefix_standard hJ.1 hJ.2.1 hg _ rs rl
      intro free
      exact (Nat.ne_of_gt hp) (free k le_rfl)

theorem restrict_level (j : ℕ) (v : Mono m) : inLevel j (restrictTo j v) :=
  fun i hi => by simp [restrictTo, Nat.not_lt.mpr hi]

theorem restrict_prefix {i j : ℕ} (h : i ≤ j) (v : Mono m) :
    prefixDegree (restrictTo j v) i = prefixDegree v i := by
  rw [← restrict_degree, ← restrict_degree]
  apply congrArg Mono.deg
  funext a
  by_cases hi : a.val < i
  · simp [restrictTo, hi, lt_of_lt_of_le hi h]
  · simp [restrictTo, hi]

theorem restrict_next (k : Fin m) (v : Mono m) :
    restrictTo (k.val+1) v = lastString k (restrictTo k.val v) (v k) := by
  funext i
  rw [string_apply]
  by_cases he : i = k
  · subst i; simp [restrictTo]
  · have ne : i.val ≠ k.val := fun hh => he (Fin.ext hh)
    by_cases hi : i.val < k.val
    · simp [restrictTo, hi, lt_trans hi (Nat.lt_succ_self _), he]
    · have hn : ¬ i.val < k.val+1 := by omega
      simp [restrictTo, hi, hn, he]

/-- Theorem 2(2). A monomial is standard exactly when all its prefixes fit
    into the respective Hilbert rank windows. The inequality also implies
    that each prefix slice is nonempty. -/
theorem standard_iff_rank_windows {J : Set (Mono m)} (hJ : SquareStaircase J) (v : Mono m) :
    v ∉ J ↔ ∀ j, j ≤ m → potential J v j < (prefixSlice J j (prefixDegree v j)).card := by
  constructor
  · intro hs j hj
    let r := restrictTo j v
    have eq : potential J r j = potential J v j :=
      potential_congr J (fun i hi => restrict_prefix (by omega) v)
    rw [← eq, ← restrict_degree, ← rank_eq_potential hJ hj r (restrict_level j v) (standard_restrict hJ hs _)]
    exact rank_lt_card (restrict_level j v) (standard_restrict hJ hs _)
  · intro win
    have h : ∀ j, j ≤ m → restrictTo j v ∉ J := by
      intro j
      induction j with
      | zero =>
        intro _
        have pos : 0 < (standardSlice J 0).card := by rw [hJ.2.2]; simp
        obtain ⟨w, hw⟩ := card_pos.mp pos
        obtain ⟨mem, st⟩ := mem_filter.mp hw
        have d := mem_degSlice.mp mem
        have eq : w = restrictTo 0 v := by
          funext i
          have le : w i ≤ w.deg := Finset.single_le_sum (fun a _ => Nat.zero_le (w a)) (mem_univ i)
          simp [restrictTo]; omega
        exact eq ▸ st
      | succ j ih =>
        intro hj hin
        let k : Fin m := ⟨j, by omega⟩
        have hs := ih (by omega)
        change restrictTo (k.val+1) v ∈ J at hin
        rw [restrict_next] at hin
        have hb := (blocked_string hJ hs (k := k)
          (inLevel_mono (Nat.le_succ _) (restrict_level j v)) _ hin).1
        rw [← restrict_next, restrict_degree] at hb
        have eq : potential J (restrictTo j v) (k.val+1) = potential J v (k.val+1) :=
          potential_congr J (fun i hi => restrict_prefix (by change i < j+1 at hi; omega) v)
        rw [eq] at hb
        exact (Nat.not_lt_of_ge hb) (win _ hj)
    have eq : restrictTo m v = v := funext fun i => by simp [restrictTo, i.isLt]
    exact eq ▸ h m le_rfl

end F4Support.SquareMQ
