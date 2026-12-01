import F4Proofs.Foundations.Counts
import Mathlib.Tactic.IntervalCases

namespace F4Support.SquareMQ

open Mono
open scoped Classical

variable {m : ℕ}

/-- Minimality in the divisibility order on exponent vectors. -/
def Minimal (J : Set (Mono m)) (g : Mono m) : Prop :=
  g ∈ J ∧ ∀ w ∈ J, w ≤ g → w = g

def AlmostRevlex (J : Set (Mono m)) : Prop :=
  ∀ g, Minimal J g → ∀ w, w.deg = g.deg → dlt g w → w ∈ J

noncomputable def standardSlice (J : Set (Mono m)) (d : ℕ) : Finset (Mono m) :=
  (degSlice m d).filter (fun w => w ∉ J)

def SquareStaircase (J : Set (Mono m)) : Prop :=
  (∀ g ∈ J, ∀ w, g ≤ w → w ∈ J) ∧ AlmostRevlex J ∧
  ∀ d, (standardSlice J d).card = m.choose d

def Seed (J : Set (Mono m)) (d : ℕ) (M : Mono m) : Prop :=
  (d = 2 ∧ M.deg = d) ∨
  ∃ g, Minimal J g ∧ g.deg + 1 = d ∧ ∃ i k : Fin m,
    i < k ∧ 0 < g k ∧ M = fun j => g j + if j = i then 1 else 0

def Tail (J : Set (Mono m)) (g t : Mono m) : Prop :=
  t = g ∨ (t.deg = g.deg ∧ dlt t g ∧ (t ∉ J ∨ Minimal J t))

/-- The two sums encode a shared cofactor. This includes every divisor choice. -/
inductive Reach (J : Set (Mono m)) (d : ℕ) : Mono m → Prop where
  | seed {M} : Seed J d M → Reach J d M
  | step {q g t : Mono m} : Reach J d (g + q) → Minimal J g →
      2 ≤ g.deg → g.deg < d → Tail J g t → Reach J d (t + q)

theorem reach_least {J : Set (Mono m)} {d : ℕ} {P : Mono m → Prop}
    (seed : ∀ M, Seed J d M → P M)
    (step : ∀ q g t, P (g + q) → Minimal J g → 2 ≤ g.deg → g.deg < d →
      Tail J g t → P (t + q)) {M} (h : Reach J d M) : P M := by
  induction h with
  | seed hs => exact seed _ hs
  | step _ hg hlo hhi ht ih => exact step _ _ _ ih hg hlo hhi ht

private theorem degree_add (a b : Mono m) : (a + b).deg = a.deg + b.deg := by
  simp [Mono.deg, Finset.sum_add_distrib]

theorem reach_degree {J : Set (Mono m)} {d : ℕ} {M} (h : Reach J d M) :
    M.deg = d := by
  induction h with
  | seed hs =>
    rcases hs with h | ⟨g, _, hd, i, _, _, _, rfl⟩
    · exact h.2
    · simpa only [F4Support.deg_add_single] using hd
  | step _ _ _ _ ht ih =>
    obtain rfl | ⟨hd, _, _⟩ := ht
    · exact ih
    · simpa only [degree_add, hd] using (show _ = d from ih)

theorem reach_below_seed {J : Set (Mono m)} {d : ℕ} {M} (h : Reach J d M) :
    ∃ L, Seed J d L ∧ dle M L := by
  induction h with
  | seed hs => exact ⟨_, hs, dle_refl _⟩
  | @step q g t _ _ _ _ ht ih =>
    obtain ⟨L, hs, hL⟩ := ih
    refine ⟨L, hs, dle_trans ?_ hL⟩
    apply (dle_add_iff (v := q)).2
    rcases ht with rfl | ⟨_, hlt, _⟩
    · exact dle_refl _
    · exact Or.inl hlt

noncomputable def reachableSlice (J : Set (Mono m)) (d : ℕ) : Finset (Mono m) :=
  (degSlice m d).filter (Reach J d)

theorem mem_reachableSlice {J : Set (Mono m)} {d : ℕ} {M : Mono m} :
    M ∈ reachableSlice J d ↔ Reach J d M := by
  simp only [reachableSlice, Finset.mem_filter, mem_degSlice]
  exact ⟨And.right, fun h => ⟨reach_degree h, h⟩⟩

/-- The explicit uniform bound in the manuscript, stated for monomial ideals
    with the two staircase hypotheses. A proof would imply Conjecture 20. -/
def SquareMQWidth : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ J : Set (Mono m), SquareStaircase J →
    ∀ d, 2 ≤ d →
      (reachableSlice J d).card < (m + 1).choose 2 * 2 ^ m

theorem reachable_quadrics (J : Set (Mono m)) :
    reachableSlice J 2 = degSlice m 2 := by
  ext v
  rw [mem_reachableSlice, mem_degSlice]
  exact ⟨reach_degree, fun hv => Reach.seed (Or.inl ⟨rfl, hv⟩)⟩

/-- The elementary ambient bound already proves the conjectured inequality
    at every relevant degree when there are at most six variables. -/
theorem width_through_six {m d : ℕ} (J : Set (Mono m))
    (hm : 2 ≤ m) (hm' : m ≤ 6) (hd : 2 ≤ d) (hd' : d ≤ m+2) :
    (reachableSlice J d).card < (m+1).choose 2 * 2^m := by
  have hb : (reachableSlice J d).card ≤ (m+d-1).choose d := by
    rw [← card_degSlice]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  apply lt_of_le_of_lt hb
  interval_cases m <;> interval_cases d <;> decide

end F4Support.SquareMQ
