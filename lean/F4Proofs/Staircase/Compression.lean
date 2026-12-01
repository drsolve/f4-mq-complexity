import F4Proofs.Staircase.LastBound

namespace F4Support.SquareMQ
open Mono Finset
open scoped Classical
variable {m : ℕ}

theorem standard_of_tail_outside {J : Set (Mono m)} (hJ : SquareStaircase J)
    {g t : Mono m} {j : ℕ} (outside : ¬ inLevel j t) (ht : Tail J g t) (ne : t ≠ g) :
    restrictTo j t ∉ J := by
  rcases ht with h | ⟨_, _, hs | hmin⟩
  · exact False.elim (ne h)
  · exact standard_restrict hJ hs j
  · have le : restrictTo j t ≤ t := by
      intro i; by_cases hi : i.val < j <;> simp [restrictTo, hi]
    intro hin
    exact outside ((hmin.2 _ hin le) ▸ restrict_level j t)

/-- A tail outside a prefix restricts to a standard monomial there, even
    when the tail itself is another minimal generator. -/
theorem tail_prefix_standard {J : Set (Mono m)} (hJ : SquareStaircase J)
    {g t : Mono m} {j : ℕ} (hg : ¬ inLevel j g) (ht : Tail J g t) (ne : t ≠ g) :
    restrictTo j t ∉ J := by
  apply standard_of_tail_outside hJ _ ht ne
  rcases ht with h | ⟨hd, ho, _⟩
  · exact False.elim (ne h)
  · exact fun hl => (dlt_asymm ho) (dlt_of_inLevel hd.symm hl hg)

theorem prefix_full {j : ℕ} {v : Mono m} (hl : inLevel j v) :
    prefixDegree v j = v.deg := by
  have hz : v.suffix j = 0 := sum_eq_zero (fun i hi => hl i (mem_filter.mp hi).2)
  simp [prefixDegree, hz]

theorem prefix_lt_of_outside {m j : ℕ} {v : Mono m} (out : ¬ inLevel j v) :
    prefixDegree v j < v.deg := by
  rw [← restrict_degree]
  apply degree_lt_of_proper_divisor (v := restrictTo j v) (g := v) _ (fun eq => out (eq ▸ restrict_level j v))
  intro k; by_cases hk : k.val < j <;> simp [restrictTo,hk]

/-- The counting envelope survives any individual reducer whose cofactor
    satisfies Theorem 6, Step 2.1. Prefixes containing the generator never
    increase. Earlier prefixes reset to a standard prefix plus the cofactor. -/
theorem compressed_step {J : Set (Mono m)} (hJ : SquareStaircase J)
    {q g t : Mono m} (old : Envelope (cutoff J) 2 (g+q)) (ht : Tail J g t)
    (compress : ∀ j, j < m → ¬ inLevel j g → prefixDegree q j ≤ 2) :
    Envelope (cutoff J) 2 (t+q) := by
  by_cases eq : t = g
  · exact eq ▸ old
  intro j hj
  rw [prefix_add]
  by_cases hl : inLevel j g
  · have hd : t.deg = g.deg := by rcases ht with h | h; exact False.elim (eq h); exact h.1
    have h := old j hj
    rw [prefix_add, prefix_full hl] at h
    unfold prefixDegree
    unfold prefixDegree at h
    omega
  · have st := tail_prefix_standard hJ hl ht eq
    have h := standard_prefix_bound hJ st j
    rw [restrict_prefix le_rfl] at h
    have := compress j hj hl
    omega

/-- A sufficient form of the remaining closure obligation, quantified only
    over division of reachable inputs by admissible generators. -/
def CofactorCompression {m : ℕ} (J : Set (Mono m)) (d : ℕ) : Prop :=
  ∀ q g, Reach J d (g+q) → Minimal J g → 2 ≤ g.deg → g.deg < d →
    ∀ j, j < m → ¬ inLevel j g → prefixDegree q j ≤ 2

theorem reach_envelope_of_compression {J : Set (Mono m)} (hJ : SquareStaircase J)
    {d : ℕ} (hd : 3 ≤ d) (hc : CofactorCompression J d)
    {M} (h : Reach J d M) : Envelope (cutoff J) 2 M := by
  induction h with
  | seed h => exact seed_in_envelope hJ hd h
  | step hr hg lo hi ht ih => exact compressed_step hJ ih ht (hc _ _ hr hg lo hi)

theorem squareMQWidth_of_compression
    (hc : ∀ (m d : ℕ) (J : Set (Mono m)), 2 ≤ m → SquareStaircase J →
      3 ≤ d → d ≤ m+2 → CofactorCompression J d) : SquareMQWidth := by
  apply squareMQWidth_of_inclusion
  intro n d J hn hJ hd hi M hr
  exact reach_envelope_of_compression hJ hd (hc _ _ J hn hJ hd hi) hr

end F4Support.SquareMQ
