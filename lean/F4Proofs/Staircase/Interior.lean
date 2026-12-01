import F4Proofs.Staircase.Compression
import F4Proofs.Staircase.GeneratorPower

namespace F4Support.SquareMQ
open Mono Finset
open scoped Classical

/-- In an interior prefix, a cofactor can exceed two only when the prefix
    cutoffs differ by at least two and the total prefix exceeds deg(g)+2.
    This is the remaining case y < A in Theorem 6, Step 2.1. -/
def InteriorCompression {m : ℕ} (J : Set (Mono m)) (d : ℕ) : Prop :=
  ∀ q g, Reach J d (g+q) → Envelope (cutoff J) 2 (g+q) → Minimal J g →
    2 ≤ g.deg → g.deg < d → ∀ k : Fin m, k.val+1 < m →
      inLevel (k.val+1) g → 0 < g k →
      cutoff J k.val + 2 ≤ cutoff J (k.val+1) →
      g.deg+2 < prefixDegree (g+q) (k.val+1) → prefixDegree q k.val ≤ 2

/-- Reduce a single cofactor bound to the case of its generator's largest
    variable. The last variable uses reflection. -/
theorem cofactor_of_bounded_last {m d : ℕ} {J : Set (Mono (m+1))}
    (hJ : SquareStaircase J) {q g : Mono (m+1)} (deg : (g+q).deg = d)
    (lastPower : 2*(d-2)-(m+1) ≤ (g+q) (Fin.last m))
    (ih : Envelope (cutoff J) 2 (g+q)) (hg : Minimal J g) (high : g.deg < d)
    (hard : ∀ k : Fin (m+1), k.val+1 < m+1 → inLevel (k.val+1) g → 0 < g k →
      cutoff J k.val+2 ≤ cutoff J (k.val+1) →
      g.deg+2 < prefixDegree (g+q) (k.val+1) → prefixDegree q k.val ≤ 2)
    {j : ℕ} (outside : ¬ inLevel j g) : prefixDegree q j ≤ 2 := by
  have nonempty : (univ.filter (fun i => 0 < g i)).Nonempty := by
    by_contra hn
    apply outside; intro i _
    by_contra! hp
    exact hn ⟨i, mem_filter.mpr ⟨mem_univ i, Nat.pos_of_ne_zero hp⟩⟩
  let k := (univ.filter (fun i => 0 < g i)).max' nonempty
  have hp : 0 < g k := (mem_filter.mp (max'_mem _ nonempty)).2
  have hl : inLevel (k.val+1) g := by
    intro i hi
    by_contra! hn
    have mem : i ∈ univ.filter (fun a => 0 < g a) :=
      mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hn⟩
    have le : i ≤ k := le_max' _ _ mem
    omega
  have jk : j ≤ k.val := by
    by_contra! h; exact outside (inLevel_mono (by omega) hl)
  apply (prefix_mono q jk).trans
  by_cases last : k = Fin.last m
  · rw [last] at hp ⊢
    exact compression_at_last_of_power hJ deg lastPower hg high hp
  have hk : k.val+1 < m+1 := by
    have hkne : k.val ≠ m := fun he => last (Fin.ext he)
    omega
  have full : prefixDegree g (k.val+1) = g.deg := by
    have hz : g.suffix (k.val+1) = 0 := sum_eq_zero (fun i hi => hl i (mem_filter.mp hi).2)
    simp [prefixDegree, hz]
  have add := prefix_add g q (k.val+1)
  rw [full] at add
  by_cases small : prefixDegree (g+q) (k.val+1) ≤ g.deg+2
  · have sub : prefixDegree q k.val ≤ prefixDegree q (k.val+1) := prefix_mono q (Nat.le_succ k.val)
    omega
  · obtain ⟨w, ws, wl, wd⟩ := cutoff_witnessed hJ k
    have gen := smaller_degree_of_prefix_standard hJ.1 hJ.2.1 hg
      (show ¬ inLevel k.val g from fun hl' => (Nat.ne_of_gt hp) (hl' k le_rfl)) ws wl
    have cap := ih (k.val+1) hk
    exact hard k hk hl hp (by omega) (by omega)

theorem cofactor_of_interior_step {m d : ℕ} {J : Set (Mono (m+1))}
    (hJ : SquareStaircase J) {q g : Mono (m+1)} (h : Reach J d (g+q))
    (ih : Envelope (cutoff J) 2 (g+q)) (hg : Minimal J g) (high : g.deg < d)
    (hard : ∀ k : Fin (m+1), k.val+1 < m+1 → inLevel (k.val+1) g → 0 < g k →
      cutoff J k.val+2 ≤ cutoff J (k.val+1) →
      g.deg+2 < prefixDegree (g+q) (k.val+1) → prefixDegree q k.val ≤ 2)
    {j : ℕ} (outside : ¬ inLevel j g) : prefixDegree q j ≤ 2 :=
  cofactor_of_bounded_last hJ (reach_degree h) (reach_last_power hJ h) ih hg high hard outside

theorem reach_envelope_of_interior {m d : ℕ} {J : Set (Mono (m+1))}
    (hJ : SquareStaircase J) (hd : 3 ≤ d) (hc : InteriorCompression J d)
    {M} (hr : Reach J d M) : Envelope (cutoff J) 2 M := by
  induction hr with
  | seed hs => exact seed_in_envelope hJ hd hs
  | @step q g t h hg low high ht ih =>
    apply compressed_step hJ ih ht
    intro j hj outside
    exact cofactor_of_interior_step hJ h ih hg high (hc _ _ h ih hg low high) outside

theorem squareMQWidth_of_interior
    (hc : ∀ (m d : ℕ) (J : Set (Mono m)), 23 < m → SquareStaircase J →
      3 ≤ d → d ≤ m+2 → InteriorCompression J d) : SquareMQWidth := by
  intro m hm J hJ d hd
  by_cases small : m ≤ 23
  · exact width_through_twenty_three hm small hJ d
  obtain _ | n := m
  · omega
  by_cases eq : d = 2
  · subst d; exact width_quadrics J hm
  by_cases large : n+3 < d
  · rw [reachable_empty_beyond hJ large, Finset.card_empty]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)
  apply width_of_reach_envelope hJ hd
  exact fun _ hr => reach_envelope_of_interior hJ (by omega)
    (hc _ _ J (by omega) hJ (by omega) (by omega)) hr

end F4Support.SquareMQ
