import F4Proofs.Algorithm.PairOrder
import F4Proofs.Algorithm.BlockElimination
import F4Proofs.Staircase.Staircase

namespace F4Support.SquareMQ

open Mono
open scoped Classical

variable {m : ℕ}

/-- The generator list of a GM update contains only minimal monomials of its ideal. -/
private theorem minimal_of_generator (G : Pairs.GMUpdate m) {g : Mono m} (hg : g ∈ G.gen) :
    Minimal G.J g := by
  refine ⟨G.hgen_mem hg, ?_⟩
  intro w hw hwg
  obtain ⟨b, hb, hbw⟩ := G.hgen_div hw
  obtain rfl := G.hgen_min hb hg (hbw.trans hwg)
  exact le_antisymm hwg hbw

/-- In a homogeneous echelon row whose lower-degree pivot columns were
eliminated, every surviving monomial is an ordinary-echelon tail. -/
theorem tail_of_extracted_row (G : Pairs.GMUpdate m) {g t : Mono m}
    (homogeneous : t.deg = g.deg) (pivot : dle t g)
    (eliminated : ∀ b ∈ G.gen, b ≤ t → ¬ b.deg < g.deg) : Tail G.J g t := by
  rcases pivot with smaller | equal
  · refine Or.inr ⟨homogeneous, smaller, ?_⟩
    by_cases ht : t ∈ G.J
    · obtain ⟨b, hb, divides⟩ := G.hgen_div ht
      have equal : b = t := by
        by_contra ne
        exact eliminated b hb divides (homogeneous ▸ degree_lt_of_proper_divisor divides ne)
      exact Or.inr (equal ▸ minimal_of_generator G hb)
    · exact Or.inl ht
  · exact Or.inl equal

/-- After Schur extraction, every linear combination of the extracted
rows vanishes in the reducer columns. Labelling the remaining columns
by their monomials gives the elimination condition used below. -/
theorem schur_row_no_lower_divisor {K r p c : Type*} [Field K]
    [Fintype r] [DecidableEq r] [Fintype p] [DecidableEq p]
    (U : Matrix r r K) (V : Matrix r c K) (A : Matrix p r K) (B : Matrix p c K)
    [Invertible U] (a : p → K) (label : r ⊕ c → Mono m) (G : Pairs.GMUpdate m) (e : ℕ)
    (remaining : ∀ j b, b ∈ G.gen → b ≤ label (.inr j) → ¬ b.deg < e)
    (j : r ⊕ c) (nonzero : ∑ i, a i *
      (Matrix.fromBlocks (1 : Matrix r r K) 0 (-(A * ⅟U)) (1 : Matrix p p K) *
        Matrix.fromBlocks U V A B) (.inr i) j ≠ 0) :
    ∀ b ∈ G.gen, b ≤ label j → ¬ b.deg < e := by
  cases j with
  | inl j => simp [block_elimination] at nonzero
  | inr j => exact remaining j

/-- Column sets during symbolic preprocessing. A selected lcm can be inserted
before either of its row multiples. Every appended row uses a present head.
The row-support conditions record homogeneity, pivot order, and the zeros
in columns eliminated by lower-degree reducers during basis maintenance. -/
inductive RoundColumns (G : Pairs.GMUpdate m) (d : ℕ) : Finset (Mono m) → Prop where
  | empty : RoundColumns G d ∅
  | input {C} : d = 2 → C ⊆ degSlice m d → RoundColumns G d C
  | pair {C u v} : RoundColumns G d C → (u,v) ∈ G.Sel d →
      u.deg ≤ v.deg → (u.deg = v.deg → dle v u) →
      RoundColumns G d (insert (Pairs.mlcm u v) C)
  | row {C g q} (S : Finset (Mono m)) : RoundColumns G d C → g+q ∈ C →
      g ∈ G.gen → 2 ≤ g.deg → g.deg < d →
      (∀ t ∈ S, t.deg = g.deg ∧ dle t g ∧ ∀ b ∈ G.gen, b ≤ t → ¬ b.deg < g.deg) →
      RoundColumns G d (C ∪ S.image (fun t => t+q))

/-- Each permitted preprocessing step preserves containment in the square
reachability closure. This includes absent rounds and arbitrary reducer choices. -/
theorem roundColumns_subset_reachable {G : Pairs.GMUpdate m} {d : ℕ} {C : Finset (Mono m)}
    (round : RoundColumns G d C) : C ⊆ reachableSlice G.J d := by
  induction round with
  | empty => exact Finset.empty_subset _
  | input hd hC => subst d; simpa [reachable_quadrics] using hC
  | pair _ selected degree order ih =>
    intro M hM
    obtain rfl | old := Finset.mem_insert.mp hM
    swap
    · exact ih old
    obtain ⟨hd, i, head, k, hik, positive⟩ := Pairs.type_one_later G selected degree order
    exact mem_reachableSlice.mpr (Reach.seed (Or.inr
      ⟨_, minimal_of_generator G (G.hsel_gen selected).2.1, hd, i, k, hik, positive, head⟩))
  | row S _ head hg lo hi support ih =>
    apply Finset.union_subset ih
    intro M hM
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hM
    obtain ⟨homogeneous, pivot, eliminated⟩ := support t ht
    exact mem_reachableSlice.mpr (Reach.step (mem_reachableSlice.mp (ih head))
      (minimal_of_generator G hg) lo hi (tail_of_extracted_row G homogeneous pivot eliminated))

end F4Support.SquareMQ
