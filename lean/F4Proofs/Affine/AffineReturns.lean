import F4Proofs.Foundations.Monomials
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace F4Support.AffineReturns

open Finset

/-- At insertion of v, coverage of every variable multiple makes the
monomial colon I:v the maximal monomial ideal. Exponents use additive notation. -/
theorem mem_colon_iff_ne_zero {r : ℕ} {I : Set (Mono r)} {v : Mono r}
    (up : ∀ a ∈ I, ∀ b, a ≤ b → b ∈ I) (fresh : v ∉ I)
    (covered : ∀ i : Fin r, (fun j => v j + if j = i then 1 else 0) ∈ I)
    (q : Mono r) : v + q ∈ I ↔ q ≠ 0 := by
  constructor
  · rintro h rfl
    exact fresh (by simpa using h)
  · intro h
    obtain ⟨i, hi⟩ : ∃ i, q i ≠ 0 := by
      by_contra! none
      exact h (funext none)
    apply up _ (covered i)
    intro j
    by_cases same : j = i
    · subst j
      simpa using Nat.add_le_add_left (Nat.one_le_iff_ne_zero.mpr hi) (v i)
    · simp [same]

/-- The standard layer size on the increasing half of the binomial row.
The zero case implements the convention that the coefficient at −1 is zero. -/
def layer (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | b + 1 => n.choose (b + 1) - n.choose b

/-- The surviving coordinates through degree b number exactly n choose b. -/
theorem prefix_count {n b : ℕ} (hb : b ≤ n / 2) :
    ∑ i ∈ range (b + 1), layer n i = n.choose b := by
  induction b with
  | zero => simp [layer]
  | succ b ih =>
    rw [sum_range_succ, ih (by omega), layer]
    have h := Nat.choose_le_succ_of_lt_half_left (show b < n / 2 by omega)
    omega

/-- Sum of the pair counts over layers e = 1,...,D, excluding the first fall. -/
theorem total_pairs {n D : ℕ} (r : ℕ) (hD : D ≤ n / 2) :
    ∑ i ∈ range D, r * layer n (i + 1) = r * (n.choose D - 1) := by
  rw [← mul_sum]
  have h := prefix_count hD
  rw [sum_range_succ'] at h
  simp only [layer] at h ⊢
  congr 1
  omega

/-- The ranks h₀,...,h_{D−1} sum to one binomial coefficient for D > 0. -/
theorem total_pivots {n D : ℕ} (pos : 0 < D) (hD : D ≤ n / 2) :
    ∑ i ∈ range D, layer n i = n.choose (D - 1) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  simpa using prefix_count (show b ≤ n / 2 by omega)

/-- At t = n − b (b = e − 1 in a return), surjectivity of multiplication
by z gives the residual kernel dimension. This includes the last map Aₙ → 0. -/
theorem kernel_dimension {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    {n b : ℕ} (hb : b ≤ n) (z : V →ₗ[K] W) (onto : Function.Surjective z)
    (source : Module.finrank K V = n.choose (n - b))
    (target : Module.finrank K W = n.choose (n - b + 1)) :
    Module.finrank K (LinearMap.ker z) = layer n b := by
  have dims := z.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, source, target,
    Nat.choose_symm hb] at dims
  cases b with
  | zero => simpa [layer] using dims
  | succ b =>
    rw [show n - (b + 1) + 1 = n - b by omega, Nat.choose_symm (by omega : b ≤ n)] at dims
    simp only [layer]
    omega

/-- If clearing reducer columns preserves each extra row's class in Aₜ,
and the extra classes generate the kernel, the residual rows have exactly
the kernel dimension. The coordinate equivalence is V_{≤e−1} ≃ Aₜ. -/
theorem residual_rank {K U V W ι : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (coord : U ≃ₗ[K] V) (z : V →ₗ[K] W)
    (residual : ι → U) (extra : ι → V)
    (preserves : ∀ i, coord (residual i) = extra i)
    (generates : Submodule.span K (Set.range extra) = LinearMap.ker z) :
    Module.finrank K (Submodule.span K (Set.range residual)) =
      Module.finrank K (LinearMap.ker z) := by
  have image : coord.toLinearMap '' Set.range residual = Set.range extra := by
    ext v
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (preserves i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨residual i, ⟨i, rfl⟩, preserves i⟩
  rw [← coord.finrank_map_eq (Submodule.span K (Set.range residual)),
    Submodule.map_span, image, generates]

/-- Add the opening batches once and the cheaper valid price for each
return once. Index i names layer e = i+1, independently of execution order. -/
theorem matrix_cost_bound {D : ℕ} {opening openingBound : ℝ}
    {actual dense sparse : ℕ → ℝ} (hOpening : opening ≤ openingBound)
    (hDense : ∀ i < D, actual i ≤ dense i) (hSparse : ∀ i < D, actual i ≤ sparse i) :
    opening + ∑ i ∈ range D, actual i ≤
      openingBound + ∑ i ∈ range D, min (dense i) (sparse i) :=
  add_le_add hOpening (sum_le_sum fun i hi =>
    le_min (hDense i (mem_range.mp hi)) (hSparse i (mem_range.mp hi)))

end F4Support.AffineReturns
