import F4Proofs.Mirror.CurvatureLocation
import F4Proofs.Mirror.CurvatureNumerics

namespace F4Support.SquareMQ
open Set CurvatureCertificate

section
variable {m k : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J) (i : Fin m)
    (hk : 0 < k) (order : i.val+1+k=m) (span : cutoff J i.val+2 ≤ cutoff J (i.val+1))
    {r : ℕ → ℝ} (R : MirrorRootSystem m k r)
include hJ hk order span R

/-- Inequality (5.1) at the actual zero in every eligible row. -/
theorem inflectionMargin_at_curvature_zero {t : ℝ} (ht : t ∈ Ioo 0 (r 0))
    (zero : iteratedDeriv 3 (mirrorLogHeight m k) t = 0) : 0 < inflectionMargin m k t := by
  let u := 2/((m:ℝ)+k+1)
  let g := (((m:ℝ)+k)/2-t)*u
  have hi : i.val+1<m := by omega
  obtain ⟨pg,top,jensen⟩ := curvature_zero_location hJ i hi order span R ht zero
  obtain ⟨pu,one,two,many⟩ := mirror_order_parameters hJ i hi order span hk le_rfl
  apply inflectionMargin_of_radical_bounds R hk ht zero
  have useRegime {b : CurvatureCertificate.Regime} (mem : b ∈ regimes) (km : b.kMin ≤ k)
      (U : u ≤ b.uMax) (L : k*u ≤ b.lambda) : CurvatureRadicalBounds g u (k*u) :=
    curvatureRadicalBounds_of_regime b mem pg top pu.le km U L jensen
  rcases lt_trichotomy k 2 with lt | eq | gt
  · obtain ⟨U,L⟩ := one (by omega)
    apply useRegime (b := regimes[0]) (List.getElem_mem ..) (by change 1 ≤ k; omega)
    · change u ≤ ((1/8:ℚ):ℝ); push_cast; exact U
    · change (k:ℝ)*u ≤ ((1/8:ℚ):ℝ); push_cast; exact L
  · obtain ⟨U,L⟩ := two eq
    apply useRegime (b := regimes[1]) (List.getElem_mem ..) (by change 2 ≤ k; omega)
    · change u ≤ ((1/11:ℚ):ℝ); push_cast; exact U
    · change (k:ℝ)*u ≤ ((2/11:ℚ):ℝ); push_cast; exact L
  · obtain ⟨U,L⟩ := many gt
    apply useRegime (b := regimes[2]) (List.getElem_mem ..) (by change 3 ≤ k; omega)
    · change u ≤ ((1/14:ℚ):ℝ); push_cast; exact U
    · change (k:ℝ)*u ≤ ((1/4:ℚ):ℝ); push_cast; exact L

/-- L1 for arbitrary dimension and order on the actual square staircase. -/
theorem mirrorDisplacement_strictConvex {p : ℝ} (P : HeightPeak (smoothHeight m k) (r 0) p) :
    StrictConvexOn ℝ (Ico 0 (r 0)) (mirrorDisplacement R hk P) := by
  have cap := (firstRoot_cutoff R hJ (⟨i.val+1,by omega⟩ : Fin m) order).1
  have lower : (1:ℝ) ≤ (cutoff J (i.val+1) : ℝ) := by exact_mod_cast (by omega : 1 ≤ cutoff J (i.val+1))
  apply mirrorDisplacement_strictConvex_of_pair_comparison R hk (lower.trans cap.le) P
  apply mirrorPairComparison_of_positive_pole_bound hJ i hk order span R P
  intro l hl concave
  exact left_pole_bound_of_zero_test R hk (fun _ ht hz => (inflectionMargin_at_curvature_zero hJ i hk order span R ht hz).le)
    ⟨hl.1,hl.2.trans P.interior.2⟩ concave

end

/-- The sole row hypothesis for uniform width is L2, evaluated with
the rounding errors of the actual smooth displacement. -/
theorem squareMQWidth_of_exceptional_ranks
    (ranks : ∀ (n : ℕ) (J : Set (Mono (n+1))), 2 ≤ n+1 → SquareStaircase J →
      ∀ (i : Fin (n+1)) (k : ℕ) (hk : 0 < k), i.val+1+k=n+1 →
        cutoff J i.val+2 ≤ cutoff J (i.val+1) →
        ∀ {r : ℕ → ℝ} (R : MirrorRootSystem (n+1) k r) {p : ℝ}
          (P : HeightPeak (smoothHeight (n+1) k) (r 0) p),
          ExceptionalRanks J i (mirrorRowError J i (mirrorDisplacement R hk P))) : SquareMQWidth := by
  apply squareMQWidth_of_smooth_row_bounds
  intro n J hn hJ i k hk order span r R p P
  exact ⟨mirrorDisplacement_strictConvex hJ i hk order span R P,
    ranks n J hn hJ i k hk order span R P⟩

end F4Support.SquareMQ
