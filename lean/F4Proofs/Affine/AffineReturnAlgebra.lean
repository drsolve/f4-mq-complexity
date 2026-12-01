import F4Proofs.Affine.AffineReturns

namespace F4Support.AffineReturns

open Finset

/-- The binomial dimension difference is zero in every degree before the
first fall and is exactly the top standard layer at the fall. -/
theorem first_fall_difference (n : ℕ) (hn : 3 ≤ n) :
    let D := n / 2
    let f := n - D + 1
    (∀ a < f, n.choose (min a D) = n.choose a) ∧
      n.choose D - n.choose f = layer n D ∧ 0 < layer n D := by
  dsimp only
  constructor
  · intro a ha
    by_cases low : a ≤ n / 2
    · rw [min_eq_left low]
    · rw [min_eq_right (by omega)]
      have ha' : a = n - n / 2 := by omega
      rw [ha', Nat.choose_symm (by omega)]
  · generalize eq : n / 2 = D
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
    have hb : b ≤ n := by omega
    rw [show n - (b+1) + 1 = n-b by omega, Nat.choose_symm hb, layer]
    refine ⟨rfl, Nat.sub_pos_of_lt ?_⟩
    have pos := Nat.choose_pos hb
    have step := Nat.choose_succ_right_eq n b
    have growth : n.choose b * (b+1) < n.choose b * (n-b) :=
      Nat.mul_lt_mul_of_pos_left (by omega) pos
    by_contra! bad
    have := Nat.mul_le_mul_right (b+1) bad
    omega

section Return
variable {K A V W : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Applying the variable maps to a spanning family gives all of A₁K.
The omitted variable z acts as zero on K = ker z. -/
theorem variable_products_span {ι τ : Type*} (x : ι → A →ₗ[K] V) (g : τ → A)
    (old : Submodule K A) (basisSpan : Submodule.span K (Set.range g) = old) :
    Submodule.span K (Set.range (fun p : ι × τ => x p.1 (g p.2))) =
      ⨆ i, old.map (x i) := by
  rw [← basisSpan]
  simp_rw [Submodule.map_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact (le_iSup (fun i => Submodule.span K (x i '' Set.range g)) i)
      (Submodule.subset_span ⟨_, ⟨j,rfl⟩, rfl⟩)
  · apply iSup_le
    intro i
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    exact Submodule.subset_span ⟨(i,j),rfl⟩

/-- Schur clearing with invertible reducer pivot block P. The old reducer
combination has zero certificate class, so subtracting it preserves the
class of each extra row, regardless of the pivot coefficients. -/
theorem schur_class {P U R : Type*} [AddCommGroup P] [Module K P]
    [AddCommGroup U] [Module K U] [AddCommGroup R] [Module K R]
    (pivot : R ≃ₗ[K] P) (tail : R →ₗ[K] U) (classOf : P × U →ₗ[K] V)
    (zeroClass : ∀ c, classOf (pivot c, tail c) = 0) (a : P) (b : U) :
    classOf (0, b - tail (pivot.symm a)) = classOf (a,b) := by
  have split : (0, b - tail (pivot.symm a)) =
      (a,b) - (pivot (pivot.symm a), tail (pivot.symm a)) := by simp
  rw [split, map_sub, zeroClass, sub_zero]

/-- The rank of the actual Schur residual family from the two row blocks.
The algebraic generation input is A₁Kprev = ker z, independent of the rows.
The two class hypotheses concern uneliminated reducers and pair halves. -/
theorem schur_return_rank {ι τ P U R : Type*} [AddCommGroup P] [Module K P]
    [AddCommGroup U] [Module K U] [AddCommGroup R] [Module K R]
    [FiniteDimensional K V] (old : Submodule K A) (g : τ → A) (x : ι → A →ₗ[K] V)
    (z : V →ₗ[K] W) (basisSpan : Submodule.span K (Set.range g) = old)
    (generation : (⨆ i, old.map (x i)) = LinearMap.ker z)
    (pivot : R ≃ₗ[K] P) (tail : R →ₗ[K] U) (classOf : P × U →ₗ[K] V)
    (zeroClass : ∀ c, classOf (pivot c, tail c) = 0)
    (coord : U ≃ₗ[K] V) (coordinates : ∀ u, classOf (0,u) = coord u)
    (a : ι × τ → P) (b : ι × τ → U)
    (halves : ∀ p, classOf (a p,b p) = x p.1 (g p.2))
    {n j : ℕ} (hj : j ≤ n) (onto : Function.Surjective z)
    (source : Module.finrank K V = n.choose (n-j))
    (target : Module.finrank K W = n.choose (n-j+1)) :
    Module.finrank K (Submodule.span K (Set.range (fun p => b p - tail (pivot.symm (a p))))) =
      layer n j := by
  rw [← kernel_dimension hj z onto source target]
  apply residual_rank coord z _ (fun p : ι × τ => x p.1 (g p.2))
  · intro p
    rw [← coordinates, schur_class pivot tail classOf zeroClass, halves]
  · exact (variable_products_span x g old basisSpan).trans generation

/-- Independent rows killed by z already span the preceding kernel once
their number is the reflected Hilbert difference. -/
theorem rows_span_kernel {τ : Type*} [Fintype τ] [FiniteDimensional K A]
    (g : τ → A) (independent : LinearIndependent K g) (z : A →ₗ[K] V)
    (killed : ∀ j, z (g j) = 0) (onto : Function.Surjective z)
    {n b : ℕ} (hb : b ≤ n) (count : Fintype.card τ = layer n b)
    (source : Module.finrank K A = n.choose (n-b))
    (target : Module.finrank K V = n.choose (n-b+1)) :
    Submodule.span K (Set.range g) = LinearMap.ker z := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact killed j
  · rw [finrank_span_eq_card independent, count, kernel_dimension hb z onto source target]

/-- If the lower standard coordinates inject at the next certificate degree,
the projection of the new zero-class rows to their top layer is injective.
Equal dimension then makes it onto: echelon reduction fills the whole layer. -/
theorem layer_projection {L H : Type*} [AddCommGroup L] [Module K L]
    [AddCommGroup H] [Module K H] [FiniteDimensional K L] [FiniteDimensional K H]
    (nextClass : L × H →ₗ[K] W) (lower : Function.Injective (fun l : L => nextClass (l,0)))
    (S : Submodule K (L × H)) (killed : S ≤ LinearMap.ker nextClass)
    (size : Module.finrank K S = Module.finrank K H) :
    Function.Bijective ((LinearMap.snd K L H).comp S.subtype) := by
  have inj : Function.Injective ((LinearMap.snd K L H).comp S.subtype) := by
    apply (LinearMap.ker_eq_bot.mp ?_)
    apply bot_unique
    intro v hv
    have topZero : v.val.2 = 0 := hv
    have lowZero : v.val.1 = 0 := by
      apply lower
      have van : nextClass v.val = 0 := killed v.property
      have split : (v.val.1, (0 : H)) = v.val := Prod.ext rfl topZero.symm
      change nextClass (v.val.1, (0 : H)) = nextClass 0
      rw [split, van, map_zero]
    exact Subtype.ext (Prod.ext lowZero topZero)
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank size).mp inj⟩

/-- In an echelon basis, distinct pivot columns and injectivity on lower
coordinates force the set of new heads to be the whole upper layer. A
pivot marked none lies below this layer and has zero upper component. -/
theorem all_layer_pivots {L κ ι : Type*} [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] [Fintype κ] [Fintype ι]
    (nextClass : L × (κ → K) →ₗ[K] W)
    (lower : Function.Injective (fun l : L => nextClass (l,0)))
    (S : Submodule K (L × (κ → K))) (killed : S ≤ LinearMap.ker nextClass)
    (size : Module.finrank K S = Fintype.card κ) (basis : Module.Basis ι K S)
    (pivot : ι → Option κ) (below : ∀ i, pivot i = none → (basis i).val.2 = 0)
    (distinct : ∀ i j c, pivot i = some c → pivot j = some c → i = j) :
    (∀ i, pivot i ≠ none) ∧ (∀ c, ∃! i, pivot i = some c) := by
  classical
  have proj := layer_projection nextClass lower S killed (by simpa using size)
  have hasPivot (i) : pivot i ≠ none := by
    intro no
    apply basis.ne_zero i
    apply proj.1
    exact (below i no : (basis i).val.2 = 0)
  have somePivot (i) : ∃ c, pivot i = some c := by
    cases eq : pivot i with
    | none => exact False.elim (hasPivot i eq)
    | some c => exact ⟨c,rfl⟩
  choose col pivotCol using somePivot
  have bij : Function.Bijective col := (Fintype.bijective_iff_injective_and_card col).mpr
    ⟨fun i j eq => distinct i j (col i) (pivotCol i) (eq ▸ pivotCol j),
      (Module.finrank_eq_card_basis basis).symm.trans size⟩
  refine ⟨hasPivot,fun c => ?_⟩
  obtain ⟨i,rfl⟩ := bij.2 c
  exact ⟨i,pivotCol i,fun j hj => distinct j i (col i) hj (pivotCol i)⟩

end Return

/-- In the homogenized quotient the degree-a class of 1 is z^a.
Nonvanishing in the socle degree and vanishing one degree later determine
the minimum certificate degree, including exclusion of all earlier degrees. -/
theorem constant_certificate {A : Type*} [MonoidWithZero A] {z : A} {n : ℕ}
    (socle : z ^ n ≠ 0) (vanishes : z ^ (n+1) = 0) (a : ℕ) :
    z ^ a = 0 ↔ n+1 ≤ a := by
  constructor
  · intro ha
    by_contra! small
    exact socle (by rw [← Nat.add_sub_of_le (show a ≤ n by omega), pow_add, ha, zero_mul])
  · intro large
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le large
    rw [pow_add, vanishes, zero_mul]

end F4Support.AffineReturns
