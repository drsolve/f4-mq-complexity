import F4Proofs.Affine.AffineCertificates
import F4Proofs.Affine.AffineReturnAlgebra
import F4Proofs.Affine.AffineReturnPairs
import F4Proofs.Affine.AffineHomogenization

namespace F4Support.AffineReturns

variable {K : Type*} [Field K] {r : ℕ}

noncomputable abbrev nextZ (F : Fin (r+1) → Poly K r) (a : ℕ) :=
  liftDegree F (Nat.le_succ a)

/-- CI Hilbert profile and the two multiplication properties from the paper,
expressed on actual bounded-degree input-certificate quotients. -/
structure ReturnHypotheses (F : Fin (r+1) → Poly K r) : Prop where
  hilbert : ∀ a, Module.finrank K (piece F a) = (r+1).choose a
  symmetric : ∀ b (low : 2*b ≤ r+1), Function.Bijective
    (liftDegree F (show b ≤ r+1-b by omega))
  generate : ∀ a, (r+1)-(r+1)/2 ≤ a → a < r+1 →
    (⨆ i, (LinearMap.ker (nextZ F a)).map (mulVariable F a i)) =
      LinearMap.ker (nextZ F (a+1))

/-- Before the first fall there are no nonzero classes acquiring a
certificate at the very next degree. -/
theorem no_early_fall {F : Fin (r+1) → Poly K r} (H : ReturnHypotheses F)
    (a : ℕ) (early : a < (r+1)-(r+1)/2) : Function.Injective (nextZ F a) := by
  have low : 2*a ≤ r+1 := by omega
  have room : a+1 ≤ r+1-a := by omega
  intro x y eq
  apply (H.symmetric a low).1
  exact (liftDegree_comp F (Nat.le_succ a) room x).symm.trans
    ((congrArg (liftDegree F room) eq).trans (liftDegree_comp F (Nat.le_succ a) room y))

theorem upper_onto {F : Fin (r+1) → Poly K r} (H : ReturnHypotheses F)
    (a : ℕ) (upper : r+1 ≤ 2*a+1) (inside : a ≤ r+1) : Function.Surjective (nextZ F a) := by
  rcases lt_or_eq_of_le inside with lt | rfl
  · exact liftDegree_onto_upper F (r+1) a upper lt (fun b low => (H.symmetric b low).2)
  · have zeroDim : Module.finrank K (piece F ((r+1)+1)) = 0 := by simp [H.hilbert]
    haveI := Module.finrank_zero_iff.mp zeroDim
    intro y
    exact ⟨0,Subsingleton.elim _ _⟩

/-- The positive-degree Hilbert rows of the hyperplane section are the
dimensions of the cokernels of the one-step lifts. This proves the
binomial first differences, including vanishing above the midpoint. -/
theorem section_hilbert {F : Fin (r+1) → Poly K r} (H : ReturnHypotheses F)
    (b : ℕ) (inside : b ≤ r+1) :
    Module.finrank K (piece F (b+1) ⧸ LinearMap.range (nextZ F b)) =
      if b+1 ≤ (r+1)/2 then layer (r+1) (b+1) else 0 := by
  split_ifs with low
  · have inj := no_early_fall H b (by omega)
    have dim := (LinearMap.range (nextZ F b)).finrank_quotient_add_finrank
    rw [LinearMap.finrank_range_of_inj inj,H.hilbert,H.hilbert] at dim
    change Module.finrank K (piece F (b+1) ⧸ (nextZ F b).range) + (r+1).choose b = (r+1).choose (b+1) at dim
    exact Nat.eq_sub_of_add_eq dim
  · have rangeTop := LinearMap.range_eq_top.mpr (upper_onto H b (by omega) inside)
    have dim := (LinearMap.range (nextZ F b)).finrank_quotient_add_finrank
    rw [rangeTop, finrank_top] at dim
    change Module.finrank K (piece F (b+1) ⧸ ⊤) + Module.finrank K (piece F (b+1)) = Module.finrank K (piece F (b+1)) at dim
    rw [rangeTop]
    exact Nat.add_right_cancel (dim.trans (Nat.zero_add _).symm)

theorem upper_kernel_size {F : Fin (r+1) → Poly K r} (H : ReturnHypotheses F)
    (a : ℕ) (upper : r+1 ≤ 2*a+1) (inside : a ≤ r+1) :
    Module.finrank K (LinearMap.ker (nextZ F a)) = layer (r+1) (r+1-a) := by
  apply kernel_dimension (by omega) _ (upper_onto H a upper inside)
  all_goals simp only [H.hilbert, Nat.sub_sub_self inside]

set_option backward.isDefEq.respectTransparency false in
/-- Pulling the new kernel back to degree e identifies it bijectively
with the whole section in degree e. Here e=b+1. In particular no nonzero
new relation can have all its coordinates in earlier layers. -/
theorem kernel_projects_to_section {F : Fin (r+1) → Poly K r} (H : ReturnHypotheses F)
    (b : ℕ) (low : b+1 ≤ (r+1)/2) :
    let e := b+1
    let t := r+1-b
    let inc := liftDegree F (show e ≤ t by dsimp [e,t]; omega)
    Function.Bijective ((LinearMap.range (nextZ F b)).mkQ.comp (LinearMap.ker inc).subtype) := by
  dsimp only
  let e := b+1
  let t := r+1-b
  have bet : e ≤ t := by dsimp [e,t]; omega
  let inc := liftDegree F bet
  let π := (LinearMap.range (nextZ F b)).mkQ.comp (LinearMap.ker inc).subtype
  have lowB : 2*b ≤ r+1 := by omega
  have inj : Function.Injective π := by
    refine (LinearMap.ker_eq_bot (M := LinearMap.ker inc)
      (M₂ := piece F (b+1) ⧸ LinearMap.range (nextZ F b)) (f := π)).mp ?_
    apply bot_unique
    intro v mem
    have qzero : (LinearMap.range (nextZ F b)).mkQ v.val = 0 := mem
    obtain ⟨u,eq⟩ := (Submodule.Quotient.mk_eq_zero _).mp qzero
    have zero : liftDegree F (show b ≤ r+1-b by omega) u = 0 := by
      rw [← liftDegree_comp F (Nat.le_succ b) bet]
      exact eq ▸ v.property
    have u0 := (H.symmetric b lowB).1 (zero.trans (map_zero _).symm)
    exact Subtype.ext (eq.symm.trans (by simp [u0]))
  have before : e ≤ r+1-e := by dsimp [e]; omega
  have symmE : Function.Surjective (liftDegree F before) :=
    (H.symmetric e (by dsimp [e]; omega)).2
  have last : r+1-e+1 = t := by dsimp [e,t]; omega
  have ontoNext : Function.Surjective (liftDegree F (show r+1-e ≤ t by omega)) := by
    have transport (d : ℕ) (eq : d=r+1-e+1) (le : r+1-e ≤ d) :
        Function.Surjective (liftDegree F le) := by
      subst d
      exact upper_onto H _ (by dsimp [e]; omega) (by omega)
    exact transport _ last.symm _
  have onto : Function.Surjective inc := by
    intro y
    obtain ⟨v,rfl⟩ := ontoNext y
    obtain ⟨u,rfl⟩ := symmE v
    exact ⟨u,(liftDegree_comp F before _ u).symm⟩
  have dim := inc.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,H.hilbert,H.hilbert] at dim
  have size : Module.finrank K (LinearMap.ker inc) = layer (r+1) e := by
    have reflect : (r+1).choose t = (r+1).choose b := Nat.choose_symm (by omega)
    rw [reflect] at dim
    exact Nat.eq_sub_of_add_eq (Nat.add_comm .. |>.trans dim)
  have same : Module.finrank K (LinearMap.ker inc) =
      Module.finrank K (piece F e ⧸ LinearMap.range (nextZ F b)) := by
    rw [size, section_hilbert H b (by omega), if_pos low]
  change Function.Bijective π
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := K)
    (V := LinearMap.ker inc) (V₂ := piece F (b+1) ⧸ LinearMap.range (nextZ F b)) (f := π) same).mp inj⟩

/-- First-fall classes followed by the successive spans of the actual xᵢ
multiples. Step zero is at certificate degree start+1. -/
noncomputable def returnClasses (F : Fin (r+1) → Poly K r) (start : ℕ) :
    (j : ℕ) → Submodule K (piece F (start+j))
  | 0 => LinearMap.ker (nextZ F start)
  | j+1 => ⨆ i, (returnClasses F start j).map (mulVariable F (start+j) i)

theorem returnClasses_eq_kernel {F : Fin (r+1) → Poly K r} (H : ReturnHypotheses F)
    (j : ℕ) (cap : j ≤ (r+1)/2) :
    let start := (r+1)-(r+1)/2
    returnClasses F start j = LinearMap.ker (nextZ F (start+j)) := by
  dsimp only
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [returnClasses,ih (by omega)]
    exact H.generate _ (by omega) (by omega)

/-- From the first fall through the D-th return the ranks, in time order,
are h_D,...,h₀. The final nonzero class represents a constant whenever
standard coordinates through degree zero are used. -/
theorem return_class_ranks {F : Fin (r+1) → Poly K r} (H : ReturnHypotheses F)
    (j : ℕ) (cap : j ≤ (r+1)/2) :
    Module.finrank K (returnClasses F ((r+1)-(r+1)/2) j) =
      layer (r+1) ((r+1)/2-j) := by
  rw [returnClasses_eq_kernel H j cap, upper_kernel_size H _ (by omega) (by omega)]
  congr 1
  omega

/-- In terms of input polynomials, f is the first certificate degree at
which a polynomial of smaller total degree acquires a new relation. The
witness has no certificate at any smaller budget. -/
theorem first_certificate_fall {F : Fin (r+1) → Poly K r} (H : ReturnHypotheses F)
    (hr : 2 ≤ r) :
    let a := (r+1)-(r+1)/2
    (∀ b < a, ∀ p : Poly K r, p.totalDegree ≤ b → p ∈ certificates F (b+1) →
      p ∈ certificates F b) ∧
    ∃ p : Poly K r, p.totalDegree ≤ a ∧ p ∈ certificates F (a+1) ∧
      ∀ b ≤ a, p ∉ certificates F b := by
  dsimp only
  constructor
  · intro b early p deg cert
    apply (atDegree_zero_iff F b p deg).mp
    apply no_early_fall H b early
    change liftDegree F _ (atDegree F b p deg) = liftDegree F _ 0
    rw [map_zero, liftDegree_atDegree, atDegree_zero_iff]
    exact cert
  · let a := (r+1)-(r+1)/2
    have rank := upper_kernel_size H a (by dsimp [a]; omega) (by dsimp [a]; omega)
    have pos := (first_fall_difference (r+1) (by omega)).2.2
    have reflect : r+1-a = (r+1)/2 := by dsimp [a]; omega
    rw [reflect] at rank
    haveI nontriv : Nontrivial (LinearMap.ker (nextZ F a)) :=
      Module.nontrivial_of_finrank_pos (rank.symm ▸ pos)
    obtain ⟨v,ne⟩ := exists_ne (0 : LinearMap.ker (nextZ F a))
    obtain ⟨w,mem⟩ := v
    obtain ⟨_,p,hp,rfl⟩ := w
    have deg := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hp
    have vanish : liftDegree F (Nat.le_succ a) (atDegree F a p deg) = 0 := mem
    rw [liftDegree_atDegree, atDegree_zero_iff] at vanish
    refine ⟨p,deg,vanish,?_⟩
    intro b le earlier
    apply ne
    apply Subtype.ext
    exact (atDegree_zero_iff F a p deg).mpr (certificates_mono F le earlier)

/-- Independence of standard representatives at degree b persists through
the symmetric degree n-b. In particular, clearing reducers into these
coordinates cannot create spurious independent rows of class zero. -/
theorem standard_coordinates_reflect {F : Fin (r+1) → Poly K r}
    (H : ReturnHypotheses F) (b : ℕ) (low : 2*b ≤ r+1)
    (S : Submodule K (Poly K r)) (degree : ∀ p : S, p.val.totalDegree ≤ b)
    (indep : Function.Injective ((certificates F b).mkQ.comp S.subtype)) :
    Function.Injective ((certificates F (r+1-b)).mkQ.comp S.subtype) := by
  intro p q equal
  apply indep
  have eq : atDegree F b p.val (degree p) = atDegree F b q.val (degree q) := by
    apply (H.symmetric b low).1
    apply Subtype.ext
    exact equal
  exact congrArg Subtype.val eq

/-- One F4 return on polynomial rows. Each extra half is xᵢ gⱼ. Clearing
any linear combination of certified multiples gives the same new classes.
The induction input is an independent family of the prescribed size,
certified one degree after its current representatives. Neither its span
nor the span or rank of the residual rows is an input. -/
theorem polynomial_return_step {F : Fin (r+1) → Poly K r} (H : ReturnHypotheses F)
    (a : ℕ) (lower : (r+1)-(r+1)/2 ≤ a) (upper : a < r+1)
    {τ ρ : Type*} [Fintype τ] [Fintype ρ]
    (g : τ → Poly K r) (deg : ∀ j, (g j).totalDegree ≤ a)
    (indep : LinearIndependent K (fun j => atDegree F a (g j) (deg j)))
    (number : Fintype.card τ = layer (r+1) (r+1-a))
    (oldCert : ∀ j, g j ∈ certificates F (a+1))
    (reducer : ρ → Poly K r) (q : ρ → Poly K r) (d : ρ → ℕ)
    (cert : ∀ i, reducer i ∈ certificates F (d i))
    (budget : ∀ i, d i + (q i).totalDegree ≤ a+1)
    (coeff : Fin r × τ → ρ → K) :
    let raw := fun p : Fin r × τ => (MvPolynomial.X p.1 * g p.2) -
      ∑ i, coeff p i • (q i * reducer i)
    ∃ rows : Fin r × τ → piece F (a+1),
      (∀ p, (rows p).val = (certificates F (a+1)).mkQ (raw p)) ∧
      Submodule.span K (Set.range rows) = LinearMap.ker (nextZ F (a+1)) ∧
      Module.finrank K (Submodule.span K (Set.range rows)) = layer (r+1) (r+1-(a+1)) := by
  let old := fun j => atDegree F a (g j) (deg j)
  have oldSpan : Submodule.span K (Set.range old) = LinearMap.ker (nextZ F a) := by
    refine rows_span_kernel old indep _ ?_ (upper_onto H a (by omega) (by omega))
      (by omega : r+1-a ≤ r+1) number ?_ ?_
    · intro j
      change liftDegree F _ (atDegree F a (g j) _) = 0
      rw [liftDegree_atDegree,atDegree_zero_iff]
      exact oldCert j
    all_goals simp only [H.hilbert, Nat.sub_sub_self (by omega : a ≤ r+1)]
  let rows := fun p : Fin r × τ => mulVariable F a p.1 (old p.2)
  have newSpan : Submodule.span K (Set.range rows) = LinearMap.ker (nextZ F (a+1)) :=
    (variable_products_span (mulVariable F a) old _ oldSpan).trans (H.generate a lower upper)
  refine ⟨rows,?_,newSpan,?_⟩
  · intro p
    exact (clear_certified_reducers F (a+1) _ q reducer (coeff p) d cert budget).symm
  · rw [newSpan]
    exact upper_kernel_size H _ (by omega) (by omega)

/-- All nonzero echelon combinations of a return have the same minimum
certificate degree if their residual coordinates inject at t. Their rank
in polynomial space is their class rank. -/
theorem extracted_rows {F : Fin (r+1) → Poly K r} (t : ℕ)
    {τ : Type*} (raw : τ → Poly K r) (rows : τ → piece F t)
    (rep : ∀ j, (rows j).val = (certificates F t).mkQ (raw j))
    (killed : ∀ j, nextZ F t (rows j) = 0)
    (degree : ∀ j, (raw j).totalDegree ≤ t)
    (independentCoordinates : Function.Injective
      ((certificates F t).mkQ.comp (Submodule.span K (Set.range raw)).subtype)) :
    Module.finrank K (Submodule.span K (Set.range raw)) =
      Module.finrank K (Submodule.span K (Set.range rows)) ∧
    ∀ p ∈ Submodule.span K (Set.range raw), p ≠ 0 →
      ∀ a, p ∈ certificates F a ↔ t+1 ≤ a := by
  let S := Submodule.span K (Set.range raw)
  let C := Submodule.span K (Set.range rows)
  have image : (certificates F t).mkQ '' Set.range raw = (piece F t).subtype '' Set.range rows := by
    ext v
    constructor
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨rows j,⟨j,rfl⟩,rep j⟩
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨raw j,⟨j,rfl⟩,(rep j).symm⟩
  constructor
  · have rank := LinearMap.finrank_range_of_inj independentCoordinates
    rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_span, image,
      ← Submodule.map_span, Submodule.finrank_map_subtype_eq] at rank
    exact rank.symm
  · have upper : S ≤ certificates F (t+1) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      have eq : rows j = atDegree F t (raw j) (degree j) := Subtype.ext (rep j)
      have vanish := killed j
      change liftDegree F _ (rows j) = 0 at vanish
      rwa [eq,liftDegree_atDegree,atDegree_zero_iff] at vanish
    intro p hp ne a
    constructor
    · intro cert
      by_contra! small
      have zero : (certificates F t).mkQ p = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
        (certificates_mono F (by omega : a ≤ t) cert)
      have h : (⟨p,hp⟩ : S) = 0 := independentCoordinates (by simpa using zero)
      exact ne (congrArg Subtype.val h)
    · intro large
      exact certificates_mono F large (upper hp)

theorem final_constant_degree {F : Fin (r+1) → Poly K r} (H : ReturnHypotheses F) (a : ℕ) :
    (1 : Poly K r) ∈ certificates F a ↔ r+2 ≤ a := by
  apply certificate_degree_one F (r+1)
  · simpa using (H.symmetric 0 (by omega)).1
  · exact H.hilbert _

end F4Support.AffineReturns
