import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace F4Support.AffineReturns

open Finset MvPolynomial
variable {K : Type*} [Field K] {r s : ℕ}

abbrev Poly (K : Type*) [Field K] (r : ℕ) := MvPolynomial (Fin r) K

/-- Input certificates of degree at most d for quadrics. The coefficients
of a representation are polynomials, with zero coefficients allowed at d<2. -/
def certificates (F : Fin s → Poly K r) (d : ℕ) : Submodule K (Poly K r) where
  carrier := {p | ∃ a : Fin s → Poly K r,
    (∀ i, a i = 0 ∨ (a i).totalDegree + 2 ≤ d) ∧ ∑ i, a i * F i = p}
  zero_mem' := ⟨0, fun _ => Or.inl rfl, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    refine ⟨a+b, fun i => ?_, by simp [add_mul, sum_add_distrib]⟩
    rcases ha i with zero | le
    · simpa [zero] using hb i
    rcases hb i with zero | le'
    · exact Or.inr (by simpa [zero] using le)
    · exact Or.inr (by
        change (a i + b i).totalDegree + 2 ≤ d
        have := totalDegree_add (a i) (b i)
        omega)
  smul_mem' := by
    rintro c _ ⟨a,ha,rfl⟩
    refine ⟨c • a, fun i => ?_, by simp [smul_sum]⟩
    rcases ha i with zero | le
    · exact Or.inl (by simp [zero])
    · exact Or.inr ((Nat.add_le_add_right (totalDegree_smul_le c (a i)) 2).trans le)

/-- For quadratic input the multiplier bound is exactly the manuscript's
bound on the degree of every summand of the input representation. -/
theorem certificate_iff_representation {F : Fin s → Poly K r}
    (quadrics : ∀ i, (F i).totalDegree = 2) (p : Poly K r) (d : ℕ) :
    p ∈ certificates F d ↔ ∃ a : Fin s → Poly K r,
      (∀ i, (a i * F i).totalDegree ≤ d) ∧ ∑ i, a i * F i = p := by
  have bounds (a : Fin s → Poly K r) (i) :
      (a i = 0 ∨ (a i).totalDegree + 2 ≤ d) ↔ (a i * F i).totalDegree ≤ d := by
    by_cases zero : a i = 0
    · simp [zero]
    · have ne : F i ≠ 0 := by
        intro h
        have := quadrics i
        simp [h] at this
      simp [zero,totalDegree_mul_of_isDomain zero ne,quadrics]
  constructor <;> rintro ⟨a,ha,eq⟩
  · exact ⟨a,fun i => (bounds a i).mp (ha i),eq⟩
  · exact ⟨a,fun i => (bounds a i).mpr (ha i),eq⟩

theorem certificates_mono (F : Fin s → Poly K r) {a b : ℕ} (h : a ≤ b) :
    certificates F a ≤ certificates F b := by
  rintro _ ⟨c,hc,rfl⟩
  exact ⟨c, fun i => (hc i).imp_right (fun le => le.trans h), rfl⟩

theorem multiply_certificate (F : Fin s → Poly K r) {d : ℕ} {g : Poly K r}
    (cert : g ∈ certificates F d) (q : Poly K r) :
    q*g ∈ certificates F (d+q.totalDegree) := by
  obtain ⟨c,hc,rfl⟩ := cert
  refine ⟨fun i => q*c i, fun i => ?_, by simp [mul_sum, mul_assoc]⟩
  dsimp only
  rcases hc i with zero | le
  · exact Or.inl (by rw [zero,mul_zero])
  · exact Or.inr (by have := totalDegree_mul q (c i); omega)

/-- Subtracting a combination of certified reducer multiples leaves
the quotient class of an actual polynomial row unchanged. -/
theorem clear_certified_reducers {ι : Type*} [Fintype ι] (F : Fin s → Poly K r)
    (t : ℕ) (g : Poly K r) (q reducer : ι → Poly K r) (c : ι → K) (d : ι → ℕ)
    (cert : ∀ i, reducer i ∈ certificates F (d i))
    (budget : ∀ i, d i + (q i).totalDegree ≤ t) :
    (certificates F t).mkQ (g - ∑ i, c i • (q i * reducer i)) =
      (certificates F t).mkQ g := by
  have hz : (∑ i, c i • (q i * reducer i)) ∈ certificates F t :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ <|
      certificates_mono F (budget i) (multiply_certificate F (cert i) _))
  rw [map_sub, show (certificates F t).mkQ (∑ i, c i • (q i * reducer i)) = 0 from
    (Submodule.Quotient.mk_eq_zero _).mpr hz, sub_zero]

/-- Degree-a homogeneous classes represented in affine coordinates:
polynomials of degree at most a modulo degree-a input certificates. -/
noncomputable def piece (F : Fin s → Poly K r) (a : ℕ) :=
  (restrictTotalDegree (Fin r) K a).map (certificates F a).mkQ

noncomputable def atDegree (F : Fin s → Poly K r) (a : ℕ) (p : Poly K r)
    (hp : p.totalDegree ≤ a) : piece F a :=
  ⟨(certificates F a).mkQ p, p, (mem_restrictTotalDegree _ _ _).mpr hp, rfl⟩

theorem atDegree_zero_iff (F : Fin s → Poly K r) (a : ℕ) (p : Poly K r) (hp) :
    atDegree F a p hp = 0 ↔ p ∈ certificates F a := by
  change (⟨_,_⟩ : piece F a) = 0 ↔ _
  rw [Subtype.ext_iff]
  exact Submodule.Quotient.mk_eq_zero _

/-- Multiplying by z^(b-a) in fixed-degree homogenized coordinates leaves
the affine representative unchanged and enlarges the certificate budget. -/
noncomputable def liftDegree (F : Fin s → Poly K r) {a b : ℕ} (h : a ≤ b) :
    piece F a →ₗ[K] piece F b := by
  let f := (certificates F a).mapQ (certificates F b) LinearMap.id (certificates_mono F h)
  refine (f.comp (piece F a).subtype).codRestrict _ ?_
  rintro ⟨_,p,hp,rfl⟩
  exact ⟨p, (mem_restrictTotalDegree _ _ _).mpr (((mem_restrictTotalDegree _ _ _).mp hp).trans h),rfl⟩

@[simp] theorem liftDegree_atDegree (F : Fin s → Poly K r) {a b : ℕ} (h : a ≤ b)
    (p : Poly K r) (hp : p.totalDegree ≤ a) :
    liftDegree F h (atDegree F a p hp) = atDegree F b p (hp.trans h) := rfl

theorem liftDegree_comp (F : Fin s → Poly K r) {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c)
    (v : piece F a) :
    liftDegree F bc (liftDegree F ab v) = liftDegree F (ab.trans bc) v := by
  obtain ⟨_,p,_,rfl⟩ := v
  rfl

/-- Surjectivity of a symmetric power factors through every upper-side
one-step multiplication, including the odd-dimensional central step. -/
theorem liftDegree_onto_upper (F : Fin s → Poly K r) (n a : ℕ) (upper : n ≤ 2*a+1)
    (inside : a < n)
    (symmetric : ∀ b (low : 2*b ≤ n), Function.Surjective
      (liftDegree F (show b ≤ n-b by omega))) :
    Function.Surjective (liftDegree F (Nat.le_succ a)) := by
  let b := n-(a+1)
  have ba : b ≤ a := by dsimp [b]; omega
  have low : 2*b ≤ n := by dsimp [b]; omega
  have reflDegree : n-b = a+1 := by dsimp [b]; omega
  have onto : Function.Surjective (liftDegree F (ba.trans (Nat.le_succ a))) := by
    have transport (d : ℕ) (hd : d = n-b) (bd : b ≤ d) :
        Function.Surjective (liftDegree F bd) := by
      subst d
      exact symmetric b low
    exact transport (a+1) reflDegree.symm _
  intro y
  obtain ⟨u,rfl⟩ := onto y
  exact ⟨liftDegree F ba u, liftDegree_comp F ba (Nat.le_succ a) u⟩

/-- Multiplication by an affine variable on the bounded certificate quotients. -/
noncomputable def mulVariable (F : Fin s → Poly K r) (a : ℕ) (i : Fin r) :
    piece F a →ₗ[K] piece F (a+1) := by
  let mul : Poly K r →ₗ[K] Poly K r := LinearMap.mulLeft K (X i)
  have well : certificates F a ≤ (certificates F (a+1)).comap mul := by
    intro p hp
    change X i * p ∈ certificates F (a+1)
    simpa using multiply_certificate F hp (X i)
  let f := (certificates F a).mapQ (certificates F (a+1)) mul well
  refine (f.comp (piece F a).subtype).codRestrict _ ?_
  rintro ⟨_,p,hp,rfl⟩
  refine ⟨X i * p, (mem_restrictTotalDegree _ _ _).mpr ?_,rfl⟩
  have deg := (mem_restrictTotalDegree _ _ _).mp hp
  have := totalDegree_mul (X i : Poly K r) p
  simp only [totalDegree_X] at this
  omega

theorem mulVariable_atDegree (F : Fin s → Poly K r) (a : ℕ) (i : Fin r)
    (p : Poly K r) (hp : p.totalDegree ≤ a) :
    mulVariable F a i (atDegree F a p hp) =
      atDegree F (a+1) (X i * p) (by
        have := totalDegree_mul (X i : Poly K r) p
        simp only [totalDegree_X] at this
        omega) := rfl

instance finite_piece (F : Fin s → Poly K r) (a : ℕ) : Module.Finite K (piece F a) :=
  inferInstanceAs (Module.Finite K (Submodule.map _ _))

/-- The symmetric-degree injection at b=0 and the CI Hilbert dimension in
degree n+1 imply the minimum input certificate degree of 1. -/
theorem certificate_degree_one (F : Fin s → Poly K r) (n : ℕ)
    (symmZero : Function.Injective (liftDegree F (Nat.zero_le n)))
    (hilbert : Module.finrank K (piece F (n+1)) = n.choose (n+1)) (a : ℕ) :
    (1 : Poly K r) ∈ certificates F a ↔ n+1 ≤ a := by
  have oneDeg (b : ℕ) : (1 : Poly K r).totalDegree ≤ b := by simp
  have nonzero : atDegree F 0 1 (oneDeg 0) ≠ 0 := by
    intro eq
    obtain ⟨c,hc,one⟩ := (atDegree_zero_iff ..).mp eq
    have vanish (i) : c i = 0 := (hc i).resolve_right (by omega)
    simp [vanish] at one
  have noCert : (1 : Poly K r) ∉ certificates F n := by
    intro hc
    apply nonzero
    apply symmZero
    rw [map_zero,liftDegree_atDegree,atDegree_zero_iff]
    exact hc
  have dimZero : Module.finrank K (piece F (n+1)) = 0 := by simpa using hilbert
  have sub : Subsingleton (piece F (n+1)) := Module.finrank_zero_iff.mp dimZero
  have finalCert := (atDegree_zero_iff F (n+1) 1 (oneDeg _)).mp (Subsingleton.elim _ _)
  exact ⟨fun hc => by
    by_contra! small
    exact noCert (certificates_mono F (by omega : a ≤ n) hc),
    fun large => certificates_mono F large finalCert⟩

end F4Support.AffineReturns
