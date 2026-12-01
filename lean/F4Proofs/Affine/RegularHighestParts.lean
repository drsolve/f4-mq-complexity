import F4Proofs.Affine.AffineCertificates
import F4Proofs.Homogeneous.HomogeneousRows
import Mathlib.RingTheory.Regular.RegularSequence

namespace F4Support.AffineReturns.SquareReplay

open MvPolynomial Finset

variable {K : Type*} [Field K] {r : ℕ}

theorem highest_ne_zero {p : Poly K r} (nz : p ≠ 0) :
    homogeneousComponent p.totalDegree p ≠ 0 := by
  obtain ⟨u, mem, degree⟩ := p.support.exists_mem_eq_sup (Finsupp.support_nonempty_iff.mpr nz)
    (fun u => u.degree)
  change p.totalDegree = u.degree at degree
  intro zero
  have h := congrArg (coeff u) zero
  rw [coeff_homogeneousComponent, if_pos degree.symm, coeff_zero] at h
  exact mem_support_iff.mp mem h

private theorem drop_degree {p : Poly K r} {d : ℕ} (fit : p.totalDegree ≤ d)
    (zero : homogeneousComponent d p = 0) : p = 0 ∨ p.totalDegree < d := by
  by_cases nz : p = 0
  · exact Or.inl nz
  · exact Or.inr (lt_of_le_of_ne fit (fun eq => highest_ne_zero nz (eq ▸ zero)))

/-- At the sum of two degree bounds only the two bounding components
contribute, even when either bound is strict. -/
theorem component_mul {p q : Poly K r} {a b : ℕ} (hp : p.totalDegree ≤ a)
    (hq : q.totalDegree ≤ b) : homogeneousComponent (a+b) (p*q) =
      homogeneousComponent a p * homogeneousComponent b q := by
  let P := homogeneousComponent a p
  let Q := homogeneousComponent b q
  have ph : P.IsHomogeneous a := homogeneousComponent_isHomogeneous ..
  have qh : Q.IsHomogeneous b := homogeneousComponent_isHomogeneous ..
  have remove (v : Poly K r) (d : ℕ) (fit : v.totalDegree ≤ d) :
      let w := homogeneousComponent d v
      v-w = 0 ∨ (v-w).totalDegree < d := by
    intro w
    apply drop_degree ((totalDegree_sub ..).trans (max_le fit
      (homogeneousComponent_isHomogeneous d v).totalDegree_le))
    rw [map_sub, homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous d v)]
    simp
  have small₁ : homogeneousComponent (a+b) ((p-P)*q) = 0 := by
    rcases remove p a hp with z | lt
    · change p-P = 0 at z; simp [z]
    · exact homogeneousComponent_eq_zero _ _ ((totalDegree_mul ..).trans_lt (Nat.add_lt_add_of_lt_of_le lt hq))
  have small₂ : homogeneousComponent (a+b) (P*(q-Q)) = 0 := by
    rcases remove q b hq with z | lt
    · change q-Q = 0 at z; simp [z]
    · exact homogeneousComponent_eq_zero _ _ ((totalDegree_mul ..).trans_lt (Nat.add_lt_add_of_le_of_lt ph.totalDegree_le lt))
  rw [show p*q = (p-P)*q + P*(q-Q) + P*Q by ring, map_add, map_add, small₁, small₂,
    zero_add, zero_add, homogeneousComponent_of_mem (ph.mul qh), if_pos rfl]

/-- The degree-n symbol of each bounded affine ideal element belongs to Q,
and each homogeneous element of Q lifts within the same degree bound. -/
structure FilteredIdeals (I Q : Ideal (Poly K r)) : Prop where
  symbol : ∀ {n} {p : Poly K r}, p ∈ I → p.totalDegree ≤ n → homogeneousComponent n p ∈ Q
  lift : ∀ n {q : Poly K r}, q ∈ Q →
    ∃ p ∈ I, p.totalDegree ≤ n ∧ homogeneousComponent n p = homogeneousComponent n q

private theorem bounded_multiplier {I Q : Ideal (Poly K r)} (old : FilteredIdeals I Q)
    {f : Poly K r} {e : ℕ} (hf : f.totalDegree ≤ e)
    (regular : ∀ b, b * homogeneousComponent e f ∈ Q → b ∈ Q)
    {n : ℕ} (p : Poly K r) (hp : p.totalDegree ≤ n) (b : Poly K r) (rep : p-b*f ∈ I) :
    ∃ c : Poly K r, p-c*f ∈ I ∧ (c = 0 ∨ c.totalDegree + e ≤ n) := by
  classical
  by_cases done : b = 0 ∨ b.totalDegree + e ≤ n
  · exact ⟨b, rep, done⟩
  · push Not at done
    let t := b.totalDegree + e
    have high : n < t := done.2
    have bound := (totalDegree_sub p (b*f)).trans (max_le (hp.trans high.le)
      ((totalDegree_mul b f).trans (Nat.add_le_add_left hf _)))
    have cancel := old.symbol rep bound
    rw [map_sub, homogeneousComponent_eq_zero _ _ (hp.trans_lt high),
      component_mul le_rfl hf, zero_sub, neg_mem_iff] at cancel
    have mem := regular _ cancel
    obtain ⟨a, amem, fit, top⟩ := old.lift b.totalDegree mem
    rw [homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous ..), if_pos rfl] at top
    have lower := drop_degree ((totalDegree_sub b a).trans (max_le le_rfl fit))
      (by rw [map_sub, top, sub_self])
    have next : p-(b-a)*f ∈ I := by
      rw [show p-(b-a)*f = (p-b*f)+a*f by ring]
      exact I.add_mem rep (I.mul_mem_right f amem)
    rcases lower with z | lt
    · exact ⟨_, next, Or.inl z⟩
    · exact bounded_multiplier old hf regular p hp (b-a) next
termination_by b.totalDegree

/-- Adjoin one polynomial whose highest form is a non-zero-divisor modulo
the preceding highest forms. Cancelling the highest component of an
oversized multiplier strictly decreases its degree. -/
theorem FilteredIdeals.adjoin {I Q : Ideal (Poly K r)} (old : FilteredIdeals I Q)
    {f : Poly K r} (e : ℕ) (hf : f.totalDegree ≤ e)
    (regular : ∀ b, b * homogeneousComponent e f ∈ Q → b ∈ Q) :
    FilteredIdeals (I ⊔ Ideal.span {f}) (Q ⊔ Ideal.span {homogeneousComponent e f}) := by
  let q := homogeneousComponent e f
  have qh : q.IsHomogeneous e := homogeneousComponent_isHomogeneous ..
  constructor
  · intro n p mem fit
    obtain ⟨a, ha, bf, hbf, eq⟩ := Submodule.mem_sup.mp mem
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hbf
    have rep : p-b*f ∈ I := by simpa [← eq, mul_comm] using ha
    obtain ⟨c, hc, zero | bound⟩ := bounded_multiplier old hf regular p fit b rep
    · subst c
      exact Ideal.mem_sup_left (old.symbol (by simpa using hc) fit)
    · have cb := (totalDegree_mul c f).trans ((Nat.add_le_add_left hf _).trans bound)
      have top := old.symbol hc ((totalDegree_sub ..).trans (max_le fit cb))
      have en : n-e+e = n := by omega
      have prod : homogeneousComponent n (c*f) = homogeneousComponent (n-e) c * q := by
        simpa only [en, q] using component_mul (show c.totalDegree ≤ n-e by omega) hf
      rw [map_sub, prod] at top
      have side : homogeneousComponent (n-e) c * q ∈ Ideal.span ({q} : Set (Poly K r)) :=
        Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton q))
      simpa using Submodule.add_mem_sup top side
  · intro n h mem
    obtain ⟨a, ha, bq, hbq, eq⟩ := Submodule.mem_sup.mp mem
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hbq
    -- Take only the degree n part of the multiplier times the homogeneous input.
    have homogeneous := congrArg (homogeneousComponent n) eq
    rw [map_add] at homogeneous
    have expanded : homogeneousComponent n (q*b) =
        ∑ u ∈ b.support, homogeneousComponent n (q*monomial u (coeff u b)) := by
      conv_lhs => rw [b.as_sum, mul_sum, map_sum]
    let c := if e ≤ n then homogeneousComponent (n-e) b else 0
    have eqc : homogeneousComponent n (q*b) = c*q := by
      rw [expanded]
      dsimp only [c]
      split_ifs with en
      · rw [homogeneousComponent_apply, sum_mul, sum_filter]
        apply sum_congr rfl
        intro u hu
        rw [homogeneousComponent_of_mem (qh.mul (isHomogeneous_monomial _ (rfl : u.degree = _)))]
        by_cases same : u.degree = n-e
        · rw [if_pos (show n = e + u.degree by omega), if_pos same, mul_comm]
        · rw [if_neg (show n ≠ e + u.degree by omega), if_neg same]
      · rw [zero_mul]
        apply sum_eq_zero
        intro u hu
        rw [homogeneousComponent_of_mem (qh.mul (isHomogeneous_monomial _ (rfl : u.degree = _)))]
        simp [show n ≠ e + u.degree by omega]
    change homogeneousComponent n a + homogeneousComponent n (q*b) = homogeneousComponent n h at homogeneous
    rw [eqc] at homogeneous
    obtain ⟨v, hv, vfit, vtop⟩ := old.lift n ha
    have fc : (c*f).totalDegree ≤ n ∧ homogeneousComponent n (c*f) = c*q := by
      by_cases en : e ≤ n
      · have ch : c.IsHomogeneous (n-e) := by simpa [c, en] using homogeneousComponent_isHomogeneous (n-e) b
        have sum : n-e+e = n := by omega
        refine ⟨(totalDegree_mul ..).trans (sum ▸ Nat.add_le_add ch.totalDegree_le hf), ?_⟩
        simpa only [sum, homogeneousComponent_of_mem ch, if_true, q] using component_mul ch.totalDegree_le hf
      · simp [c, en]
    refine ⟨v+c*f, Submodule.add_mem_sup hv (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton f))),
      (totalDegree_add ..).trans (max_le vfit fc.1), ?_⟩
    rw [map_add, vtop, fc.2, homogeneous]

open RingTheory.Sequence

/-- The highest-degree ideal lemma for regular quadratic highest parts.
The weaker non-zero-divisor condition at each prefix already suffices.
Linear and constant coefficients may be chosen arbitrarily. -/
theorem regular_highest_parts (F : List (Poly K r))
    (quadratic : ∀ f ∈ F, f.totalDegree ≤ 2)
    (regular : IsWeaklyRegular (Poly K r) (F.map (homogeneousComponent 2))) :
    FilteredIdeals (Ideal.ofList F) (Ideal.ofList (F.map (homogeneousComponent 2))) := by
  induction F using List.reverseRecOn with
  | nil =>
    simp only [List.map_nil, Ideal.ofList_nil]
    constructor
    · intro n p hp _; rw [Ideal.mem_bot.mp hp, map_zero]; exact zero_mem _
    · intro n q hq
      exact ⟨0, zero_mem _, by simp, by rw [Ideal.mem_bot.mp hq]⟩
  | append_singleton F f ih =>
    simp only [List.map_append, List.map_singleton] at regular ⊢
    obtain ⟨prior, last⟩ := (isWeaklyRegular_append_iff ..).mp regular
    have cancel := (isWeaklyRegular_singleton_iff ..).mp last
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at cancel
    simp only [Ideal.mul_top, smul_eq_mul] at cancel
    simp only [List.forall_mem_append, List.forall_mem_singleton] at quadratic
    simp only [Ideal.ofList_append, Ideal.ofList_singleton]
    exact (ih quadratic.1 prior).adjoin 2 quadratic.2 (fun b hb => cancel b (by simpa only [mul_comm b] using hb))

/-- The ideal generated by all highest forms in the affine ideal is the
ideal generated by the quadratic highest parts of the given input. -/
theorem highest_forms_ideal (F : List (Poly K r)) (quadratic : ∀ f ∈ F, f.totalDegree ≤ 2)
    (regular : IsWeaklyRegular (Poly K r) (F.map (homogeneousComponent 2))) :
    Ideal.span {q | ∃ p ∈ Ideal.ofList F, p ≠ 0 ∧ homogeneousComponent p.totalDegree p = q} =
      Ideal.ofList (F.map (homogeneousComponent 2)) := by
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro _ ⟨p, hp, _, rfl⟩
    exact (regular_highest_parts F quadratic regular).symbol hp le_rfl
  · intro q hq
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
    by_cases z : homogeneousComponent 2 f = 0
    · rw [z]; exact zero_mem _
    · have deg := (quadratic f hf).eq_of_not_lt (fun lt => z (homogeneousComponent_eq_zero _ _ lt))
      exact Ideal.subset_span ⟨f, Ideal.subset_span hf, fun eq => z (by simp [eq]), by rw [deg]⟩

end F4Support.AffineReturns.SquareReplay
