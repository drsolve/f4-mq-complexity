import F4Proofs.Affine.AffineReturnSequence
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace F4Support.AffineReturns
open MvPolynomial Finset
open scoped Classical

variable {K : Type*} [Field K] {r : ℕ}
private noncomputable abbrev unitExp (i : Fin r) : Fin r →₀ ℕ := Finsupp.single i 1
private noncomputable abbrev mon (q : Fin r →₀ ℕ) : Poly K r := monomial q 1

private theorem mon_step (i : Fin r) (q : Fin r →₀ ℕ) :
    mon (unitExp i + q) = (X i : Poly K r) * mon q := by
  change monomial _ 1 = monomial _ 1 * monomial _ 1
  rw [monomial_mul,one_mul]

private theorem split_exp {q : Fin r →₀ ℕ} (pos : 0 < q.degree) :
    ∃ i v, q = unitExp i + v := by
  have nz : q ≠ 0 := fun h => by simp [h] at pos
  obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp nz
  exact ⟨i,q-unitExp i,(add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr hi))).symm⟩

private theorem common_factor {q v : Fin r →₀ ℕ} {i j : Fin r}
    (h : unitExp i + q = unitExp j + v) (diff : i ≠ j) :
    ∃ w, q = unitExp j + w ∧ v = unitExp i + w := by
  have atj := DFunLike.congr_fun h j
  simp [unitExp,Finsupp.single_eq_of_ne diff.symm] at atj
  have dvd : unitExp j ≤ q := Finsupp.single_le_iff.mpr (by omega)
  let w := q-unitExp j
  have eq : unitExp j + w = q := add_tsub_cancel_of_le dvd
  refine ⟨w,eq.symm,?_⟩
  apply add_left_cancel (a := unitExp j)
  rw [← h,← eq,add_left_comm]

/-- Two polynomial linear maps agreeing on the monomials of a slice agree
on all polynomials of bounded degree, over fields of any characteristic. -/
private theorem agree_bounded {V : Type*} [AddCommGroup V] [Module K V]
    (L R : Poly K r →ₗ[K] V) (d : ℕ)
    (h : ∀ q : Fin r →₀ ℕ, q.degree ≤ d → L (mon q) = R (mon q))
    (p : Poly K r) (hp : p.totalDegree ≤ d) : L p = R p := by
  classical
  conv_lhs => rw [p.as_sum,map_sum]
  conv_rhs => rw [p.as_sum,map_sum]
  apply sum_congr rfl
  intro q hq
  have eq : monomial q (coeff q p) = coeff q p • mon q := by simp [mon,smul_monomial]
  rw [eq,map_smul,map_smul,h q ((le_totalDegree hq).trans hp)]

private noncomputable def monomialLinearMap {V : Type*} [AddCommGroup V] [Module K V]
    (read : (Fin r →₀ ℕ) → V) : Poly K r →ₗ[K] V :=
  (basisMonomials (Fin r) K).constr K read

private theorem monomialLinearMap_apply {V : Type*} [AddCommGroup V] [Module K V]
    (read : (Fin r →₀ ℕ) → V) (q) : monomialLinearMap (K := K) read (mon q) = read q :=
  (basisMonomials (Fin r) K).constr_basis K read q

set_option maxHeartbeats 2000000 in
/-- Extend a linear reading of degree d+1 to degree d+2. At a top
monomial the choice of which variable to strip is immaterial precisely
when the readings agree on the common multiple of two variables. -/
private theorem extend_reading {V : Type*} [AddCommGroup V] [Module K V]
    (d : ℕ) (L : Poly K r →ₗ[K] V) (U : Fin r → Poly K r →ₗ[K] V)
    (low : ∀ (i : Fin r) (q : Fin r →₀ ℕ), q.degree ≤ d → U i (mon q) = L (X i * mon q))
    (cross : ∀ (i j : Fin r) (w : Fin r →₀ ℕ), w.degree ≤ d →
      U i (X j * mon w) = U j (X i * mon w)) :
    ∃ E : Poly K r →ₗ[K] V,
      (∀ p, p.totalDegree ≤ d+1 → E p = L p) ∧
      ∀ i p, p.totalDegree ≤ d+1 → E (X i * p) = U i p := by
  classical
  let top (q : Fin r →₀ ℕ) := ∃ i v, q = unitExp i + v
  let read (q : Fin r →₀ ℕ) : V := if q.degree ≤ d+1 then L (mon q)
    else if h : top q then U h.choose (mon h.choose_spec.choose) else 0
  let E := monomialLinearMap (K := K) read
  have value (q) : E (mon q) = read q := monomialLinearMap_apply (K := K) read q
  refine ⟨E,agree_bounded E L _ (fun q h => by rw [value]; simp [read,h]),?_⟩
  intro i p hp
  refine agree_bounded (E.comp (LinearMap.mulLeft K (X i))) (U i) (d+1) ?_ p hp
  intro q hq
  change E (X i * mon q) = U i (mon q)
  rw [← mon_step,value]
  by_cases h : q.degree ≤ d
  · rw [low i q h,← mon_step]
    simp [read,unitExp,show 1+q.degree ≤ d+1 by omega]
  have high : ¬ (unitExp i+q).degree ≤ d+1 := by simp [unitExp]; omega
  have t : top (unitExp i+q) := ⟨i,q,rfl⟩
  simp only [read,if_neg high,dif_pos t]
  have consistent (j : Fin r) (v : Fin r →₀ ℕ) (eq : unitExp i + q = unitExp j + v) :
      U j (mon v) = U i (mon q) := by
    by_cases same : i = j
    · subst j
      exact congrArg (fun w => U i (mon w)) (add_left_cancel eq).symm
    obtain ⟨w,left,right⟩ := common_factor eq same
    have wd := congrArg Finsupp.degree left
    simp [unitExp] at wd
    rw [right,left,mon_step,mon_step]
    exact cross _ _ w (by omega)
  exact consistent _ _ t.choose_spec.choose_spec

private theorem commute_lift (F : Fin (r+1) → Poly K r) (a : ℕ) (i : Fin r)
    (x : piece F a) :
    nextZ F (a+1) (mulVariable F a i x) = mulVariable F (a+1) i (nextZ F a x) := by
  obtain ⟨_,p,hp,rfl⟩ := x
  rfl

private theorem commute_variables (F : Fin (r+1) → Poly K r) (a : ℕ) (i j : Fin r)
    (x : piece F a) :
    mulVariable F (a+1) i (mulVariable F a j x) =
      mulVariable F (a+1) j (mulVariable F a i x) := by
  obtain ⟨_,p,hp,rfl⟩ := x
  apply Subtype.ext
  exact congrArg (certificates F _).mkQ (mul_left_comm (X i) (X j) p)

abbrev KernelGenerated (F : Fin (r+1) → Poly K r) (a : ℕ) : Prop :=
  (⨆ i, (LinearMap.ker (nextZ F a)).map (mulVariable F a i)) =
    LinearMap.ker (nextZ F (a+1))

set_option maxHeartbeats 700000 in
/-- Once the section has vanished in two successive layers, the kernel
in the next degree is generated by variable multiples of the previous
kernel. Quadratic input relations suffice for this implication. -/
theorem kernelGenerated_of_surjective (F : Fin (r+1) → Poly K r)
    (quadratic : ∀ i, (F i).totalDegree ≤ 2) (b : ℕ)
    (before : Function.Surjective (nextZ F b))
    (after : Function.Surjective (nextZ F (b+1))) : KernelGenerated F (b+1) := by
  classical
  let a := b+1
  let W := ⨆ i, (LinearMap.ker (nextZ F a)).map (mulVariable F a i)
  have forward : W ≤ LinearMap.ker (nextZ F (a+1)) := by
    apply iSup_le
    rintro i _ ⟨x,hx,rfl⟩
    rw [LinearMap.mem_ker,commute_lift,LinearMap.mem_ker.mp hx,map_zero]
  apply le_antisymm forward
  obtain ⟨project,hproject⟩ := (piece F (a+1)).subtype.exists_leftInverse_of_injective
    (piece F (a+1)).ker_subtype
  let read := project.comp (certificates F (a+1)).mkQ
  have eval (p : Poly K r) (fit : p.totalDegree ≤ a+1) : read p = atDegree F _ p fit :=
    LinearMap.congr_fun hproject (atDegree F _ p fit)
  obtain ⟨back,hback⟩ := (nextZ F a).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr after)
  let U (i : Fin r) := W.mkQ.comp ((mulVariable F a i).comp back)
  have lift (i) (x : piece F a) : U i (nextZ F a x) = W.mkQ (mulVariable F a i x) := by
    change W.mkQ (mulVariable F a i (back (nextZ F a x))) = _
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [← map_sub]
    apply (le_iSup (fun j => (LinearMap.ker (nextZ F a)).map (mulVariable F a j)) i)
    refine ⟨_,?_,rfl⟩
    change nextZ F a (back (nextZ F a x) - x) = 0
    rw [map_sub,← LinearMap.comp_apply,hback]
    simp
  let L := W.mkQ.comp read
  have bound (q : Fin r →₀ ℕ) : (mon q : Poly K r).totalDegree ≤ q.degree := totalDegree_monomial_le _ _
  have step (i p) (fit : p.totalDegree ≤ a) :
      U i (read p) = L (X i * p) := by
    have h := congrArg (U i) (eval p (fit.trans (Nat.le_succ a)))
    rw [← liftDegree_atDegree F (Nat.le_succ a) p fit] at h
    rw [h,lift,mulVariable_atDegree]
    exact (congrArg W.mkQ (eval _ _)).symm
  have cross (i j) (q : Fin r →₀ ℕ) (fit : q.degree ≤ a) :
      U i (read (X j * mon q)) = U j (read (X i * mon q)) := by
    let x := atDegree F a (mon q) ((bound q).trans fit)
    obtain ⟨y,hy⟩ := before x
    have eq (k) : read (X k * mon q) = nextZ F a (mulVariable F b k y) := by
      rw [commute_lift,hy]
      have hdeg := (bound q).trans fit
      exact eval _ ((totalDegree_mul ..).trans (by rw [totalDegree_X]; omega))
    rw [eq,eq,lift,lift,commute_variables]
  obtain ⟨E,low,mult⟩ := extend_reading a L (fun i => (U i).comp read)
    (fun i q fit => step i _ ((bound q).trans fit)) cross
  rintro ⟨_,p,hp,rfl⟩ hk
  have fit := (mem_restrictTotalDegree _ _ _).mp hp
  change nextZ F (a+1) (atDegree F (a+1) p fit) = 0 at hk
  rw [show nextZ F (a+1) (atDegree F _ p fit) = atDegree F (a+2) p (fit.trans (Nat.le_succ _)) from rfl,atDegree_zero_iff] at hk
  obtain ⟨c,hc,relation⟩ := hk
  have kill (k) (q : Fin r →₀ ℕ) (cap : q.degree+2 ≤ a+2) : E (mon q * F k) = 0 := by
    have gen : F k ∈ certificates F 2 := by
      refine ⟨Pi.single k 1,fun j => ?_,?_⟩
      · by_cases h : j=k <;> simp [h]
      · rw [sum_eq_single k] <;> simp_all
    have old (v : Fin r →₀ ℕ) (hd : v.degree+2 ≤ a+1) :
        read (mon v * F k) = 0 := by
      have hc' := multiply_certificate F gen (mon v)
      have deg := bound v
      change project ((certificates F (a+1)).mkQ _) = 0
      have eq : (certificates F (a+1)).mkQ (mon v * F k) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (certificates_mono F (by omega) hc')
      rw [eq,map_zero]
    by_cases small : q.degree+2 ≤ a+1
    · rw [low _ ((totalDegree_mul ..).trans ((Nat.add_le_add (bound q) (quadratic k)).trans small))]
      change W.mkQ (read _) = 0
      rw [old q small,map_zero]
    obtain ⟨i,v,rfl⟩ := split_exp (q := q) (by dsimp [a] at *; omega)
    simp [unitExp] at cap
    have hv : v.degree+2 ≤ a+1 := by omega
    rw [mon_step,mul_assoc,mult _ _ ((totalDegree_mul ..).trans ((Nat.add_le_add (bound v) (quadratic k)).trans hv))]
    change U i (read _) = 0
    rw [old v hv,map_zero]
  have zero : E p = 0 := by
    rw [← relation,map_sum]
    apply sum_eq_zero
    intro k _
    rw [(c k).as_sum,sum_mul,map_sum]
    apply sum_eq_zero
    intro q hq
    have ne : c k ≠ 0 := fun eq => by simp [eq] at hq
    have cap := (hc k).resolve_left ne
    have le : q.degree ≤ (c k).totalDegree := le_totalDegree hq
    have eq : monomial q (coeff q (c k)) = coeff q (c k) • (mon q : Poly K r) := by simp [mon,smul_monomial]
    rw [eq,smul_mul_assoc,map_smul,kill k q (by omega),smul_zero]
  apply (Submodule.Quotient.mk_eq_zero W).mp
  exact (congrArg W.mkQ (eval p fit)).symm.trans ((low p fit).symm.trans zero)

end F4Support.AffineReturns
