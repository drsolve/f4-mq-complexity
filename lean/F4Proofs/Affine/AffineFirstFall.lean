import F4Proofs.Affine.AffineReturns
import F4Proofs.Staircase.LastBound
import F4Proofs.Overdetermined.OverProfile

namespace F4Support.SquareMQ

open Mono Finset
open scoped Classical

/-- For the stronger hypothesis on the homogenized initial ideal, all
last-variable generators in degree n-p+1 are exactly the shifted
z-free standards of degree p. At p=floor(n/2) these are the first-fall
heads, with one power of z in even dimension and two in odd dimension. -/
theorem reflected_affine_heads {r p a : ℕ} {B : Set (Mono (r+1))}
    (hB : SquareStaircase B) (hp : 0 < p) (center : 2*p+a = r+1) (g : Mono (r+1)) :
    (Minimal B g ∧ g.deg = p+a+1 ∧ 0 < g (Fin.last r)) ↔
    ∃ s ∈ prefixSlice B r p, g = lastString (Fin.last r) s (a+1) := by
  let k := Fin.last r
  have prev := square_reflection hB (p+a) (by omega) (by omega)
  rw [show r+1-(p+a)=p by omega, show 2*(p+a)-(r+1)=a by omega] at prev
  constructor
  · rintro ⟨minimal,gd,last⟩
    obtain ⟨w,gw,ws,_⟩ := factor_minimal_last (k := k) minimal (inLevel_top g) last
    have wd : w.deg = p+a := by have h := deg_timesVar k w; rw [gw,gd] at h; omega
    have wm : w ∈ standardSlice B (p+a) := mem_filter.mpr ⟨mem_degSlice.mpr wd,ws⟩
    rw [prev] at wm
    obtain ⟨s,sm,sw⟩ := mem_image.mp wm
    have sd := mem_degSlice.mp (mem_filter.mp sm).1
    have ss := (mem_filter.mp sm).2
    have eq : g = lastString k s (a+1) := by rw [← gw,← sw]; rfl
    have free : s k = 0 := by
      by_contra nz
      let u : Mono (r+1) := fun j => s j - if j = k then 1 else 0
      have us : u ≤ s := fun j => Nat.sub_le ..
      have raised : timesVar k u = s := by
        funext j
        by_cases jk : j=k
        · subst j; simp [u,timesVar]; omega
        · simp [u,timesVar,jk]
      have ud : u.deg = p-1 := by have := deg_timesVar k u; rw [raised,sd] at this; omega
      have um : u ∈ standardSlice B (p-1) := mem_filter.mpr
        ⟨mem_degSlice.mpr ud,fun mem => ss (hB.1 _ mem _ us)⟩
      have next := square_reflection hB (p+a+1) (by omega) (by omega)
      rw [show r+1-(p+a+1)=p-1 by omega,show 2*(p+a+1)-(r+1)=a+2 by omega] at next
      have gu : lastString k u (a+2) = g := by
        rw [eq,← raised]
        funext j
        by_cases jk : j=k
        · simp [string_apply,timesVar,jk]; omega
        · simp [string_apply,timesVar,jk]
      have gm : g ∈ standardSlice B (p+a+1) := next ▸ mem_image.mpr ⟨u,um,gu⟩
      exact (mem_filter.mp gm).2 minimal.1
    refine ⟨s,mem_prefixSlice.mpr ⟨sd,ss,?_⟩,eq⟩
    intro j hj
    have jk : j = k := Fin.ext (by dsimp [k]; omega)
    simpa [jk] using free
  · rintro ⟨s,sm,rfl⟩
    obtain ⟨sd,ss,sl⟩ := mem_prefixSlice.mp sm
    have free : s k = 0 := sl k le_rfl
    have ws : lastString k s a ∈ standardSlice B (p+a) :=
      prev ▸ mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_degSlice.mpr sd,ss⟩,rfl⟩
    have gd : (lastString k s (a+1)).deg = p+a+1 := by rw [string_degree,sd]; omega
    have last : lastString k s (a+1) k = a+1 := by simp [string_apply,free]
    have enter : lastString k s (a+1) ∈ B := by
      by_contra std
      have h := standard_last_power hB std
      change 2*(lastString k s (a+1)).deg-(r+1) ≤ lastString k s (a+1) k at h
      omega
    exact ⟨minimal_of_times_last_mem hB (k := k) (inLevel_top _)
      (mem_filter.mp ws).2 enter,gd,by change 0 < lastString k s (a+1) k; omega⟩

/-- No earlier generator can involve the homogenizing variable. The
last-variable generator rank window would require a binomial decrease
before the central plateau ends. -/
theorem no_early_last_generator {r : ℕ} {B : Set (Mono (r+1))} (hB : SquareStaircase B)
    {g : Mono (r+1)} (minimal : Minimal B g) (early : g.deg ≤ r+1-(r+1)/2) :
    g (Fin.last r) = 0 := by
  by_contra nz
  have window := minimal_rank_window hB (k := Fin.last r) minimal (inLevel_top _)
    (Nat.pos_of_ne_zero nz)
  simp only [Fin.val_last,prefix_top,hB.2.2] at window
  obtain ⟨w,gw,_,_⟩ := factor_minimal_last (k := Fin.last r) minimal (inLevel_top _)
    (Nat.pos_of_ne_zero nz)
  have degree := deg_timesVar (Fin.last r) w
  rw [gw] at degree
  have growth : (r+1).choose w.deg ≤ (r+1).choose (w.deg+1) := by
    by_cases low : w.deg < (r+1)/2
    · exact Nat.choose_le_succ_of_lt_half_left low
    · have eq : r+1-w.deg = w.deg+1 := by omega
      exact (eq ▸ Nat.choose_symm (show w.deg ≤ r+1 by omega)).symm.le
  rw [degree,Nat.add_sub_cancel] at window
  exact (lt_of_le_of_lt window.1 window.2).not_ge growth

/-- Realize the square reflection as an equivalence of the two standard
monomial bases. Here 2b ≤ n, and the action is multiplication by z^(n−2b). -/
noncomputable def symmetricStandards {r b : ℕ} {B : Set (Mono (r+1))}
    (hB : SquareStaircase B) (low : 2*b ≤ r+1) :
    (standardSlice B b) ≃ (standardSlice B (r+1-b)) := by
  classical
  have reflect := square_reflection hB (r+1-b) (by omega) (by omega)
  rw [show r+1-(r+1-b)=b by omega,show 2*(r+1-b)-(r+1)=r+1-2*b by omega] at reflect
  let f (v : Mono (r+1)) := lastString (Fin.last r) v (r+1-2*b)
  let lift (v : standardSlice B b) : standardSlice B (r+1-b) :=
    ⟨f v.val, reflect ▸ mem_image.mpr ⟨v.val,v.property,rfl⟩⟩
  exact Equiv.ofBijective lift ⟨fun _ _ eq => Subtype.ext (string_injective _ _ (congrArg Subtype.val eq)),
    fun w => by
      have hw : w.val ∈ (standardSlice B b).image f := by rw [← reflect]; exact w.property
      obtain ⟨v,hv,eq⟩ := mem_image.mp hw
      exact ⟨⟨v,hv⟩,Subtype.ext eq⟩⟩

@[simp] theorem symmetricStandards_val {r b : ℕ} {B : Set (Mono (r+1))}
    (hB : SquareStaircase B) (low : 2*b ≤ r+1) (v : standardSlice B b) :
    (symmetricStandards hB low v).val = lastString (Fin.last r) v.val (r+1-2*b) := rfl

/-- Transfer the monomial reflection to multiplication on the quotient.
With actual standard-monomial bases only the action on a representative
is needed. The symmetric-degree isomorphism is then a conclusion. -/
theorem reflected_multiplication_bijective {K U V : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    {r b : ℕ} {B : Set (Mono (r+1))} (hB : SquareStaircase B) (low : 2*b ≤ r+1)
    (source : Module.Basis (standardSlice B b) K U)
    (target : Module.Basis (standardSlice B (r+1-b)) K V) (mulZ : U →ₗ[K] V)
    (action : ∀ v, mulZ (source v) = target (symmetricStandards hB low v)) :
    Function.Bijective mulZ := by
  let reflected := source.equiv target (symmetricStandards hB low)
  have eq : mulZ = reflected.toLinearMap := by
    apply source.ext
    intro i
    simpa [reflected] using action i
  rw [eq]
  exact reflected.bijective

/-- The once-differenced row used by the overdetermined staircase library
is exactly the standard-layer formula used in the affine return count. -/
theorem one_extra_return_layer (n e : ℕ) :
    Over.positiveRow n 1 e = F4Support.AffineReturns.layer n e := by
  cases e with
  | zero => exact Over.row_zero n 1
  | succ e =>
    change Over.positiveRow n (0+1) (e+1) = n.choose (e+1)-n.choose e
    rw [Over.row_diff,Over.row_binomial,Over.row_binomial]

end F4Support.SquareMQ
