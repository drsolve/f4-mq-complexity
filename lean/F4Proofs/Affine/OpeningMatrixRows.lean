import F4Proofs.Affine.OpeningPending

namespace F4Support.AffineReturns
open Finset MvPolynomial DegreeCompletion Pairs OpeningMatrix
open scoped Classical
variable {K : Type*} [Field K] {r k : ℕ}

theorem project_divides {v u : Mono (r+1)} (free : v (Fin.last r) = 0) :
    v ≤ u ↔ project v ≤ project u :=
  ⟨fun h j => h j.castSucc,fun h j => Fin.lastCases (by simp [free]) (fun i => h i) j⟩

/-- With free stored heads, all earliest-divisor choices and recursive tails
commute with projection, for arbitrary compatible seed and tail sets. -/
private theorem project_columns (head : Fin k → Mono (r+1)) (tail : Fin k → Set (Mono (r+1)))
    (seeds : Set (Mono (r+1))) (free : ∀ i, head i (Fin.last r) = 0) (v : Mono r) :
    PreColumn (project ∘ head) (fun i => project '' tail i) (project '' seeds) v ↔
      ∃ u, PreColumn head tail seeds u ∧ project u = v := by
  constructor
  · intro h
    induction h with
    | seed h => obtain ⟨u,hu,rfl⟩ := h; exact ⟨u,.seed hu,rfl⟩
    | @reduce c i t _ dvd first term ih =>
      obtain ⟨u,hu,rfl⟩ := ih
      obtain ⟨w,hw,rfl⟩ := term
      exact ⟨_,.reduce hu ((project_divides (free i)).mpr dvd)
        (fun j hj h => first j hj ((project_divides (free j)).mp h)) hw,rfl⟩
  · rintro ⟨u,h,rfl⟩
    induction h with
    | seed h => exact .seed ⟨_,h,rfl⟩
    | @reduce u i t _ dvd first term ih =>
      exact .reduce ih ((project_divides (free i)).mp dvd)
        (fun j hj h => first j hj ((project_divides (free j)).mpr h)) ⟨_,term,rfl⟩

private def terms {n : ℕ} (g : Poly K n) : Set (Mono n) := {u | ∃ a ∈ g.support, (a : Mono n) = u}

private theorem projected_terms {g : Poly K (r+1)} {d} (hom : g.IsHomogeneous d) :
    terms (setLastOne g) = project '' terms g := by
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨w,hw,rfl⟩ := support_specializes hu
    exact ⟨_,⟨w,hw,rfl⟩,rfl⟩
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨dropExp w,mem_support_iff.mpr ((coeff_specialize_at hom hw).symm ▸ mem_support_iff.mp hw),rfl⟩

theorem project_half {m : MonomialOrder (Fin (r+1))} {a : MonomialOrder (Fin r)}
    (g : Poly K (r+1)) (head : a.degree (setLastOne g) = dropExp (m.degree g)) (T : Exp (r+1)) :
    setLastOne (halfRow m g T) = halfRow a (setLastOne g) (dropExp T) := by
  rw [halfRow,map_mul,setLastOne_monomial,halfRow,head]
  have sub : dropExp (T - m.degree g) = dropExp T - dropExp (m.degree g) := by ext i; rfl
  rw [sub]

private def seedTerms {n : ℕ} (seeds : Set (Poly K n)) : Set (Mono n) :=
  {u | ∃ f ∈ seeds, u ∈ terms f}

/-- Specializing a homogeneous symbolic matrix yields exactly the polynomial
rows produced by preprocessing its specialized seeds in insertion order. -/
theorem specialize_matrix_rows {m : MonomialOrder (Fin (r+1))} {a : MonomialOrder (Fin r)}
    (stored : Fin k → Poly K (r+1)) (seeds : Set (Poly K (r+1)))
    (hom : ∀ i, (stored i).IsHomogeneous (m.degree (stored i)).degree)
    (head : ∀ i, a.degree (setLastOne (stored i)) = dropExp (m.degree (stored i)))
    (free : ∀ i, m.degree (stored i) (Fin.last r) = 0)
    {d : ℕ} (seedHom : ∀ g ∈ seeds, g.IsHomogeneous d) :
    setLastOne '' matrixRows m stored seeds =
      matrixRows a (fun i => setLastOne (stored i)) (setLastOne '' seeds) := by
  let h := fun i => (m.degree (stored i) : Mono (r+1))
  have ea : (fun i => (a.degree (setLastOne (stored i)) : Mono r)) = project ∘ h := by
    funext i; rw [head]; rfl
  have et : (fun i => terms (setLastOne (stored i))) = fun i => project '' terms (stored i) :=
    funext fun i => projected_terms (hom i)
  have es : seedTerms (setLastOne '' seeds) = project '' seedTerms seeds := by
    ext v
    constructor
    · rintro ⟨_,⟨g,hg,rfl⟩,hv⟩
      obtain ⟨u,hu,rfl⟩ := projected_terms (seedHom g hg) ▸ hv
      exact ⟨u,⟨g,hg,hu⟩,rfl⟩
    · rintro ⟨u,⟨g,hg,hu⟩,rfl⟩
      exact ⟨_,⟨g,hg,rfl⟩,(projected_terms (seedHom g hg)).symm ▸ ⟨u,hu,rfl⟩⟩
  have present (T : Exp r) : presentColumn a (fun i => setLastOne (stored i)) (setLastOne '' seeds) T ↔
      ∃ U : Exp (r+1), presentColumn m stored seeds U ∧ dropExp U = T := by
    change PreColumn _ (fun i => terms (setLastOne (stored i))) (seedTerms (setLastOne '' seeds)) _ ↔ _
    rw [ea,et,es,project_columns h _ _ free]
    exact ⟨fun ⟨u,hu,eq⟩ => ⟨Finsupp.equivFunOnFinite.symm u,hu,Finsupp.ext (congrFun eq)⟩,
      fun ⟨u,hu,eq⟩ => ⟨u,hu,congrArg (fun x : Exp r => (x : Mono r)) eq⟩⟩
  have div (i : Fin k) (U : Exp (r+1)) :
      m.degree (stored i) ≤ U ↔ a.degree (setLastOne (stored i)) ≤ dropExp U := by
    rw [head]; exact project_divides (free i)
  ext p
  constructor
  · rintro ⟨g,hs | ⟨U,hU,i,dvd,first,rfl⟩,rfl⟩
    · exact Or.inl ⟨_,hs,rfl⟩
    · exact Or.inr ⟨_,(present _).mpr ⟨U,hU,rfl⟩,i,(div i U).mp dvd,
        fun j hj hw => first j hj ((div j U).mpr hw),(project_half _ (head i) U).symm⟩
  · rintro (⟨g,hg,rfl⟩ | ⟨T,hT,i,dvd,first,rfl⟩)
    · exact ⟨_,Or.inl hg,rfl⟩
    · obtain ⟨U,hU,rfl⟩ := (present T).mp hT
      exact ⟨_,Or.inr ⟨U,hU,i,(div i U).mpr dvd,fun j hj hw => first j hj ((div j U).mp hw),rfl⟩,
        project_half _ (head i) U⟩

end F4Support.AffineReturns
