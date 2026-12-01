import F4Proofs.Homogeneous.IdealCompletion
import F4Proofs.Affine.AffineFirstFall

namespace F4Support.DegreeCompletion

open Mono MvPolynomial Pairs SquareMQ Finset

variable {K : Type*} [Field K] {r : ℕ} {m : MonomialOrder (Fin (r+1))}
variable {L : List (MvPolynomial (Fin (r+1)) K)} {s : RoundState (r+1) K}

/-- Earlier actual homogeneous batches retain no head involving the last
variable under the square staircase hypothesis on the homogenized ideal. -/
theorem MatrixRun.early_free {d : ℕ} (run : MatrixRun m L s) (B : MatrixRound m s d)
    (distinct : Set.InjOn m.degree {f | f ∈ L}) (one : ∀ f ∈ L, m.Monic f)
    (hom : ∀ f ∈ L, f.IsHomogeneous (m.degree f).degree)
    (selected : (selectedEdges s d).Nonempty) (minimum : ∀ p ∈ s.queue, d ≤ (mlcm p.1 p.2).deg)
    (square : SquareStaircase (homogeneousHeads m (Ideal.span (Set.range L.get))))
    (early : d ≤ r+1-(r+1)/2) {u : Mono (r+1)} (mem : u ∈ headsOf m B.newRows) :
    u (Fin.last r) = 0 := by
  obtain ⟨f,hf,eq⟩ := List.mem_map.mp mem
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_filter.mp hf).1
  have deg : u.deg = d := eq ▸ (exp_degree _).trans (B.degree i)
  exact no_early_last_generator square
    ((run.new_minimal B distinct one hom selected minimum deg).mp mem).1 (deg ▸ early)

/-- The first-fall matrix retains exactly the reflected standard layer at its
last-variable pivots. Earlier batches are excluded using the actual queue
degrees, rather than assuming that these heads are new. -/
theorem MatrixRun.first_fall_pivots {p a : ℕ} (run : MatrixRun m L s)
    (B : MatrixRound m s (p+a+1)) (positive : 0 < p) (center : 2*p+a = r+1)
    (inputDegree : ∀ f ∈ L, (m.degree f).degree < p+a+1)
    (distinct : Set.InjOn m.degree {f | f ∈ L}) (one : ∀ f ∈ L, m.Monic f)
    (hom : ∀ f ∈ L, f.IsHomogeneous (m.degree f).degree)
    (selected : (selectedEdges s (p+a+1)).Nonempty)
    (minimum : ∀ e ∈ s.queue, p+a+1 ≤ (mlcm e.1 e.2).deg)
    (square : SquareStaircase (homogeneousHeads m (Ideal.span (Set.range L.get)))) (u : Mono (r+1)) :
    (u ∈ headsOf m B.newRows ∧ 0 < u (Fin.last r)) ↔
      ∃ v ∈ prefixSlice (homogeneousHeads m (Ideal.span (Set.range L.get))) r p,
        u = lastString (Fin.last r) v (a+1) := by
  have reflect := reflected_affine_heads square positive center u
  constructor
  · rintro ⟨mem,last⟩
    obtain ⟨f,hf,eq⟩ := List.mem_map.mp mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_filter.mp hf).1
    have deg : u.deg = p+a+1 := eq ▸ (exp_degree _).trans (B.degree i)
    exact reflect.mp ⟨((run.new_minimal B distinct one hom selected minimum deg).mp mem).1,deg,last⟩
  · intro h
    obtain ⟨minimal,deg,last⟩ := reflect.mpr h
    refine ⟨(run.new_minimal B distinct one hom selected minimum deg).mpr ⟨minimal,?_⟩,last⟩
    rintro mem
    obtain ⟨g,hg,eq⟩ := List.mem_map.mp mem
    have small : (m.degree g).degree < p+a+1 := by
      rcases run.older_degrees g hg with input | prev
      · exact inputDegree _ input
      · obtain ⟨edge,h⟩ := selected
        exact (mem_filter.mp h).2 ▸ prev edge (mem_filter.mp h).1
    have same := (exp_degree (m.degree g)).symm.trans ((congrArg Mono.deg eq).trans deg)
    exact small.ne same

end F4Support.DegreeCompletion
