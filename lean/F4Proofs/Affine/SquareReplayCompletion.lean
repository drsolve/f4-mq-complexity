import F4Proofs.Affine.SquareReplayTrace

namespace F4Support.AffineReturns.SquareReplay

open MvPolynomial DegreeCompletion ResidualEchelon

variable {K : Type*} [Field K] {r : ℕ} {m : MonomialOrder (Fin r)}
variable (graded : ∀ u v : Exp r, u.degree < v.degree → m.toSyn u < m.toSyn v)

private theorem range_get (L : List (Poly K r)) : Set.range L.get = {f | f ∈ L} :=
  Set.ext fun _ => List.mem_iff_get.symm

/-- Regular quadratic highest parts exclude any nonzero affine ideal
element of degree below two, including a cancellation in the input echelon. -/
private theorem no_linear {F : List (Poly K r)} (quad : ∀ f ∈ F, f.totalDegree ≤ 2)
    (reg : RingTheory.Sequence.IsWeaklyRegular (Poly K r) (F.map (homogeneousComponent 2)))
    {p : Poly K r} (hp : p ∈ Ideal.ofList F) (low : p.totalDegree < 2) : p = 0 := by
  by_contra nz
  let Q := F.map (homogeneousComponent 2)
  have qhom (i : Fin Q.length) : (Q.get i).IsHomogeneous 2 := by
    obtain ⟨g, _, eq⟩ := List.mem_map.mp (List.get_mem Q i)
    exact eq ▸ homogeneousComponent_isHomogeneous 2 g
  have ideal := (regular_highest_parts F quad reg).symbol hp le_rfl
  change highest p ∈ Ideal.span {v | v ∈ Q} at ideal
  rw [← range_get] at ideal
  have inRows := (mem_macaulayRows_iff Q.get (fun _ => 2) qhom
    (homogeneousComponent_isHomogeneous p.totalDegree p)).mpr ideal
  have vanish : macaulayRows Q.get (fun _ => 2) p.totalDegree ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, u, deg, _⟩
    change u.degree + 2 = p.totalDegree at deg
    omega
  exact highest_ne_zero nz ((Submodule.mem_bot K).mp (vanish inRows))

include graded in
theorem quadratic_opening (F : List (Poly K r)) (quad : ∀ f ∈ F, f.totalDegree ≤ 2)
    (reg : RingTheory.Sequence.IsWeaklyRegular (Poly K r) (F.map (homogeneousComponent 2))) :
    let A := extract m F
    let L := extract m (F.map (homogeneousComponent 2))
    A.map highest = L ∧ (∀ p ∈ A, p ∈ Ideal.ofList F) ∧ Input m (Ideal.ofList F) L := by
  intro A L
  let Q := F.map (homogeneousComponent 2)
  let S := (Ideal.ofList F).restrictScalars K ⊓ restrictTotalDegree (Fin r) K 2
  have start (p) (hp : p ∈ F) : p ∈ S :=
    ⟨Ideal.subset_span hp, (mem_restrictTotalDegree ..).mpr (quad p hp)⟩
  have fit (p) (hp : p ∈ S) : p.totalDegree ≤ 2 := (mem_restrictTotalDegree ..).mp hp.2
  have degree (p) (hp : p ∈ S) (nz : p ≠ 0) : p.totalDegree = 2 :=
    (fit p hp).eq_of_not_lt (fun lt => nz (no_linear quad reg hp.1 lt))
  have inj : Set.InjOn (homogeneousComponent 2) (S : Set (Poly K r)) := by
    intro p hp q hq eq
    by_contra ne
    have diff := sub_ne_zero.mpr ne
    have deg := degree _ (S.sub_mem hp hq) diff
    exact highest_ne_zero diff (by rw [deg, map_sub, eq, sub_self])
  obtain ⟨monicA, _, spaceA⟩ := extract_spec m F
  have mem := (spaceA S).mpr start
  have tops : A.map highest = A.map (homogeneousComponent 2) := List.map_congr_left fun p hp =>
    congrArg (fun n => homogeneousComponent n p) (degree p (mem p hp) (monicA p hp).ne_zero)
  refine ⟨tops.trans (project_echelon m graded fit inj F start), fun p hp => (mem p hp).1, ?_⟩
  obtain ⟨one, sorted, space⟩ := extract_spec m Q
  have eqIdeal : Ideal.ofList Q = Ideal.span (Set.range L.get) := by
    rw [range_get]
    apply le_antisymm <;> apply Ideal.span_le.mpr
    · exact (space ((Ideal.ofList L).restrictScalars K)).mp (fun p hp => Ideal.subset_span hp)
    · exact (space ((Ideal.ofList Q).restrictScalars K)).mpr (fun p hp => Ideal.subset_span hp)
  refine ⟨eqIdeal ▸ regular_highest_parts F quad reg, one, ?_, ?_⟩
  · intro p hp q hq equal
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hq
    rcases lt_trichotomy i j with lt | eq | gt
    · exact ((sorted.rel_get_of_lt lt).ne (congrArg m.toSyn equal.symm)).elim
    · exact congrArg L.get eq
    · exact ((sorted.rel_get_of_lt gt).ne (congrArg m.toSyn equal)).elim
  · intro p hp
    have hom : p.IsHomogeneous 2 := (space (homogeneousSubmodule (Fin r) K 2)).mpr (by
      rintro v hv
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hv
      exact homogeneousComponent_isHomogeneous 2 f) p hp
    have nz := m.coeff_degree_ne_zero_iff.mpr (one p hp).ne_zero
    have deg : (m.degree p).degree = 2 := by
      simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hom nz
    exact deg ▸ hom

include graded in
/-- From raw quadrics through any finite homogeneous trace. At termination
the replayed rows have a head divisor for every nonzero affine ideal element. -/
theorem square_replay_complete (F : List (Poly K r)) (quad : ∀ f ∈ F, f.totalDegree ≤ 2)
    (reg : RingTheory.Sequence.IsWeaklyRegular (Poly K r) (F.map (homogeneousComponent 2)))
    {h : RoundState r K} (trace : LearnedRun m (extract m (F.map (homogeneousComponent 2))) h) :
    ∃ a, Replayed m (Ideal.ofList F) (extract m F) a h ∧ Matches a h ∧
      (∀ g ∈ a.rows, g ∈ Ideal.ofList F) ∧
      (h.queue = ∅ → ∀ p ∈ Ideal.ofList F, p ≠ 0 → ∃ g ∈ a.rows, m.degree g ≤ m.degree p) := by
  obtain ⟨eq, inIdeal, input⟩ := quadratic_opening graded F quad reg
  rw [← eq] at trace input
  obtain ⟨a, history, synced, inside, run⟩ := replay_run graded _ inIdeal input trace
  refine ⟨a, history, synced, inside, ?_⟩
  intro empty p hp nz
  obtain ⟨g, hg, dvd⟩ := run.complete_skipped_degree input.distinct input.monic input.hom
    (by simp [empty]) (homogeneousComponent_isHomogeneous p.totalDegree p) (highest_ne_zero nz)
    (input.filtered.symbol hp le_rfl)
  rw [← synced.rows] at hg
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hg
  exact ⟨v, hv, by simpa only [head_top graded v, (highest_pivot m graded nz).1] using dvd⟩

end F4Support.AffineReturns.SquareReplay
