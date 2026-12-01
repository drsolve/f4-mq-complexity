import F4Proofs.Affine.SquareReplayProjection
import F4Proofs.Affine.SquareReplayEchelon

namespace F4Support.AffineReturns.SquareReplay

open MvPolynomial DegreeCompletion ResidualEchelon Pairs

variable {K : Type*} [Field K] {r d : ℕ} {m : MonomialOrder (Fin r)}
variable (graded : ∀ u v : Exp r, u.degree < v.degree → m.toSyn u < m.toSyn v)

private noncomputable abbrev projectPair (p : PolyPair r K) : PolyPair r K := (highest p.1, highest p.2)

structure Matches (a h : RoundState r K) : Prop where
  rows : a.rows.map highest = h.rows
  queue : a.queue = h.queue
  processed : projectPair '' a.processed = h.processed

include graded in
theorem head_top (p : Poly K r) : m.degree (highest p) = m.degree p := by
  by_cases nz : p = 0
  · simp [nz, highest]
  · exact (highest_pivot m graded nz).1

include graded in
private theorem heads_top (L : List (Poly K r)) : headsOf m (L.map highest) = headsOf m L := by
  simp [headsOf, List.map_map, Function.comp_def, head_top graded]

include graded in
theorem matches_initial (L : List (Poly K r)) :
    Matches (initialState m L) (initialState m (L.map highest)) :=
  ⟨rfl, by simp [initialState, heads_top graded], Set.image_empty _⟩

private theorem Matches.edges {a h : RoundState r K} (matchRows : Matches a h) :
    selectedEdges a d = selectedEdges h d := by simp [selectedEdges, matchRows.queue]

include graded in
theorem Matches.pairs {a h : RoundState r K} (M : Matches a h) :
    projectPair '' selectedRows m a d = selectedRows m h d := by
  have heads (p : PolyPair r K) : pairHeads m (projectPair p) = pairHeads m p := by
    simp [pairHeads, head_top graded]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨M.rows ▸ List.mem_map_of_mem hq.1, M.rows ▸ List.mem_map_of_mem hq.2.1,
      heads q ▸ M.edges ▸ hq.2.2⟩
  · rintro ⟨left, right, edge⟩
    rw [← M.rows] at left right
    obtain ⟨f, hf, eqf⟩ := List.mem_map.mp left
    obtain ⟨g, hg, eqg⟩ := List.mem_map.mp right
    have eq : projectPair (f,g) = p := Prod.ext eqf eqg
    exact ⟨(f,g), ⟨hf, hg, by rw [← heads, eq, M.edges]; exact edge⟩, eq⟩

include graded in
private theorem half_degree {p : Poly K r} (nz : p ≠ 0) {u : Exp r} (dvd : m.degree p ≤ u) :
    (halfRow m p u).totalDegree ≤ u.degree := by
  have deg := congrArg Finsupp.degree (tsub_add_cancel_of_le dvd)
  rw [map_add] at deg
  exact (totalDegree_mul _ _).trans ((Nat.add_le_add_right
    (totalDegree_monomial_le (u-m.degree p) (1 : K)) _).trans_eq
    (by rw [← highest_degree m graded p nz]; exact deg))

private theorem lcm_degree {a : RoundState r K} {p : PolyPair r K}
    (hp : p ∈ selectedRows m a d) : (pairLcm m p).degree = d :=
  (exp_degree _).symm.trans (Finset.mem_filter.mp hp.2.2).2

include graded in
private theorem pair_half_top {a : RoundState r K} {p : PolyPair r K} (hp : p ∈ selectedRows m a d)
    (nz : ∀ f ∈ a.rows, f ≠ 0) (side : Bool) :
    let f := if side then p.2 else p.1
    homogeneousComponent d (halfRow m f (pairLcm m p)) =
      halfRow m (highest f) (pairLcm m (projectPair p)) := by
  have eq : pairLcm m (projectPair p) = pairLcm m p := by simp [pairLcm, head_top graded]
  rw [eq, ← lcm_degree hp]
  cases side
  · exact project_halfRow m graded (nz _ hp.1) le_sup_left
  · exact project_halfRow m graded (nz _ hp.2.1) le_sup_right

include graded in
theorem Matches.seeds {a h : RoundState r K} (M : Matches a h) (nz : ∀ f ∈ a.rows, f ≠ 0) :
    (homogeneousComponent d) '' pairSeeds m (selectedRows m a d) = pairSeeds m (selectedRows m h d) := by
  rw [← M.pairs graded]
  ext v
  constructor
  · rintro ⟨_, ⟨p, hp, left | right⟩, rfl⟩
    · exact ⟨_, ⟨p,hp,rfl⟩, Or.inl (left ▸ (pair_half_top graded hp nz false).symm)⟩
    · exact ⟨_, ⟨p,hp,rfl⟩, Or.inr (right ▸ (pair_half_top graded hp nz true).symm)⟩
  · rintro ⟨_, ⟨p,hp,rfl⟩, left | right⟩
    · exact ⟨_, ⟨p, hp, Or.inl rfl⟩, (pair_half_top graded hp nz false).trans left⟩
    · exact ⟨_, ⟨p, hp, Or.inr rfl⟩, (pair_half_top graded hp nz true).trans right⟩

/-- Fixed original target indices and their choice of pair half before elimination. -/
structure Target where
  left : ℕ
  right : ℕ
  useRight : Bool

noncomputable def Target.pair (t : Target) (rows : List (Poly K r)) : PolyPair r K :=
  (rows[t.left]?.getD 0, rows[t.right]?.getD 0)

noncomputable def Target.row (t : Target) (m : MonomialOrder (Fin r)) (rows : List (Poly K r)) :=
  let p := t.pair rows
  halfRow m (if t.useRight then p.2 else p.1) (pairLcm m p)

def Target.Valid (t : Target) (m : MonomialOrder (Fin r)) (h : RoundState r K) (d : ℕ) : Prop :=
  t.left < h.rows.length ∧ t.right < h.rows.length ∧ pairHeads m (t.pair h.rows) ∈ selectedEdges h d

include graded in
private theorem target_match {a h : RoundState r K} (M : Matches a h) {t : Target}
    (valid : t.Valid m h d) (nz : ∀ f ∈ a.rows, f ≠ 0) :
    t.row m a.rows ∈ pairSeeds m (selectedRows m a d) ∧
    homogeneousComponent d (t.row m a.rows) = t.row m h.rows := by
  have len := congrArg List.length M.rows
  simp only [List.length_map] at len
  have l : t.left < a.rows.length := len ▸ valid.1
  have rr : t.right < a.rows.length := len ▸ valid.2.1
  have eq : projectPair (t.pair a.rows) = t.pair h.rows := by
    rw [← M.rows]
    simp [Target.pair, l, rr]
  have e : pairHeads m (projectPair (t.pair a.rows)) = pairHeads m (t.pair a.rows) := by
    simp [pairHeads, head_top graded]
  have sel : t.pair a.rows ∈ selectedRows m a d :=
    ⟨by simp [Target.pair, l, List.getElem_mem], by simp [Target.pair, rr, List.getElem_mem],
     by rw [← e, eq, M.edges]; exact valid.2.2⟩
  constructor
  · refine ⟨_, sel, ?_⟩
    cases hs : t.useRight <;> simp [Target.row, hs]
  · change homogeneousComponent d _ = halfRow m _ _
    rw [← eq]
    cases hs : t.useRight <;> simpa [Target.row, hs] using
      pair_half_top graded sel nz (side := t.useRight)

include graded in
theorem Target.Valid.affine_seed {a h : RoundState r K} (M : Matches a h) {t : Target}
    (valid : t.Valid m h d) (nz : ∀ f ∈ a.rows, f ≠ 0) :
    t.row m a.rows ∈ pairSeeds m (selectedRows m a d) := (target_match graded M valid nz).1

noncomputable def advance (m : MonomialOrder (Fin r)) (a : RoundState r K) (d : ℕ)
    (out : List (Poly K r)) : RoundState r K :=
  ⟨a.rows ++ out, insertLayer (headsOf m a.rows) (a.queue \ selectedEdges a d) (headsOf m out),
    a.processed ∪ selectedRows m a d⟩

include graded in
private theorem Matches.advance {a h : RoundState r K} (M : Matches a h) (B : MatrixRound m h d)
    (out : List (Poly K r)) (tops : out.map highest = B.newRows) :
    Matches (SquareReplay.advance m a d out) B.next := by
  refine ⟨by simp [SquareReplay.advance, MatrixRound.next, M.rows, tops], ?_, ?_⟩
  · change insertLayer _ (a.queue \ selectedEdges a d) _ = insertLayer _ (h.queue \ selectedEdges h d) _
    rw [← M.rows, ← tops, heads_top graded, heads_top graded, M.edges, M.queue]
  · exact (Set.image_union ..).trans (congrArg₂ (· ∪ ·) M.processed (M.pairs graded))

/-- A homogeneous trace records which original pair halves it retained and
the ordinary Schur echelon it inserted. Every field refers to the learning run. -/
structure Learned (m : MonomialOrder (Fin r)) (h : RoundState r K) (d : ℕ) where
  matrix : MatrixRound m h d
  symbolic : SymbolicBatch m h.rows.get (Ideal.ofList h.rows) (pairSeeds m (selectedRows m h d)) d
  targets : List Target
  rankSize : targets.length = matrix.newRows.length
  valid : ∀ t ∈ targets, t.Valid m h d
  output : extract m (targets.map (fun t => sweep symbolic.reducers (t.row m h.rows))) = matrix.newRows

include graded in
private theorem reducers_of_lists {a h : RoundState r K} (M : Matches a h)
    {I Q : Ideal (Poly K r)} {seeds hs : Set (Poly K r)} (se : homogeneousComponent d '' seeds = hs)
    (A : SymbolicBatch m a.rows.get I seeds d) (B : SymbolicBatch m h.rows.get Q hs d)
    (nz : ∀ f ∈ a.rows, f ≠ 0) (small : ∀ p ∈ seeds, p.totalDegree ≤ d) :
    topReducers d A.reducers = B.reducers := by
  subst hs
  have aux {k n : ℕ} (F : Fin k → Poly K r) (G : Fin n → Poly K r)
      (eq : k = n) (maps : ∀ i, G (i.cast eq) = highest (F i))
      (nonzero : ∀ i, F i ≠ 0) (X : SymbolicBatch m F I seeds d)
      (Y : SymbolicBatch m G Q (homogeneousComponent d '' seeds) d) :
      topReducers d X.reducers = Y.reducers := by
    subst n
    have same : G = highest ∘ F := funext maps
    subst G
    exact independent_reducers m graded F seeds nonzero small X Y
  have len : a.rows.length = h.rows.length := (List.length_map _).symm.trans (congrArg List.length M.rows)
  apply aux a.rows.get h.rows.get len _ (fun i => nz _ (List.get_mem ..)) A B
  intro i
  change h.rows[i.val]'(_) = highest (a.rows[i.val])
  simp [← M.rows]

/-- Data at the homogeneous input echelon and the degree filtration of
the affine ideal. Regular quadratic highest parts supply the filtration. -/
structure Input (m : MonomialOrder (Fin r)) (I : Ideal (Poly K r)) (L : List (Poly K r)) : Prop where
  filtered : FilteredIdeals I (Ideal.span (Set.range L.get))
  monic : ∀ f ∈ L, m.Monic f
  distinct : Set.InjOn m.degree {f | f ∈ L}
  hom : ∀ f ∈ L, f.IsHomogeneous (m.degree f).degree

include graded in
/-- Replay an independently learned round and update the affine storage.
Only the homogeneous trace specifies the targets and their order. -/
theorem Learned.replay {a h : RoundState r K} {I : Ideal (Poly K r)} {L : List (Poly K r)}
    (R : Learned m h d) (M : Matches a h) (input : Input m I L) (run : MatrixRun m L h)
    (minimum : ∀ e ∈ h.queue, d ≤ (mlcm e.1 e.2).deg) (inside : ∀ f ∈ a.rows, f ∈ I) :
    ∃ out : List (Poly K r), Matches (advance m a d out) R.matrix.next ∧
      (∀ f ∈ out, f ∈ I) ∧
      ∃ A : SymbolicBatch m a.rows.get I (pairSeeds m (selectedRows m a d)) d,
        let raw := R.targets.map (fun t => t.row m a.rows)
        let cols := Finset.univ.biUnion (fun i : Fin raw.length => (raw.get i).support)
        out = extract m (raw.map (sweep (prune A.reducers cols))) := by
  let inv := run.invariant input.distinct input.monic input.hom
  have one (f) (hf : f ∈ a.rows) : m.Monic f := by
    have hm := inv.monic _ (M.rows ▸ List.mem_map_of_mem hf : highest f ∈ h.rows)
    have nz : f ≠ 0 := fun z => hm.ne_zero (by simp [highest, z])
    change m.leadingCoeff f = 1
    rw [← (highest_pivot m graded nz).2]; exact hm.leadingCoeff_eq_one
  have nz (f) (hf : f ∈ a.rows) := (one f hf).ne_zero
  let seed := pairSeeds m (selectedRows m a d)
  have valid (p) (hp : p ∈ seed) : p ∈ I ∧ p.totalDegree ≤ d := by
    obtain ⟨q, hq, left | right⟩ := hp
    · exact left ▸ ⟨I.mul_mem_left _ (inside _ hq.1),
        (half_degree graded (nz _ hq.1) le_sup_left).trans_eq (lcm_degree hq)⟩
    · exact right ▸ ⟨I.mul_mem_left _ (inside _ hq.2.1),
        (half_degree graded (nz _ hq.2.1) le_sup_right).trans_eq (lcm_degree hq)⟩
  let A := symbolicBatch m a.rows.get I seed (fun i => one _ (List.get_mem ..))
    (fun i => inside _ (List.get_mem ..))
    (fun i => (highest_degree m graded _ (nz _ (List.get_mem ..))).symm.le)
    (fun p hp => (valid p hp).2)
  have reducers := reducers_of_lists graded M (M.seeds graded nz) A R.symbolic nz (fun p hp => (valid p hp).2)
  have old : Set.range (fun i => m.degree (a.rows.get i)) = m.degree '' {f | f ∈ h.rows} := by
    ext u
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, M.rows ▸ List.mem_map_of_mem (List.get_mem ..), head_top graded _⟩
    · rintro ⟨f, hf, rfl⟩
      rw [← M.rows] at hf
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
      exact ⟨i, (head_top graded _).symm⟩
  let S := residualSpace I (Set.range (fun i => m.degree (a.rows.get i))) d
  have inj : Set.InjOn (homogeneousComponent d) (S : Set (Poly K r)) := by
    unfold S
    rw [old]
    exact top_injective_on_residuals run input.monic input.distinct input.hom minimum input.filtered
  let raw := R.targets.map (fun t => t.row m a.rows)
  have start (p) (hp : p ∈ raw) : p ∈ I ∧ p.totalDegree ≤ d ∧ p.support ⊆ A.cols := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    have hs := (target_match graded M (R.valid t ht) nz).1
    exact ⟨(valid _ hs).1, (valid _ hs).2, A.seed_support hs⟩
  let cols := Finset.univ.biUnion (fun i : Fin raw.length => (raw.get i).support)
  let work := raw.map (sweep (prune A.reducers cols))
  let out := extract m work
  have mem (p) (hp : p ∈ work) : p ∈ S := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
    rw [sweep_prune _ cols (fun _ ht => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ht⟩)]
    exact A.sweep_mem (start _ (List.get_mem ..))
  obtain ⟨monic, _, span⟩ := extract_spec m work
  have closed := (span S).mpr mem
  have tops : out.map highest = out.map (homogeneousComponent d) := by
    apply List.map_congr_left
    intro p hp
    have fit := (mem_restrictTotalDegree ..).mp (closed p hp).1.2
    have nonzero : homogeneousComponent d p ≠ 0 := fun z =>
      (monic p hp).ne_zero (inj (closed p hp) S.zero_mem (z.trans (map_zero _).symm))
    exact congrArg (fun n => homogeneousComponent n p) (fit.eq_of_not_lt
      (fun lt => nonzero (homogeneousComponent_eq_zero d p lt)))
  have project := batch_echelon m graded A.toBatch inj raw start
  change out.map (homogeneousComponent d) = _ at project
  rw [project, reducers, List.map_map] at tops
  have eqLearn : out.map highest = R.matrix.newRows := by
    rw [tops, ← R.output]
    apply congrArg (extract m)
    apply List.map_congr_left
    intro t ht
    exact congrArg (sweep R.symbolic.reducers) (target_match graded M (R.valid t ht) nz).2
  exact ⟨out, M.advance graded R.matrix out eqLearn, fun p hp => (closed p hp).1.1, A, rfl⟩

/-- A finite homogeneous run with the original target indices recorded at
each step. The ordinary degree-completion invariant applies to its matrices. -/
inductive LearnedRun (m : MonomialOrder (Fin r)) (L : List (Poly K r)) : RoundState r K → Prop where
  | start : LearnedRun m L (initialState m L)
  | step {h d} : LearnedRun m L h → (R : Learned m h d) →
      (∀ e ∈ h.queue, d ≤ (mlcm e.1 e.2).deg) → (selectedEdges h d).Nonempty →
      LearnedRun m L R.matrix.next

private noncomputable def replayedRows (a : RoundState r K) (targets : List Target)
    (m : MonomialOrder (Fin r)) (reducer : List (Reducer K r)) :=
  let raw := targets.map (fun t => t.row m a.rows)
  let cols := Finset.univ.biUnion (fun i : Fin raw.length => (raw.get i).support)
  extract m (raw.map (sweep (prune reducer cols)))

/-- The affine trace uses an independently constructed reducer block,
the recorded original halves, support pruning, and the ordinary queue update. -/
inductive Replayed (m : MonomialOrder (Fin r)) (I : Ideal (Poly K r)) (A₀ : List (Poly K r)) :
    RoundState r K → RoundState r K → Prop where
  | start : Replayed m I A₀ (initialState m A₀) (initialState m (A₀.map highest))
  | step {a h d} : Replayed m I A₀ a h → (R : Learned m h d) →
      (A : SymbolicBatch m a.rows.get I (pairSeeds m (selectedRows m a d)) d) →
      Replayed m I A₀ (advance m a d (replayedRows a R.targets m A.reducers)) R.matrix.next

include graded in
theorem replay_run {I : Ideal (Poly K r)} (A₀ : List (Poly K r))
    (init : ∀ f ∈ A₀, f ∈ I) (input : Input m I (A₀.map highest)) {h : RoundState r K}
    (trace : LearnedRun m (A₀.map highest) h) :
    ∃ a, Replayed m I A₀ a h ∧ Matches a h ∧ (∀ p ∈ a.rows, p ∈ I) ∧ MatrixRun m (A₀.map highest) h := by
  induction trace with
  | start => exact ⟨_, .start, matches_initial graded A₀, init, .start⟩
  | step prior R minimum active ih =>
    obtain ⟨a, hist, M, inside, run⟩ := ih
    obtain ⟨out, next, mem, block, eq⟩ := R.replay graded M input run minimum inside
    subst out
    exact ⟨_, hist.step R block, next, fun p hp => (List.mem_append.mp hp).elim (inside p) (mem p),
      run.step R.matrix minimum active⟩

end F4Support.AffineReturns.SquareReplay
