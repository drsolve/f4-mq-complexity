import F4Proofs.Affine.SquareReplayPrice

namespace F4Support.AffineReturns.SquareReplay

open Finset Mono Pairs SquareMQ SparseRow MvPolynomial DegreeCompletion
open scoped Classical

variable {K : Type*} [Field K] {r d : ℕ} {m : MonomialOrder (Fin r)} {h a : RoundState r K}

private theorem sweep_zero (gs : List (Reducer K r)) : sweep gs 0 = 0 := by
  induction gs with
  | nil => rfl
  | cons b bs ih => simpa [sweep] using ih

private theorem sweep_reducer (gs : List (Reducer K r)) (one : ∀ a ∈ gs, coeff a.1 a.2 = 1)
    (tri : gs.Pairwise (fun a b => coeff a.1 b.2 = 0)) {q} (hq : q ∈ gs) :
    sweep gs q.2 = 0 := by
  induction gs with
  | nil => simp at hq
  | cons b bs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp tri
    rcases List.mem_cons.mp hq with rfl | hq
    · simp [sweep,one _ List.mem_cons_self,sweep_zero]
    · simpa [sweep,first _ hq] using ih (fun c hc => one c (List.mem_cons_of_mem _ hc)) rest hq

private theorem Target.Valid.selected {t : Target} (ok : t.Valid m h d) :
    t.pair h.rows ∈ selectedRows m h d := by
  exact ⟨by simp [Target.pair,ok.1,List.getElem_mem],by simp [Target.pair,ok.2.1,List.getElem_mem],ok.2.2⟩

private theorem Matches.target_heads (M : Matches a h)
    (graded : ∀ u v : Exp r, u.degree < v.degree → m.toSyn u < m.toSyn v)
    {t : Target} (ok : t.Valid m h d) :
    t.Valid m a d ∧ pairHeads m (t.pair a.rows) = pairHeads m (t.pair h.rows) := by
  have len := congrArg List.length M.rows
  simp only [List.length_map] at len
  have l : t.left < a.rows.length := len ▸ ok.1
  have rr : t.right < a.rows.length := len ▸ ok.2.1
  have eq : pairHeads m (t.pair a.rows) = pairHeads m (t.pair h.rows) := by
    simp [← M.rows,Target.pair,l,rr,pairHeads,head_top graded]
  exact ⟨⟨l,rr,by rw [eq]; simpa [selectedEdges,M.queue] using ok.2.2⟩,eq⟩

/-- A recorded rank profile consists of independent residuals, even if
the candidate list initially contained both halves or repeated indices. -/
theorem Learned.retained_independent (S : Learned m h d) :
    LinearIndependent K (fun i => sweep S.symbolic.reducers ((S.targets.get i).row m h.rows)) := by
  let row := fun t : Target => sweep S.symbolic.reducers (t.row m h.rows)
  obtain ⟨sub,len,_,out⟩ := profile_spec (m := m) row S.targets
  have keep := sub.eq_of_length (len.trans ((congrArg List.length (out.trans S.output)).trans S.rankSize.symm))
  have li := (profile_basis (m := m) row S.targets).1
  rw [keep] at li
  let e : Fin S.targets.length ≃ Fin (S.targets.map row).length := finCongr (List.length_map ..).symm
  simpa [e,List.get_eq_getElem,row,Function.comp_def] using li.comp e e.injective

/-- At a square opening a recorded left half would clear to zero.
Each independent retained target therefore uses the original right half. -/
theorem Learned.retained_right {J : Set (Mono r)} (S : Learned m h d)
    (O : BatchOpening J (headsOf m h.rows) (selectedEdges h d) d)
    (monic : ∀ f ∈ h.rows, m.Monic f) (distinct : Set.InjOn m.degree {f | f ∈ h.rows})
    (i : Fin S.targets.length) : (S.targets.get i).useRight = true := by
  let t := S.targets.get i
  have ok := S.valid t (List.get_mem ..)
  by_contra ne
  have left : t.useRight = false := Bool.eq_false_iff.mpr ne
  have inBlock := (O.pair_halves S.symbolic monic distinct ok.selected).1
  apply S.retained_independent.ne_zero i
  change sweep S.symbolic.reducers (t.row m h.rows) = 0
  simpa only [Target.row,left,Bool.false_eq_true,if_false] using
    sweep_reducer _ S.symbolic.one S.symbolic.triangular inBlock

variable {n : ℕ} {m : MonomialOrder (Fin (n+1))} {h : RoundState (n+1) K} {J : Set (Mono (n+1))}

/-- Transport the actual recorded target indices to their selected affine
edges. The indexing preserves order, row polynomials, multiplicity and rank. -/
theorem Learned.recorded_edges (S : Learned m h d) (R : CostedRound m K J d)
    (M : Matches R.state h) (graded : ∀ u v : Exp (n+1), u.degree < v.degree → m.toSyn u < m.toSyn v)
    (O : BatchOpening J (headsOf m h.rows) (selectedEdges h d) d)
    (hm : ∀ f ∈ h.rows, m.Monic f) (distinct : Set.InjOn m.degree {f | f ∈ h.rows})
    (am : ∀ f ∈ R.state.rows, m.Monic f) :
    ∃ rows : List ↥(selectedEdges R.state d), rows.Nodup ∧ rows.length = S.targets.length ∧
      rows.map R.raw = S.targets.map (fun t => t.row m R.state.rows) := by
  have valid (i : Fin S.targets.length) := M.target_heads graded (S.valid _ (List.get_mem _ i))
  let edge (i : Fin S.targets.length) : ↥(selectedEdges R.state d) :=
    ⟨_,(valid i).1.2.2⟩
  have right := S.retained_right O hm distinct
  have inject : Function.Injective edge := by
    intro i j eq
    have heads := (valid i).2.symm.trans ((congrArg Subtype.val eq).trans (valid j).2)
    have same (p q : PolyPair (n+1) K) (hp : p ∈ selectedRows m h d) (hq : q ∈ selectedRows m h d)
        (equal : pairHeads m p = pairHeads m q) : p = q :=
      Prod.ext (distinct hp.1 hq.1 (Finsupp.ext (congrFun (congrArg Prod.fst equal))))
        (distinct hp.2.1 hq.2.1 (Finsupp.ext (congrFun (congrArg Prod.snd equal))))
    have pq := same _ _ (S.valid _ (List.get_mem _ i)).selected (S.valid _ (List.get_mem _ j)).selected heads
    apply S.retained_independent.injective
    simp only [Target.row,right,if_true,pq]
  refine ⟨List.ofFn edge,List.nodup_ofFn.mpr inject,List.length_ofFn,?_⟩
  rw [List.map_ofFn,← List.ofFn_getElem_eq_map]
  apply congrArg List.ofFn
  funext i
  change R.raw (edge i) = (S.targets.get i).row m R.state.rows
  simpa only [Target.row,right,if_true] using R.raw_eq (valid i).1.selected am

theorem CostedRound.raw_seed (R : CostedRound m K J d) (one : ∀ f ∈ R.state.rows, m.Monic f)
    (e : ↥(selectedEdges R.state d)) : R.raw e ∈ pairSeeds m (selectedRows m R.state d) := by
  obtain ⟨i,first,_⟩ := R.opening.first _ e.property
  obtain ⟨left,hl⟩ := R.stored_spec (first ▸ List.get_mem R.heads i)
  obtain ⟨right,hr⟩ := R.stored_spec (R.opening.right_mem _ e.property)
  let p : PolyPair (n+1) K := (R.stored e.val.1,R.stored e.val.2)
  have eq : pairHeads m p = e.val := Prod.ext hl hr
  have hp : p ∈ selectedRows m R.state d := ⟨left,right,eq ▸ e.property⟩
  have code : (⟨pairHeads m p,hp.2.2⟩ : ↥(selectedEdges R.state d)) = e := Subtype.ext eq
  exact ⟨p,hp,Or.inr (code ▸ R.raw_eq hp one).symm⟩

/-- Bound the rank of the full learning matrix directly. Its echelon
pivots are distinct degree-d ideal heads, and earlier divisors have all
been cleared. This also applies to a subset of the selected candidates. -/
theorem CostedRound.learning_rank (R : CostedRound m K J d)
    (one : ∀ f ∈ R.state.rows, m.Monic f)
    (ideal : J = homogeneousHeads m (Ideal.span (Set.range R.state.rows.get)))
    (top : R.layers = {d}) : R.rank ≤ (generators J d).card := by
  classical
  let Q := Ideal.span (Set.range R.state.rows.get)
  let raw := R.targets.map R.raw
  let work := raw.map (sweep R.symbolic.reducers)
  let out := ResidualEchelon.extract m work
  let H := headsOf m out
  have seeds (p) (hp : p ∈ raw) : p ∈ pairSeeds m (selectedRows m R.state d) := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hp
    exact R.raw_seed one e
  have inQ (f) (hf : f ∈ R.state.rows) : f ∈ Q := Ideal.subset_span (List.mem_iff_get.mp hf)
  have rawIdeal (p) (hp : p ∈ raw) : p ∈ Q := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hp
    exact Q.mul_mem_left _ (inQ _ (R.stored_spec (R.opening.right_mem _ e.property)).1)
  have reducers (q) (hq : q ∈ R.symbolic.reducers) : q.2 ∈ Q := by
    obtain ⟨_,i,_,_,eq⟩ := (R.symbolic.reducer_iff ..).mp hq
    rw [← eq]
    exact Q.mul_mem_left _ (inQ _ (List.get_mem ..))
  have output (S : Submodule K (Poly K (n+1))) (h : ∀ p ∈ raw, sweep R.symbolic.reducers p ∈ S) :
      ∀ f ∈ out, f ∈ S := (ResidualEchelon.extract_spec m work).2.2 S |>.mpr (by
        intro p hp; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp; exact h q hq)
  have labels (v) (hv : v ∈ R.symbolic.cols) : v.degree = d := by
    have layer := R.layer v hv
    rwa [top,mem_singleton,exp_degree] at layer
  have subset : H.toFinset ⊆ generators J d := by
    intro v hv
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have nz := ((ResidualEchelon.extract_spec m work).1 f hf).ne_zero
    have support : f.support ⊆ R.symbolic.cols := by
      change f ∈ restrictSupport K (R.symbolic.cols : Set (Exp (n+1)))
      apply output _ _ f hf
      intro p hp
      change (sweep R.symbolic.reducers p).support ⊆ R.symbolic.cols
      exact sweep_support _ _ (fun q hq => (R.symbolic.rows q hq).2) (R.symbolic.seed_support (seeds p hp))
    have degree := labels _ (support (m.degree_mem_support nz))
    have deg : Mono.deg (m.degree f) = d := (exp_degree _).trans degree
    have hom : f.IsHomogeneous d := by
      intro u ht
      simpa only [Finsupp.degree_eq_weight_one,Pi.one_def] using labels _ (support (mem_support_iff.mpr ht))
    have member : (m.degree f : Mono (n+1)) ∈ J := by
      rw [ideal]
      exact ⟨f,output (Q.restrictScalars K) (fun p hp => sweep_mem _ _ reducers (rawIdeal p hp)) f hf,
        deg ▸ hom,nz,rfl⟩
    refine mem_filter.mpr ⟨mem_degSlice.mpr deg,member,fun w hw dvd => ?_⟩
    by_contra ne
    obtain ⟨g,mg,gw⟩ := exists_minimal_divisor hw
    have gd : g.deg ≤ w.deg := Finset.sum_le_sum fun j _ => gw j
    have low := gd.trans_lt ((degree_lt_of_proper_divisor dvd ne).trans_eq deg)
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp (R.opening.completeBelow _ mg low)
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
    have divides : m.degree (R.state.rows.get i) ≤ m.degree f := fun j =>
      (congrFun eq j) ▸ (gw j).trans (dvd j)
    exact (m.coeff_degree_ne_zero_iff.mpr nz) (output (LinearMap.ker (lcoeff K (m.degree f)))
      (fun p hp => R.symbolic.cleared (seeds p hp) divides) f hf)
  have nd : H.Nodup := List.pairwise_map.mpr ((ResidualEchelon.extract_spec m work).2.1.imp
    (fun h eq => h.ne (congrArg m.toSyn (Finsupp.ext (congrFun eq.symm)))))
  have card := card_le_card subset
  rw [List.toFinset_card_of_nodup nd] at card
  simpa only [H,headsOf,List.length_map,CostedRound.rank,out,work,raw,List.map_map,Function.comp_def] using card

private theorem prune_subset (gs : List (Reducer K r)) (cols : Finset (Exp r)) :
    (prune gs cols).Sublist gs := by
  induction gs generalizing cols with
  | nil => exact .slnil
  | cons q qs ih =>
    rw [prune]
    split
    · exact (ih _).cons_cons _
    · exact (ih _).cons _

noncomputable def recordedReducers (S : Learned m h d) (R : CostedRound m K J d) :=
  let rows := S.targets.map fun t => t.row m R.state.rows
  prune R.symbolic.reducers (univ.biUnion fun i : Fin rows.length => (rows.get i).support)

/-- The replay group is chosen in the recorded order and visits exactly
the reducer sublist obtained by pruning from those targets. -/
theorem Learned.replay_charge (S : Learned m h d) (R : CostedRound m K J d)
    (M : Matches R.state h) (graded : ∀ u v : Exp (n+1), u.degree < v.degree → m.toSyn u < m.toSyn v)
    (O : BatchOpening J (headsOf m h.rows) (selectedEdges h d) d)
    {L : List (Poly K (n+1))} {I} (input : Input m I L) (run : MatrixRun m L h)
    (minimum : ∀ e ∈ h.queue, d ≤ (mlcm e.1 e.2).deg) (active : (selectedEdges h d).Nonempty)
    (older : ∀ f ∈ L, (m.degree f).degree < d)
    (ideal : J = homogeneousHeads m (Ideal.span (Set.range L.get)))
    (deg : R.degrees = stageLayers true) (layers : R.layers = stageLayers true d) :
    ∃ ch : StageCharge m K J true d, ch.round.state = R.state ∧
      ch.round.targets.map ch.round.raw = S.targets.map (fun t => t.row m R.state.rows) ∧
      ch.round.used = recordedReducers S R ∧ ch.round.targets.length = (generators J d).card := by
  let inv := run.invariant input.distinct input.monic input.hom
  have am (f) (hf : f ∈ R.state.rows) : m.Monic f := by
    have hm := inv.monic _ (M.rows ▸ List.mem_map_of_mem hf : highest f ∈ h.rows)
    have nz : f ≠ 0 := fun z => hm.ne_zero (by simp [highest,z])
    change m.leadingCoeff f = 1
    rw [← (highest_pivot m graded nz).2]; exact hm.leadingCoeff_eq_one
  obtain ⟨rows,unique,count,raw⟩ := S.recorded_edges R M graded O inv.monic inv.unique am
  have size : rows.length = (generators J d).card :=
    count.trans (ideal ▸ S.count_generators run input.distinct input.monic input.hom active minimum older)
  let use := { R with targets := rows, unique := unique, used := recordedReducers S R, kept := prune_subset .. }
  exact ⟨⟨use,deg,layers,size.le⟩,rfl,raw,rfl,size⟩

private noncomputable def fullRound (replay : Bool) {s : RoundState (n+1) K} {I}
    (O : BatchOpening J (headsOf m s.rows) (selectedEdges s d) d)
    (B : SymbolicBatch m s.rows.get I (pairSeeds m (selectedRows m s d)) d)
    (terms : ∀ f ∈ s.rows, ∀ t ∈ f.support, RowTerm J (m.degree f) t)
    (hom : replay = false → ∀ f ∈ s.rows, f.IsHomogeneous (m.degree f).degree)
    (hJ : SquareStaircase J) {κ} (est : RowEstimates J κ) (hd : 3 ≤ d) : CostedRound m K J d := by
  classical
  refine ⟨s,I,B,O,(fun _ hf _ hg eq => List.inj_on_of_nodup_map O.distinctHeads hf hg
    (congrArg (fun u : Exp (n+1) => (u : Mono (n+1))) eq)),terms,stageLayers replay,?_,stageLayers replay d,?_,
    univ.toList,nodup_toList _,B.reducers,.refl _⟩
  · intro f hf t ht
    cases replay with
    | false =>
      apply mem_singleton.mpr
      simpa only [exp_degree,Finsupp.degree_eq_weight_one,Pi.one_def] using hom rfl f hf (mem_support_iff.mp ht)
    | true =>
      apply mem_range.mpr
      rcases terms f hf t ht with (eq | ⟨eq,_,_⟩) | ⟨lt,_⟩
      · exact Nat.lt_succ_of_le (congrArg Mono.deg eq).le
      · exact Nat.lt_succ_of_le eq.le
      · exact Nat.lt_succ_of_lt lt
  · intro v hv
    cases replay with
    | false =>
      apply mem_singleton.mpr
      rw [exp_degree]
      apply homogeneous_present_degree (hom rfl) _ ((B.present _).mp hv)
      rintro _ ⟨p,hp,rfl | rfl⟩
      all_goals have degree : (pairLcm m p).degree = d := (exp_degree _).symm.trans (mem_filter.mp hp.2.2).2
      · exact degree ▸ homogeneous_half (hom rfl _ hp.1) le_sup_left
      · exact degree ▸ homogeneous_half (hom rfl _ hp.2.1) le_sup_right
    | true => exact mem_range.mpr (Nat.lt_succ_of_le
        (path_envelope hJ est hd (O.column_paths B terms v hv)).2.1)

/-- Charge the very symbolic blocks used at a synchronized transition. -/
theorem matched_charges {a : RoundState (n+1) K} {I} {L : List (Poly K (n+1))}
    (S : Learned m h d) (B : SymbolicBatch m a.rows.get I (pairSeeds m (selectedRows m a d)) d)
    (M : Matches a h) (input : Input m I L) (run : MatrixRun m L h)
    (O : BatchOpening J (headsOf m h.rows) (selectedEdges h d) d)
    (ideal : J = homogeneousHeads m (Ideal.span (Set.range L.get)))
    (affTerms : ∀ f ∈ a.rows, ∀ t ∈ f.support, RowTerm J (m.degree f) t)
    (graded : ∀ u v : Exp (n+1), u.degree < v.degree → m.toSyn u < m.toSyn v)
    (active : (selectedEdges h d).Nonempty) (hd : 3 ≤ d)
    (minimum : ∀ p ∈ h.queue, d ≤ (mlcm p.1 p.2).deg)
    (hJ : SquareStaircase J) {κ} (est : RowEstimates J κ) :
    ∃ (learn : StageCharge m K J false d) (aff : StageCharge m K J true d),
      learn.round.state = h ∧ learn.round.used = S.symbolic.reducers ∧
      learn.round.targets.length = (selectedEdges h d).card ∧ aff.round.state = a ∧
      aff.round.targets.map aff.round.raw = S.targets.map (fun t => t.row m a.rows) ∧
      (let raw := S.targets.map fun t => t.row m a.rows
       aff.round.used = prune B.reducers (univ.biUnion fun i : Fin raw.length => (raw.get i).support)) ∧
      aff.round.targets.length = (generators J d).card := by
  classical
  let inv := run.invariant input.distinct input.monic input.hom
  have learnTerms (f) (hf : f ∈ h.rows) (t) (ht : t ∈ f.support) : RowTerm J (m.degree f) t := by
    rw [← M.rows] at hf
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    rw [head_top graded]
    apply affTerms p hp
    have hit := mem_support_iff.mp ht
    change coeff t (homogeneousComponent p.totalDegree p) ≠ 0 at hit
    rw [coeff_homogeneousComponent] at hit
    split at hit
    · exact mem_support_iff.mpr hit
    · exact (hit rfl).elim
  let learning := fullRound false O S.symbolic learnTerms (fun _ => inv.homogeneous) hJ est hd
  let learn : StageCharge m K J false d := ⟨learning,rfl,rfl,
    learning.learning_rank inv.monic (ideal.trans (congrArg (homogeneousHeads m) inv.ideal.symm)) rfl⟩
  let affine := fullRound true (M.batch_opening graded O) B affTerms (by simp) hJ est hd
  have subset {b : RoundState (n+1) K} (p : MatrixRun m L b) : L ⊆ b.rows := by
    induction p with
    | start => exact fun _ h => h
    | step _ _ _ _ ih => exact fun _ he => List.mem_append_left _ (ih he)
  have older (f) (hf : f ∈ L) : (m.degree f).degree < d := (exp_degree _).symm.trans_lt
    (O.older _ (List.mem_map.mpr ⟨f,subset run hf,rfl⟩))
  obtain ⟨aff,state,raw,used,size⟩ := S.replay_charge affine M graded O input run minimum active older ideal rfl rfl
  refine ⟨learn,aff,rfl,rfl,?_,state,raw,used,size⟩
  change (univ.toList : List ↥(selectedEdges h d)).length = _
  simp

/-- Price both stages of the same recorded quadratic opening, starting
from the input echelon. The learning matrix uses every selected edge.
The affine matrix uses the retained original rows and their pruned sweep. -/
theorem quadratic_round_prices (F : List (Poly K (n+1))) (quad : ∀ f ∈ F, f.totalDegree ≤ 2)
    (reg : RingTheory.Sequence.IsWeaklyRegular (Poly K (n+1)) (F.map (homogeneousComponent 2)))
    (graded : ∀ u v : Exp (n+1), u.degree < v.degree → m.toSyn u < m.toSyn v)
    (grevlex : ∀ u v : Exp (n+1), u.degree = v.degree → m.toSyn u < m.toSyn v → dlt u v)
    (trace : LearnedRun m (ResidualEchelon.extract m (F.map (homogeneousComponent 2))) h)
    (S : Learned m h d) (active : (selectedEdges h d).Nonempty) (hd : 3 ≤ d)
    (minimum : ∀ p ∈ h.queue, d ≤ (mlcm p.1 p.2).deg) {ω : ℝ} (lo : 2 ≤ ω) (hi : ω ≤ 3) :
    let L := ResidualEchelon.extract m (F.map (homogeneousComponent 2))
    let J := homogeneousHeads m (Ideal.span (Set.range L.get))
    ∀ {κ}, SquareStaircase J → RowEstimates J κ →
    ∃ (learn : StageCharge m K J false d) (aff : StageCharge m K J true d),
      learn.round.state = h ∧ learn.round.used = S.symbolic.reducers ∧
      learn.round.targets.length = (selectedEdges h d).card ∧
      Replayed m (Ideal.ofList F) (ResidualEchelon.extract m F) aff.round.state h ∧
      aff.round.targets.map aff.round.raw = S.targets.map (fun t => t.row m aff.round.state.rows) ∧
      aff.round.targets.length = (generators J d).card ∧
      learn.round.measured ω + aff.round.measured ω ≤
        squareDegreePrice J false d ω + squareDegreePrice J true d ω := by
  classical
  intro L J κ hJ est
  let run := learned_matrix_run trace
  have input := (quadratic_opening (m := m) graded F quad reg).2.2
  have O := (quadratic_batch_opening F quad reg graded grevlex trace active minimum hJ).2
  obtain ⟨a,hist,M,inside,affTerms,_⟩ := quadratic_replay_terms F quad reg graded grevlex trace hJ
  obtain ⟨_,_,_,B,_⟩ := S.replay graded M input run minimum inside
  obtain ⟨learn,aff,hs,block,count,state,raw,_,size⟩ := matched_charges S B M input run O
    rfl affTerms graded active hd minimum hJ est
  exact ⟨learn,aff,hs,block,count,state ▸ hist,by simpa only [state] using raw,size,
    add_le_add (learn.degree_price_le hJ est hd lo hi) (aff.degree_price_le hJ est hd lo hi)⟩

end F4Support.AffineReturns.SquareReplay
